"""Independent experiments for the real scalar transform and the full graph SDP.

Run with Python 3.12; see README.md for dependencies and certificate replay.
"""
from __future__ import annotations
from fractions import Fraction as F
from pathlib import Path
import argparse
import csv
import gzip
import json
import os

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import cvxpy as cp
import mpmath as mp
import numpy as np

ROOT = Path(__file__).resolve().parent
SCALE = 10**9
CASES = ("E3", "K2", "K3", "K4", "C5", "Circ16")
MODES = ("strict", "weak")


def base_graph(name):
    if name == "Circ16":
        n, distances = 16, {1, 2, 3, 6, 8}
    elif name == "C5":
        n, distances = 5, {1}
    elif name in CASES:
        n = int(name[1:])
        distances = set(range(1, n)) if name.startswith("K") else set()
    else:
        raise ValueError(name)
    edges = {(u, v) for u in range(n) for v in range(u+1, n)
             if min(v-u, n-v+u) in distances}
    return n, edges


def cone(n, edges, r):
    if r == 0:  # output row for the base graph
        return n, edges
    extended = set(edges)
    for i in range(r-1):
        for u, v in edges:
            extended.add((i*n+u, (i+1)*n+v))
            extended.add((i*n+v, (i+1)*n+u))
    extended.update(((r-1)*n+v, r*n) for v in range(n))
    return r*n+1, extended


def solve_full(n, edges, mode):
    z = cp.Variable((n,n), symmetric=True)
    tau = cp.Variable()
    positive = z >> 0
    constraints = [positive, cp.diag(z) == tau-1]
    if edges:
        i, j = np.asarray(sorted(edges)).T
        constraints.append(z[i,j] == -1 if mode == "strict" else z[i,j] <= -1)
    problem = cp.Problem(cp.Minimize(tau), constraints)
    value = None
    if n <= 25:
        try:
            value = problem.solve(solver="CLARABEL", tol_gap_abs=2e-9,
                                  tol_gap_rel=2e-9, tol_feas=2e-9, max_threads=1)
        except cp.error.SolverError:
            pass
    if value is None or problem.status != cp.OPTIMAL:
        value = problem.solve(solver="SCS", eps_abs=2e-7, eps_rel=2e-7,
                              max_iters=35000, verbose=False)
    if problem.status != cp.OPTIMAL and n > 25:
        value = problem.solve(solver="CLARABEL", tol_gap_abs=4e-8,
                              tol_gap_rel=4e-8, tol_feas=4e-8, max_threads=1)
    if problem.status != cp.OPTIMAL:
        raise RuntimeError(f"Full SDP ({n}, {mode}): {problem.status}")
    return float(value), positive.dual_value, z.value, problem.solver_stats.solver_name


def rounded_matrices(n, edges, mode, tau, x, z):
    # Integer matrices: later normalize the primal by trace, the dual by SCALE.
    p = np.rint((x+x.T)*SCALE/2).astype("int64")
    d = np.rint((z+z.T)*SCALE/2).astype("int64")
    np.fill_diagonal(d, round((tau-1)*SCALE))
    for i in range(n):
        for j in range(i+1,n):
            if (i,j) in edges:
                d[i,j] = d[j,i] = -SCALE if mode == "strict" else min(-SCALE, d[i,j])
                if mode == "weak":
                    p[i,j] = p[j,i] = max(0,p[i,j])
            else:
                p[i,j] = p[j,i] = 0
    for a in (p,d):
        minimum = float(np.linalg.eigvalsh(a.astype(float))[0])
        a[np.diag_indices(n)] += max(0,int(np.ceil(2-minimum)))
    return p.tolist(),d.tolist()


def exact_matrices(n, edges, mode, tau, x, z):
    if not edges:
        return np.eye(n,dtype=int).tolist(),np.zeros((n,n),dtype=int).tolist(),1
    if len(edges) == n*(n-1)//2:
        j = np.ones((n,n),dtype=int)
        return j.tolist(),(n*np.eye(n,dtype=int)-j).tolist(),1
    p,d = rounded_matrices(n,edges,mode,tau,x,z)
    return p,d,SCALE


def scalar(t,r):
    mp.mp.dps = 70
    t = mp.mpf(str(t))
    if t == 1: return mp.mpf(2)
    if t < 2: raise ValueError("The scalar transform on an input with an edge requires t >= 2.")
    b = 1/(t-1)
    def feasible(s):
        x = mp.sqrt((b-s)/(1+b))
        for _ in range(r-1):
            if x >= s: return True
            a = mp.sqrt(max(0,1-x*x))
            den = x*x+(b*a)**2
            x = (s*x+b*a*mp.sqrt(max(0,den-s*s)))/den
        return x >= s
    lo,hi = mp.mpf(0),b
    for _ in range(180):
        mid = (lo+hi)/2
        if feasible(mid): lo=mid
        else: hi=mid
    return 1+1/((lo+hi)/2)


def reduced(t,r):
    if t == 1: return None
    b=1/(t-1)
    a=cp.Variable((r+1,r+1),symmetric=True)
    c=cp.Variable((r,r),symmetric=True)
    s=cp.Variable()
    constraints=[a >> 0,c >> 0,cp.diag(a)[:r]+cp.diag(c)==1,
                 a[r,r]==1,a[0,0]-b*c[0,0]==-s,a[r-1,r]==-s]
    for i in range(r-1):
        constraints.append(a[i,i+1]-b*c[i,i+1]==-s)
    problem=cp.Problem(cp.Maximize(s),constraints)
    optimum=problem.solve(solver="SCS",eps_abs=2e-9,eps_rel=2e-9,
                          max_iters=100000,verbose=False)
    if problem.status != cp.OPTIMAL:
        raise RuntimeError(f"Layer SDP: {problem.status}")
    return float(1+1/optimum)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=ROOT/"results")
    args=parser.parse_args()
    out=args.output
    (out/"witnesses").mkdir(parents=True,exist_ok=True)
    rows=[]
    for name in CASES:
        n,edges=base_graph(name)
        for mode in MODES:
            for r in range(5):
                order,links=cone(n,edges,r)
                tau,p,z,solver=solve_full(order,links,mode)
                primal,dual,scale=exact_matrices(order,links,mode,tau,p,z)
                trace=sum(primal[i][i] for i in range(order))
                lower=F(sum(map(sum,primal)),trace)
                upper=1+F(dual[0][0],scale)
                item=dict(graph=name,height=r,mode=mode,scale=scale,primal=primal,dual=dual)
                packed=json.dumps(item,separators=(",",":")).encode()
                (out/"witnesses"/f"{name}_{mode}_r{r}.json.gz").write_bytes(gzip.compress(packed,mtime=0))
                if r==0:
                    base_mid=float((lower+upper)/2)
                    scalar_val=layer_val=None
                else:
                    scalar_val=float(scalar(base_mid,r))
                    layer_val=reduced(base_mid,r)
                    if abs(tau-scalar_val)>2e-5 or (layer_val is not None and abs(layer_val-scalar_val)>2e-5):
                        raise ArithmeticError((name,mode,r,tau,scalar_val,layer_val))
                rows.append(dict(graph=name,mode=mode,height=r,n=order,m=len(links),
                                 base_midpoint=base_mid,full_solver=solver,full_sdp=tau,layer_sdp=layer_val,
                                 scalar=scalar_val,lower=str(lower),upper=str(upper),
                                 lower_decimal=float(lower),upper_decimal=float(upper)))
                print(name,mode,r,f"{tau:.9f}",flush=True)
    with (out/"comparison.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)


if __name__=="__main__": main()
