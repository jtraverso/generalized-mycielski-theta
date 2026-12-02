"""Replay the published graph, vertex, objective, and exact Certo checks.

By default, check saved witnesses and the accompanying CLI certificates. Pass
--make-certs to regenerate selected certificates from their source matrices.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from importlib.metadata import version
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import gzip
import hashlib
import json
import shutil
import subprocess

from certo.inertia import signature
from sympy import Poly, Rational, chebyshevt, symbols
ROOT=Path(__file__).resolve().parent
CASES=("E3","K2","K3","K4","C5","Circ16")
MODES=("strict","weak")


def graph_adj(name, height, i, j):
    """Independent adjacency test on indexed vertices, without an edge list."""
    if i == j: return False
    n = 16 if name=="Circ16" else int(name[1:])
    if not height:
        a,b=0,0
    else:
        apex=n*height
        if i==apex or j==apex:
            return (j if i==apex else i)//n == height-1
        a,b=i//n,j//n
    if not (a==b==0 or abs(a-b)==1): return False
    u,v=i%n,j%n
    if u==v: return False
    dist=min(abs(u-v),n-abs(u-v))
    return (name.startswith("K") or name=="C5" and dist==1
            or name=="Circ16" and dist in (1,2,3,6,8))


def rational_bounds(item):
    name,r,mode=item["graph"],item["height"],item["mode"]
    p,z,scale=item["primal"],item["dual"],item["scale"]
    n=16 if name=="Circ16" else int(name[1:])
    order=r*n+1 if r else n
    assert isinstance(scale,int) and scale>0 and len(p)==len(z)==order
    assert all(len(v)==order for v in p+z)
    trace=sum(p[i][i] for i in range(order))
    assert trace>0
    for i in range(order):
        assert z[i][i]==z[0][0]
        for j in range(order):
            assert isinstance(p[i][j],int) and isinstance(z[i][j],int)
            assert p[i][j]==p[j][i] and z[i][j]==z[j][i]
            if i==j: continue
            if graph_adj(name,r,i,j):
                if mode=="strict": assert z[i][j]==-scale
                else: assert z[i][j]<=-scale and p[i][j]>=0
            else: assert p[i][j]==0
    for matrix in (p,z):
        assert signature(matrix)["n_minus"]==0, f"indefinite matrix: {name}, {r}, {mode}"
    return F(sum(map(sum,p)),trace),1+F(z[0][0],scale)


def cli_witness(executable, name, matrix, path, generate):
    """Rebuild safe JSON specs and match the certificate to its exact data."""
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        spec={"type":"MatrixSpec","question":"psd","matrix":matrix,"title":name}
        encoded=(json.dumps(spec,separators=(",",":"))+"\n").encode()
        (work/"matrix.json").write_bytes(encoded)
        if generate:
            subprocess.run([executable,"matrix","--safe","--oneline","matrix.json",
                            "--cert","certificate.json"], cwd=work,check=True,capture_output=True)
            path.write_bytes(gzip.compress((work/"certificate.json").read_bytes(),mtime=0))
        raw=gzip.decompress(path.read_bytes())
        cert=json.loads(raw)
        assert cert["kind"]=="symmetric_inertia"
        assert cert["provenance"]["spec_sha256"]==hashlib.sha256(encoded).hexdigest()
        assert [[F(x) for x in row] for row in cert["payload"]["matrix"]]==matrix
        (work/"certificate.json").write_bytes(raw)
        rerun=subprocess.run([executable,"verify","--oneline","--spec","matrix.json","certificate.json"],
                             cwd=work,check=True,capture_output=True,text=True)
        assert rerun.stdout.startswith("valid\tcomplete\tsymmetric_inertia\t"), rerun.stdout


def polynomial_checks():
    x=symbols("x")
    p=Poly(x**6-12*x**5+36*x**4-8*x**3-96*x**2+96*x+64,x)
    lo=Rational("3.0047352591985448115"); hi=Rational("3.0047352591985448116")
    assert p.eval(lo)>0>p.eval(hi)
    assert p.count_roots(lo,hi)==1
    # For k=1, c=cos(pi/7) is in (1/sqrt(2),1) and satisfies the cubic.
    # Test the root count on a smaller rational interval containing c, using
    # the unique zero on (3/4,1) and the identity obtained from T_7+1.
    c=Poly(8*x**3-4*x**2-4*x+1,x)
    assert c.count_roots(Rational(3,4),1)==1
    assert Poly(chebyshevt(7,x)+1-(1+x)*c.as_expr()**2,x).is_zero
    return {"K3_height3_endpoint_signs":[1,-1],"K3_height3_roots_in_interval":1,
            "K3_height3_interval":[str(lo),str(hi)],"K2_height3_Chebyshev_identity":True}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--results",type=Path,default=ROOT/"results")
    parser.add_argument("--make-certs",action="store_true")
    args=parser.parse_args()
    out=args.results
    exe=shutil.which("certo")
    if not exe: raise SystemExit("Activate the environment containing certo-math (certo CLI).")
    if not __debug__: raise SystemExit("Run without Python -O; the verifier uses assertions.")
    assert version("certo-math")=="0.40.0"
    certdir=out/"certo"
    certdir.mkdir(exist_ok=True)
    with (out/"comparison.csv").open() as f: rows=list(csv.DictReader(f))
    expected={(g,m,r) for g in CASES for m in MODES for r in range(5)}
    assert len(rows)==len(expected)
    seen={}
    count=0; maxwidth=0.; maxfull=0.; maxlayer=0.
    for row in rows:
        name,mode,r=row["graph"],row["mode"],int(row["height"])
        key=name,mode,r
        assert key in expected and key not in seen
        prefix=f"{name}_{mode}_r{r}"
        data=json.loads(gzip.decompress((out/"witnesses"/(prefix+".json.gz")).read_bytes()))
        assert key==(data["graph"],data["mode"],data["height"])
        order=len(data["primal"])
        edges=sum(graph_adj(name,r,i,j) for i in range(order) for j in range(i+1,order))
        assert (int(row["n"]),int(row["m"]))==(order,edges)
        L,U=rational_bounds(data)
        assert (L,U)==(F(row["lower"]),F(row["upper"])) and L<=U
        assert U-L<F(1,3000), (prefix,float(U-L))
        maxwidth=max(maxwidth,float(U-L))
        seen[key]=L,U
        if r:
            maxfull=max(maxfull,abs(float(row["full_sdp"])-float(row["scalar"])))
            if row["layer_sdp"]:
                maxlayer=max(maxlayer,abs(float(row["layer_sdp"])-float(row["scalar"])))
        if name in ("K2","K3") or (name=="Circ16" and r==0):
            for side in ("primal","dual"):
                stem=prefix+"_"+side
                cli_witness(exe,stem,data[side],certdir/(stem+".json.gz"),args.make_certs)
                count+=1
    assert maxfull<2e-5 and maxlayer<2e-5
    for r in range(5):
        assert seen["Circ16","strict",r][0]>seen["Circ16","weak",r][1]
    for name in ("K2","K3","K4"):
        n=int(name[1:])
        for mode in MODES:
            assert seen[name,mode,0]==(n,n)
            assert seen[name,mode,1]==(n+1,n+1)
    for mode in MODES:
        # These are controls against known closed values, independent of the optimizer.
        assert seen["E3",mode,0]==(1,1)
        for r in range(1,5):
            assert seen["E3",mode,r][0]<=2<=seen["E3",mode,r][1]
    # The largest root of T_(2r+1)(c)+1 is cos(pi/(2r+1)).
    # Reversing the interval via c=1/(t-1) gives an exact root check.
    x=symbols("x")
    for r in range(1,5):
        p=Poly(chebyshevt(2*r+1,x)+1,x)
        for mode in MODES:
            L,U=seen["K2",mode,r]
            clo,chi=Rational(1/(U-1)),Rational(1/(L-1))
            if clo==chi:
                assert p.eval(clo)==0
            else:
                assert p.count_roots(clo,chi)==1
            assert p.count_roots(clo,1)==1
    for mode in MODES:
        L,U=seen["K3",mode,3]
        assert L<F("3.0047352591985448115")<F("3.0047352591985448116")<U
    summary=dict(certo_version=version("certo-math"),graph_programs=len(seen),
                 matrices_verified_by_exact_inertia=2*len(seen),
                 regenerated_or_replayed_cli_certificates=count,
                 separation_graph="Circ16",separated_heights=[0,1,2,3,4],
                 K2_exact_cycle_checks=8,K3_height3_raw_brackets_contain_root_bracket=2,
                 max_enclosure_width=maxwidth,max_full_vs_scalar=maxfull,
                 max_layer_vs_scalar=maxlayer,polynomial_checks=polynomial_checks())
    print(json.dumps(summary,indent=2))


if __name__=="__main__": main()
