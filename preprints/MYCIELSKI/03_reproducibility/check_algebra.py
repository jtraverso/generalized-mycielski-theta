"""Exact algebra, displayed examples, and independent Certo bounds for the sextic."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import shutil
import subprocess
import sympy as sp

ROOT = Path(__file__).resolve().parent
N = 30047352591985448115
D = 10**19


def equation_checks():
    k,h,b,s,u,v,z,c=sp.symbols("k h b s u v z c")
    pk=(h**6+(4*k-2)*h**5+(4*k**2-12*k-1)*h**4-4*(7*k**2+k-1)*h**3
        -(2*k-1)*(16*k**2+10*k-1)*h**2-2*(2*k-1)*(2*k+1)*(2*k**2-1)*h+1)
    r=z**6-12*z**5+36*z**4-8*z**3-96*z**2+96*z+64
    def identity(expr):
        assert sp.cancel(expr)==0, expr
    identity(pk.subs(k,1)-(1+h)**3*(h**3-h**2-9*h+1))
    identity(c**3*(h**3-h**2-9*h+1).subs(h,1/c-1)-(8*c**3-4*c**2-4*c+1))
    identity(pk.subs({k:2,h:z-3})-r)
    substitution={b:1/k,s:1/(k+h)}
    identity(((b-s)/(1+b)).subs(substitution)-h/((k+1)*(k+h)))
    identity(((b+(1+b)*s)/(b-(1-b)*s)).subs(substitution)-(2*k+1+h)/(1+h))
    q=((1+b*b)*s*s-b*b)/(b*b+(1-b*b)*s*s)
    identity(q.subs(substitution)-(1-2*k*h-h*h)/(2*k*k+2*k*h+h*h-1))
    eta=(b-s)/(1+b)
    factor=(b+(1+b)*s)/(b-(1-b)*s)
    # After moving the x-products to the right, these are the squared tight
    # first two links of the displayed height-three amplitudes. At (4.4)
    # sqrt(eta)*factor=Q(s). The apex link then has value s.
    identity((s-eta*factor)**2-b*b*(1-eta)*(1-eta*factor**2))
    identity((s-q*s)**2-b*b*(1-q*q)*(1-s*s))
    A=2*k+1+h; B=1+h; C=1-2*k*h-h*h; E=(k+1)*(k+h)
    den=2*k*k+2*k*h+h*h-1
    identity(h*A*A*den**2-E*B*B*C*C+k*(k+h+1)*pk)
    # Positivity on the admissible branch: C>0 by hypothesis; den>=1
    # for k>=1 and h>0. The radicand, E and B are then strictly positive.
    X=lambda w:2*w/(1+w*w)
    Y=lambda w:(1-w*w)/(1+w*w)
    expression=((X(u)*X(v)+b*Y(u)*Y(v)-b)*(1+u*u)*(1+v*v)
                +2*(b*(u*u+v*v)-2*u*v))
    identity(expression)
    return {"P1_factorization":"zero residual","K2_cubic_substitution":"zero residual",
            "K3_output_polynomial_substitution":"zero residual",
            "equation_4.4":["radicand","left rational factor","right rational factor",
                            "cleared signed residual = -k(k+h+1) P_k(h)"],
            "height_three_optimal_amplitudes":"both squared internal link residuals vanish",
            "equation_5.1":"cleared identity has zero residual"}


def horner_checks():
    records=[]
    for n,expected in ((N,181),(N+1,-31)):
        H=1
        for j,coeff in enumerate((-12,36,-8,-96,96,64),1):
            H=n*H+coeff*D**j
        quotient,remainder=divmod(H,D**5)
        x=Fraction(n,D)
        direct=x**6-12*x**5+36*x**4-8*x**3-96*x**2+96*x+64
        assert H==D**6*direct and quotient==expected and 0<remainder<D**5
        assert 0<x-3<Fraction(1,200) and 4*(x-3)+(x-3)**2<1
        records.append({"n":str(n),"D":str(D),"H6":str(H),
                        "divisor":"10^95","quotient":quotient,"remainder":str(remainder)})
    assert Fraction(N+1,D)-Fraction(N,D)==Fraction(1,D)
    return records


def example_checks():
    R=sp.Rational
    b=R(1,2); c=R(5,13); s=b-(1+b)*c*c
    assert s==R(47,169)
    def second(x): return sp.sqrt(1-x*x)
    def link(x,y): return x*y+b*second(x)*second(y)
    rows=[[0,0,R(3,5),1],[c,c,R(3,5),1]]
    expected=[[-b,b,R(2,5),R(3,5)],[-s,R(97,169),R(3,5),R(3,5)]]
    base_vectors=[sp.Matrix([1,0]),sp.Matrix([-b,sp.sqrt(3)/2]),sp.Matrix([-b,-sp.sqrt(3)/2])]
    for xs,table in zip(rows,expected):
        observed=[xs[0]**2-b*(1-xs[0]**2)]+[link(x,y) for x,y in zip(xs,xs[1:])]
        assert observed==table
        vectors=[sp.Matrix([(-1)**i*x,*(second(x)*u)]) for i,x in enumerate(xs[:3]) for u in base_vectors]
        vectors.append(sp.Matrix([-1,0,0]))
        edges=[(i,j) for i in range(3) for j in range(i+1,3)]
        edges += [(3*i+u,3*(i+1)+v) for i in range(2) for u in range(3) for v in range(3) if u!=v]
        edges += [(6+u,9) for u in range(3)]
        assert len(edges)==18 and len(set(edges))==18
        assert all(y.dot(y)==1 for y in vectors)
        assert all(vectors[u].dot(vectors[v])<=-s for u,v in edges)
    x,b,s=R(3,5),R(3,4),R(93,125)
    K=b*second(x); den=x*x+K*K
    assert K==x and s/K==R(31,25)
    meet=[(R(7,25),R(24,25)),(R(24,25),R(7,25))]
    for y,v in meet:
        assert y*y+v*v==1 and x*y+K*v==s
    assert (s*x+K*sp.sqrt(den-s*s))/den==R(24,25)
    return {"weak_slope":"47/169","amplitude_table":[list(map(str,row)) for row in expected],
            "lifted_weak_colorings":2,"unit_vectors_per_coloring":10,"edges_per_coloring":18,
            "figure_1":{"K":"3/5","line_intercept":"31/25",
                        "endpoints":[list(map(str,pt)) for pt in meet],"maximum":"24/25"}}


def polynomial_spec(case):
    margin="Fraction(1,10**18)"
    value="x**6-12*x**5+36*x**4-8*x**3-96*x**2+96*x+64"
    negative_derivative="-6*x**5+60*x**4-144*x**3+24*x*x+192*x-96"
    lo=f"Fraction({N},{D})"; hi=f"Fraction({N+1},{D})"
    expr,left,right={
        "left":(f"({value})-{margin}","Fraction(3)",lo),
        "right":(f"-({value})-{margin}",hi,"Fraction(13,4)"),
        "decreasing":(f"({negative_derivative})-1","Fraction(3)","Fraction(13,4)")
    }[case]
    return (f"from fractions import Fraction\nfrom certo import NonnegSpec\n"
            f"from certo.polynomials import Poly\nx=Poly.var(('x',),'x')\n"
            f"def spec():\n    return NonnegSpec(poly={expr},box={{'x':({left},{right})}},"
            f"title='K3 height three polynomial: {case}')\n").encode()


def check_certo(out,make):
    exe=shutil.which("certo")
    if not exe: raise SystemExit("Activate the environment containing certo.")
    directory=out/"certo_algebra"; directory.mkdir(exist_ok=True)
    for case in ("left","right","decreasing"):
        saved=directory/(case+".json.gz")
        with TemporaryDirectory() as tmp:
            work=Path(tmp); (work/"spec.py").write_bytes(polynomial_spec(case))
            if make:
                proc=subprocess.run([exe,"nonneg","spec.py","--oneline","--cert","proof.json"],
                                    cwd=work,check=True,capture_output=True,text=True)
                assert proc.stdout.startswith("proved\tunsat"),proc.stdout
                saved.write_bytes(gzip.compress((work/"proof.json").read_bytes(),mtime=0))
            (work/"proof.json").write_bytes(gzip.decompress(saved.read_bytes()))
            replay=subprocess.run([exe,"verify","--oneline","--spec","spec.py","proof.json"],
                                  cwd=work,check=True,capture_output=True,text=True)
            assert replay.stdout.startswith("valid\tcomplete"),replay.stdout


def main():
    if not __debug__: raise SystemExit("Run without Python -O.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--results",type=Path,default=ROOT/"results")
    parser.add_argument("--make-certs",action="store_true")
    args=parser.parse_args()
    data={"identities":equation_checks(),"horner":horner_checks(),"examples":example_checks()}
    check_certo(args.results,args.make_certs)
    data["certo_polynomial_certificates"]={
        "left":"R(z) >= 10^-18 from 3 to the lower endpoint",
        "right":"R(z) <= -10^-18 from the upper endpoint to 13/4",
        "decreasing":"R'(z) <= -1 on [3,13/4]"}
    print(json.dumps(data,indent=2))


if __name__=="__main__": main()
