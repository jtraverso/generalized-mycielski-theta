"""Multiprecision numerical height stress test; see Theorem 5.1 and [1, Thm 2]."""
from argparse import ArgumentParser
import csv
import json
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parent
INPUTS = ("2","2.001","2.1","3","5","20")


def feasible(b, deficit, r):
    # The trial variable is delta=b-s. This avoids subtracting two nearly
    # equal roots when the increment has more than 100 leading zeroes.
    s=b-deficit
    x=mp.sqrt(deficit/(1+b))
    for _ in range(r-1):
        if x>=s: return True
        x2=x*x
        den=b*b+(1-b*b)*x2
        difference=(1-b*b)*x2+deficit*(2*b-deficit)
        x=(s*x+b*mp.sqrt((1-x2)*difference))/den
    return x>=s


def bracket(b,r,previous):
    # Bracketing uses only the scalar decision test. The height estimates
    # under test are never used to set or update the trial interval.
    high=min(b,previous*2)
    while not feasible(b,high,r):
        if high==b: raise RuntimeError("Could not locate a feasible slope")
        high=min(b,high*2)
    while feasible(b,high/2,r): high/=2
    low=high/2
    for _ in range(152):
        mid=(low+high)/2
        if feasible(b,mid,r): high=mid
        else: low=mid
    return low,high


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--results",type=Path,default=ROOT/"results")
    args=parser.parse_args()
    if not __debug__: raise SystemExit("Run without Python -O.")
    mp.mp.dps=220
    rows=[]; r2=[]; endpoint=[]; interior=0
    for label in INPUTS:
        t=mp.mpf(label); b=1/(t-1); previous=b
        if t>2:
            q=t-1+mp.sqrt(t*(t-2))
            d=1+mp.sqrt(2/b)/(q-1)
            lower=1/(b*b*d*d); upper=4*(1+b)**2/(b*b)
        for r in range(1,41):
            low,high=bracket(b,r,previous)
            previous=(low+high)/2
            assert (high-low)/low < mp.mpf("1e-44")
            vlo=low/(b*(b-low)); vhi=high/(b*(b-high))
            delta=(vlo+vhi)/2
            row=dict(t=label,height=r,increment=mp.nstr(delta,40),
                     relative_bracket_width=mp.nstr((vhi-vlo)/delta,8),
                     scaled_increment="",lower_scaled="",upper_scaled="",
                     endpoint_ratio="",r2_reference="")
            if t==2:
                angle=mp.pi/(2*r+1)
                ref=2*mp.sin(angle/2)**2/mp.cos(angle)
                assert vlo<=ref<=vhi
                ratio=delta/(mp.pi**2/(8*r*r)); endpoint.append(ratio)
                row["endpoint_ratio"]=mp.nstr(ratio,36)
            else:
                factor=q**(2*r)
                assert lower<=vlo*factor<=vhi*factor<=upper
                interior+=1
                row.update(scaled_increment=mp.nstr(delta*factor,40),
                           lower_scaled=mp.nstr(lower,40),upper_scaled=mp.nstr(upper,40))
            if r==2:
                reference=(4*t/3)*mp.cos(mp.acos(1-27/(4*t)+27/(4*t*t))/3)-t/3+1
                assert vlo<=reference-t<=vhi
                r2.append(abs(delta-(reference-t)))
                row["r2_reference"]=mp.nstr(reference,40)
            rows.append(row)
    args.results.mkdir(parents=True,exist_ok=True)
    with (args.results/"height.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
    print(json.dumps(dict(decimal_working_precision=mp.mp.dps,interior_pairs=interior,
            endpoint_pairs=len(endpoint),total_rows=len(rows),heights=[1,40],
            interior_inputs=list(INPUTS[1:]),closed_height_two_comparisons=len(r2),
            largest_absolute_height_two_discrepancy=mp.nstr(max(r2),14),
            endpoint_ratio_height_40=mp.nstr(endpoint[-1],22),
            largest_input_height_40_increment=rows[-1]["increment"]),indent=2))


if __name__=="__main__": main()
