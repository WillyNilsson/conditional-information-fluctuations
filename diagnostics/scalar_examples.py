"""Numerical diagnostics for exact scalar formulas, without large matrices.

These computations illustrate analytic limits. They are not general proofs.
Run with Python 3; no third-party packages are required.
"""

import json
import math
from pathlib import Path


def kappa(x):
    return 2.0 if x == 0 else x*x/(math.expm1(-x)+x)


def moment_coefficient(t,R):
    return t+t*t if R==0 else t+(math.expm1(t*R)-t*R)/(math.expm1(-R)+R)


def moments(masses, logs):
    mean = math.fsum(p*u for p,u in zip(masses,logs))
    raw = math.fsum(p*u*u for p,u in zip(masses,logs))
    return {"information": mean, "raw_second":raw, "variance":raw-mean*mean}


def sharp(B,k):
    r=math.exp(B)
    N=r*k*k+2*k+r
    a=k+r
    b=r*k+1
    logs=[2*B+math.log1p(2/(r*k)+1/(k*k))-2*math.log1p(r/k),
          math.log1p(-(r*r-1)*k/(a*b)),
          math.log1p((r*r-1)/(b*b))]
    masses=[r/N,2*k/N,r*k*k/N]
    result=moments(masses,logs)
    result.update(B=B,k=k,coefficient=kappa(2*B),
                  raw_to_information=result["raw_second"]/result["information"],
                  scaled_information=k*k*result["information"],
                  scaled_raw=k*k*result["raw_second"])
    result["positive_moments"]=[]
    for t in [0.25,1.0,2.0]:
        # Sum expm1, preserving the tiny excess above one.
        excess=math.fsum(p*math.expm1(t*u) for p,u in zip(masses,logs))
        coefficient=moment_coefficient(t,2*B)
        assert excess<=coefficient*result["information"]*(1+1e-10)
        result["positive_moments"].append({"order_t":t,"excess":excess,
             "excess_to_information":excess/result["information"],
             "sharp_coefficient":coefficient,
             "scaled_excess":k*k*excess,
             "predicted_scaled_limit":math.expm1(2*t*B)-t*(1-math.exp(-2*B))})
    assert result["raw_second"] <= kappa(2*B)*result["information"]*(1+1e-10)
    return result


def binary(p):
    logq0=math.log1p(-p-p*p)
    logq1=math.log(p)+math.log1p(p)
    logs=[math.log1p(-p-2*p*p)-2*logq0,
          2*math.log(p)-logq0-logq1,
          math.log(p)-2*logq1]
    result=moments([1-p-2*p*p,2*p*p,p],logs)
    result.update(p=p,variance_to_information=result["variance"]/result["information"],
                  log_inverse_p=-math.log(p))
    return result


def growing(m):
    L=m*math.log(2)
    p=1/(L*L)
    eta=p*p
    invD=math.exp(-L)
    masses=[(1-p)*(1-eta*p),(1-eta)*p+eta*p*p*invD,
            eta*(2*p-p*p-p*p*invD)]
    logs=[math.log1p((1-eta)*p/(1-p)),
          L-math.log(p)+math.log((1-eta)+eta*p*invD),math.log(eta)]
    result=moments(masses,logs)
    result.update(log2_D=m,p=p,information_over_sqrt_p=result["information"]/math.sqrt(p))
    return result


if __name__ == "__main__":
    output={"sharpness":[sharp(B,k) for B in [0.1,0.5,1.0,3.0]
                          for k in [10,100,1000,10000,1000000]],
            "binary_unbounded_ratio":[binary(10.0**(-k)) for k in [2,3,4,6,8,12]],
            "growing_nonvanishing_variance":[growing(m) for m in [8,32,128,512,2048,8192]]}
    path=Path(__file__).resolve().parents[1] / "results" / "scalar_examples.json"
    path.write_text(json.dumps(output,indent=2)+"\n")
    print(json.dumps({"saved":str(path),"sharpness_last":[x for x in output["sharpness"] if x["k"]==1000000 and x["B"]==1.0],
                      "binary_last":output["binary_unbounded_ratio"][-1],
                      "growing_last":output["growing_nonvanishing_variance"][-1]},indent=2))
