#!/usr/bin/env python3
"""Independent numerical diagnostics for the written theorems, not proofs.

Run from any directory.  All randomness has a fixed seed; no network is used.
Sharpness is evaluated from three cell classes at 70-digit precision, without
allocating the growing probability tables. Matrix tests use actual complex
density matrices, partial traces and matrix logarithms.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

import mpmath as mp
import numpy as np
import scipy.linalg as la

ROOT = Path(__file__).resolve().parents[1]
RNG = np.random.default_rng(20261213)


def kappa(x: float) -> float:
    if abs(x) < 1e-5:
        return 2.0 + 2.0*x/3.0 + x*x/18.0 - x**3/270.0
    return x*x/(x + math.expm1(-x))


def state(d: int, width: float) -> np.ndarray:
    z = RNG.normal(size=(d, d)) + 1j*RNG.normal(size=(d, d))
    u, _ = la.qr(z)
    ell = RNG.uniform(0, width, d)
    ell[0], ell[-1] = 0, width
    p = np.exp(ell-width)
    p /= p.sum()
    return (u*p) @ u.conj().T


def marginal(rho: np.ndarray, dims: tuple[int, ...], keep: tuple[int, ...]) -> np.ndarray:
    shape = list(dims)
    out = rho.reshape(tuple(shape+shape))
    for i in reversed(range(len(dims))):
        if i not in keep:
            out = np.trace(out, axis1=i, axis2=i+len(shape))
            del shape[i]
    n = math.prod(shape)
    return out.reshape(n, n)


def lift(op: np.ndarray, keep: tuple[int, ...], dims: tuple[int, ...]) -> np.ndarray:
    rest = tuple(i for i in range(len(dims)) if i not in keep)
    order = keep + rest
    base = np.kron(op, np.eye(math.prod(dims[i] for i in rest)))
    order_dims = tuple(dims[i] for i in order)
    inv = tuple(order.index(i) for i in range(len(dims)))
    axes = inv + tuple(i+len(dims) for i in inv)
    return base.reshape(order_dims+order_dims).transpose(axes).reshape(rho_dim(dims), -1)


def rho_dim(dims: tuple[int, ...]) -> int:
    return math.prod(dims)


def logmatrix(rho: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    p, u = la.eigh(rho)
    if p[0] <= 0:
        raise AssertionError('Diagnostics require faithful matrices.')
    return (u*np.log(p)) @ u.conj().T, p


def cmi_data(rho: np.ndarray, dims: tuple[int, int, int]) -> dict:
    a, b, c = dims
    lr, p = logmatrix(rho)
    lab, _ = logmatrix(marginal(rho, dims, (0, 1)))
    lbc, _ = logmatrix(marginal(rho, dims, (1, 2)))
    lb, _ = logmatrix(marginal(rho, dims, (1,)))
    lt = np.kron(lab, np.eye(c)) + np.kron(np.eye(a), lbc) - np.kron(np.eye(a), np.kron(lb, np.eye(c)))
    defect = lr-lt
    info = np.trace(rho@defect).real
    raw = np.trace(rho@defect@defect).real
    var = raw-info*info
    teig, tu = la.eigh(lt)
    z = np.exp(teig).sum()
    width = math.log(p[-1]/p[0])
    upper = kappa(2*width)*info
    tightened = kappa(2*width)*(info+z-1)
    peig, pu = la.eigh(rho)
    overlap = np.abs(pu.conj().T@tu)**2
    w = peig[:, None]*overlap
    ns = np.log(peig[:, None])-teig[None, :]
    ns_raw = np.sum(w*ns*ns)
    ns_mean = np.sum(w*ns)
    ns_laplace = np.sum(w*np.exp(-ns))
    tol = 2e-10*max(1.0, upper, raw)
    assert info >= -tol and var >= -tol and z <= 1+tol
    assert raw <= upper+tol and raw <= tightened+tol
    assert np.max(ns) <= 2*width+tol
    assert abs(ns_raw-raw) < tol and abs(ns_mean-info) < tol and abs(ns_laplace-z) < tol
    for t in (0.25, 1.0, 2.0):
        R = 2*width
        coef = t + (math.expm1(t*R)-t*R)/(R+math.expm1(-R))
        moment = float(np.sum(w*np.exp(t*ns)))
        assert moment <= 1+coef*info+tol*max(1.0, moment)
    return {'width': width, 'cmi': info, 'raw': raw, 'variance': var,
            'bound': upper, 'mass': z, 'bound_slack': upper-raw,
            'ns_raw_error': abs(ns_raw-raw)}


def sharpness() -> list[dict]:
    mp.mp.dps = 70
    out = []
    for B in ('0.1', '1', '3'):
        v = mp.mpf(B)
        r = mp.exp(v)
        target = 4*v*v/(2*v-1+mp.exp(-2*v))
        for k in (3, 10, 100, 10000, 1000000):
            z = r*k*k+2*k+r
            a, b = k+r, r*k+1
            weights = [r/z, 2*k/z, r*k*k/z]
            logs = [mp.log(r*z/(a*a)), mp.log(z/(a*b)), mp.log(r*z/(b*b))]
            mean = sum(w*x for w, x in zip(weights, logs))
            raw = sum(w*x*x for w, x in zip(weights, logs))
            assert raw <= target*mean
            moments = {}
            for t in map(mp.mpf, ('0.25', '1', '2')):
                coef = t+(mp.exp(2*t*v)-1-2*t*v)/(2*v-1+mp.exp(-2*v))
                moment = sum(w*mp.exp(t*x) for w, x in zip(weights, logs))
                assert moment <= 1+coef*mean
                moments[str(t)] = {'ratio': float((moment-1)/mean), 'coefficient': float(coef)}
            out.append({'B': float(v), 'n': k+1, 'cmi': float(mean),
                        'raw_over_cmi': float(raw/mean), 'variance_over_cmi': float(raw/mean-mean),
                        'optimal_coefficient': float(target), 'moment_ratios': moments})
    return out


def lattice_diagnostics() -> list[dict]:
    h, dims = 3, (2, 2, 2, 2)
    rho0 = np.array([[1.0]])
    for j in range(4):
        rho0 = np.kron(rho0, state(2, 0.3+0.2*j))
    rho1 = state(16, 2.0)
    results = []
    for mix in (0.0, 0.0001, 0.01, 0.1, 0.5):
        rho = (1-mix)*rho0 + mix*rho1
        p, q = la.eigh(rho)
        root = (q*np.sqrt(p))@q.conj().T
        v, ent, widths, ops = [], [], [], []
        for s in range(1 << h):
            keep = (0,) + tuple(j+1 for j in range(h) if s & (1 << j))
            red = marginal(rho, dims, keep)
            lr, peig = logmatrix(red)
            entropy = -np.trace(red@lr).real
            op = lift(-lr, keep, dims)-entropy*np.eye(16)
            v.append((op@root).reshape(-1))
            ent.append(entropy)
            widths.append(math.log(peig[-1]/peig[0]))
            ops.append(op)
        v = np.stack(v, axis=1)
        model = np.stack([v[:, 0]+sum((v[:, 1 << j]-v[:, 0]
                                     for j in range(h) if s & (1 << j)), start=np.zeros(256, complex))
                          for s in range(1 << h)], axis=1)
        maxdef, maxinfo, maximag = 0.0, 0.0, 0.0
        B = max(widths)
        for x in range(1 << h):
            for y in range(1 << h):
                defect = v[:, x]+v[:, y]-v[:, x & y]-v[:, x | y]
                info = ent[x]+ent[y]-ent[x & y]-ent[x | y]
                d2 = float(np.vdot(defect, defect).real)
                assert d2 <= kappa(2*widths[x | y])*max(0.0, info)+2e-10
                imag = abs(np.vdot(v[:, x], v[:, y]).imag)
                assert imag <= min(la.norm(v[:, x]), la.norm(v[:, y]))*math.sqrt(max(d2, 0))+2e-10
                maxdef, maxinfo, maximag = max(maxdef, d2), max(maxinfo, info), max(maximag, imag)
        error = np.sum(np.abs(v-model)**2, axis=0)
        for s in range(1 << h):
            assert error[s] <= max(s.bit_count()-1, 0)**2*maxdef+2e-10
        gram = (v.conj().T@v).real
        eig = la.eigvalsh(gram)[::-1]
        tail = max(0.0, float(eig[h+1:].sum()))
        bound = 8*(h-1)**2*kappa(2*B)*maxinfo
        assert tail <= float(error.sum())+2e-10
        assert tail <= bound+2e-10
        results.append({'mixture': mix, 'maximum_ssa_deficit': maxinfo, 'maximum_union_width': B,
                        'tail_beyond_four_modes': tail, 'reconstruction_squared_error': float(error.sum()),
                        'certified_tail_bound': bound, 'maximum_imaginary_gram_entry': maximag})
    return results


def main() -> None:
    random_cases = []
    for dims in ((2, 1, 2), (2, 2, 2), (2, 2, 3)):
        for width in (0.1, 0.5, 1.0, 3.0, 7.0):
            for _ in range(20):
                random_cases.append(cmi_data(state(math.prod(dims), width), dims))
    near_markov = []
    base = np.kron(state(4, 1.0), state(4, 1.5))
    pert = state(16, 2.0)
    for e in (0.0, 1e-5, 1e-4, 1e-3, 1e-2, 0.1):
        d = cmi_data((1-e)*base+e*pert, (2, 4, 2))
        near_markov.append({'perturbation': e, **d})
    result = {'status': 'passed', 'seed': 20261213,
              'scope': 'Finite diagnostics. The analytic proofs are in MANUSCRIPT.md.',
              'matrix_case_count': len(random_cases), 'near_markov_case_count': len(near_markov),
              'max_ns_second_moment_discrepancy': max(x['ns_raw_error'] for x in random_cases+near_markov),
              'minimum_random_bound_slack': min(x['bound_slack'] for x in random_cases),
              'near_markov_cases': near_markov, 'sharpness': sharpness(),
              'lattice_cases': lattice_diagnostics(),
              'versions': {'python': sys.version.split()[0], 'numpy': np.__version__,
                           'scipy': __import__('scipy').__version__, 'mpmath': mp.__version__}}
    target = ROOT/'results'/'diagnostics.json'
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'matrix_case_count', 'near_markov_case_count',
                                           'max_ns_second_moment_discrepancy', 'minimum_random_bound_slack')}))


if __name__ == '__main__':
    main()
