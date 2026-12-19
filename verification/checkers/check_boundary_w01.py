#!/usr/bin/env python3
"""Finite stage for Erdős #361 boundary e in {-2,-1,0}, w<=1, q>=23.

Analytic reduction (../../proof/boundary-exclusion.md §0, §2) leaves:
  w=0: h<=24, p<=7, P subset [1,h], sum(P)<=2h
  w=1: h<=22, p<=5, P subset [1,h], x in (h,2h], sum(P)+x<=2h
Stage 1: equation (2) for every subset sum z of X:
    ceil(z/2)+1-|X| <= max(0, z-h+e+3)
Stage 2: truncated eq. (4)/T4 with s=sum(X), B=Sigma(X) cap [4h-q,2h],
    k>=ceil(s/2)+1-|X|; applied only if k_min>=2 and B nonempty.
    Survivor if some r in {0,1,2} passes (actual r unknown at this stage).
Stage 3: exact C-filter. C=X union M, M subset (q,2q-r), |C|=h+1,
    conditions: Sigma(C) avoids [2h+1,2q-2h-1], 2m not in Sigma(C),
    |Sigma(C) cap [m,m+q]|<=h, |Sigma(C) cap [1,2q-1]|<=2h.
    DFS with monotone pruning; zero survivors required for every r.
All conditions are necessary (../../proof/boundary-exclusion.md §0, §2
stage 1-3 necessity proofs); zero final survivors excludes
the finite remainder. This is computer-assisted finite verification,
not a standalone analytic proof.
"""
import itertools
import math


def subset_sums(X):
    s = {0}
    for x in X:
        s |= {v + x for v in list(s)}
    return s


def eq2_ok(X, h, e):
    a = len(X)
    return all(math.ceil(z / 2) + 1 - a <= max(0, z - h + e + 3)
               for z in subset_sums(X))


def t4_ok(X, h, e, q):
    a = len(X)
    s = sum(X)
    kmin = math.ceil(s / 2) + 1 - a
    B = [b for b in subset_sums(X) if 4 * h - q <= b <= 2 * h]
    if kmin < 2 or not B:
        return True  # T4 not applicable; candidate passes to stage 3
    return any(h >= 2 * kmin + len(B) - 4 - max(0, 2 * e + 3 + r)
               for r in range(3))


def c_filter_count(X, h, q, r):
    """Count M with C=X+M, |C|=h+1, passing the four necessary conditions."""
    m = 3 * q - r
    c = 2 * q - r
    need = h + 1 - len(X)
    if need < 0:
        return 0, 0
    cand = [y for y in range(q + 1, c)
            if not (2 * h + 1 <= y <= 2 * q - 2 * h - 1)]
    cap = (1 << (2 * m + 1)) - 1
    i_mask = sum(1 << t for t in range(2 * h + 1, 2 * q - 2 * h))
    z_mask = sum(1 << t for t in range(m, m + q + 1))
    n_mask = sum(1 << t for t in range(1, 2 * q))

    def sigma_of(vals):
        sig = 1
        for v in vals:
            sig = (sig | (sig << v)) & cap
        return sig

    def ok(sig):
        return (not (sig & i_mask)
                and not (sig >> (2 * m)) & 1
                and (sig & z_mask).bit_count() <= h
                and (sig & n_mask).bit_count() <= 2 * h)

    base = sigma_of(X)
    if not ok(base):
        return 0, 1
    count = 0
    nodes = 0

    def dfs(i, chosen, sig):
        nonlocal count, nodes
        nodes += 1
        if chosen == need:
            count += 1
            return
        if i >= len(cand) or chosen + (len(cand) - i) < need:
            return
        y = cand[i]
        ns = (sig | (sig << y)) & cap
        if ok(ns):
            dfs(i + 1, chosen + 1, ns)
        dfs(i + 1, chosen, sig)

    dfs(0, 0, base)
    return count, nodes


def main():
    total_final = 0
    for e in (-2, -1, 0):
        for h in range(1, 25):
            if (5 * h - e) % 2:
                continue
            q = (5 * h - e) // 2
            if q < 23:
                continue
            # w = 0 candidates
            w0 = [P for p in range(8)
                  for P in itertools.combinations(range(1, h + 1), p)
                  if sum(P) <= 2 * h and eq2_ok(P, h, e)
                  and t4_ok(P, h, e, q)]
            # w = 1 candidates (analytic h<=22)
            w1 = []
            if h <= 22:
                for p in range(6):
                    for P in itertools.combinations(range(1, h + 1), p):
                        for x in range(h + 1, 2 * h + 1):
                            if sum(P) > 2 * h - x:
                                continue
                            X = P + (x,)
                            if eq2_ok(X, h, e) and t4_ok(X, h, e, q):
                                w1.append(X)
            final = 0
            nodes = 0
            for X in w0 + w1:
                for r in range(3):
                    cnt, nd = c_filter_count(X, h, q, r)
                    final += cnt
                    nodes += nd
            total_final += final
            print(f"e={e} h={h} q={q} stage12_w0={len(w0)} "
                  f"stage12_w1={len(w1)} c_nodes={nodes} "
                  f"final_survivors={final}")
    print(f"TOTAL final_survivors={total_final}")
    assert total_final == 0
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
