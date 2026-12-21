"""Small finite games and the article's tables. Only the Python standard library."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, isqrt


def response(c, r, b):
    t = 0
    for _ in range(b):
        if t + c[t] <= r * (t + 1):
            break
        t = min(int(r * (t + 1)), c[t] - 1)
    return t


def certificate(n, b, r):
    h = left = 0
    for _ in range(b):
        h = int(r * (h + 1))
        left = (r.numerator * (left + 1) - 1) // r.denominator
    assert h + n <= r * (h + 1) and r >= F(2*n-1, n)
    assert left + n >= r * (left + 1) or r == F(2*n-1, n)
    return h, left


def independent_game(n):
    # The prophet can always start at 0 for n. An extension after n cannot help.
    # Stop actions in this finite regression are restricted to 0,...,n-1.
    paths = [(n,) + tuple(reversed(p))
             for p in combinations_with_replacement(range(n+1), n)]
    assert len(paths) == comb(2*n, n)
    opt = {p: min(t+x for t, x in enumerate(p)) for p in paths}
    roots = {p[:1] for p in paths}
    bills = {}
    for c in paths:
        for t in range(n):
            h = c[:t+1]
            r = F(t + c[t], opt[c])
            if h not in bills or r > bills[h]:
                bills[h] = r
    assert roots == {(n,)}

    @lru_cache(None)
    def game(h, b):
        # Enumerate every allowed appointment. The opponent selects the
        # revealed history. This recursion does not use the horizon formula.
        value = bills[h]
        if b:
            for delay in range(1, n-len(h)+1):
                branches = combinations_with_replacement(range(h[-1]+1), delay)
                worst = max(game(h + tail[::-1], b-1) for tail in branches)
                value = min(value, worst)
        return value

    rho = F(2*n-1, n)
    optima = [game((n,), b) for b in range(n)]
    assert optima.index(rho) == (n-1).bit_length()
    target_count = 0
    for b, r in enumerate(optima):
        certificate(n, b, r)
        # Compare both sides of the feasibility test, including failures,
        # exact ties and unreduced fractions. The game above never uses H.
        for q in range(1, n+1):
            for p in range(q, n*q+1):
                h = 0
                for _ in range(b):
                    h = p*(h+1) // q
                passes = q*(2*n-1) <= p*n and q*(h+n) <= p*(h+1)
                assert passes == (r <= F(p, q)), (n, b, p, q, r)
                target_count += 1
        worst = F(0)
        for c, oracle in opt.items():
            t = response(c, r, b)
            assert 0 <= t < n
            worst = max(worst, F(t + c[t], oracle))
        assert worst == r, (n, b, worst, r)
    for d in range(n+1):
        worst = max(F(d+p[d], v) for p, v in opt.items())
        assert worst == max(d, F(d+n, min(n, d+1)))
    worst_ratio = worst_excess = 0
    for c, oracle in opt.items():
        t = next(i for i, x in enumerate(c) if x <= i+1)
        worst_ratio = max(worst_ratio, F(t+c[t], oracle))
        worst_excess = max(worst_excess, t+c[t]-oracle)
    assert (worst_ratio, worst_excess) == (rho, n-1)
    print("n =", n, "| paths", len(paths), "| game values", *optima)
    return len(paths), target_count, optima


def tables():
    for n in range(1, 257):
        k = isqrt(n)
        d = 0 if n == 1 else k + (n > k*k+k+1)
        ratios = [max(j, F(j+n, min(n, j+1))) for j in range(n+1)]
        assert ratios[d] == min(ratios)
        if n in (42, 43, 44):
            best = [i for i, val in enumerate(ratios) if val == ratios[d]]
            assert best == {42: [6], 43: [6, 7], 44: [7]}[n]
            assert ratios[7] - ratios[6] == F(43-n, 7)
            print("Table 1:", n, ratios[6], ratios[7], best)
    data = [(F(42), 0, 0, []), (F(48,7), 6, 6, [6]),
            (F(56,15), 14, 14, [3,14]), (F(8,3), 24, 21, [2,8,24]),
            (F(76,35), 34, 34, [2,6,15,34]), (F(2), 62, 31, [2,6,14,30,41]),
            (F(83,42), 63, 63, [1,3,7,15,31,41])]
    for b, (r, h, left, dates) in enumerate(data):
        assert certificate(42,b,r) == (h,left)
        assert [response([42]*43, r, j+1) for j in range(b)] == dates
        print("Table 2:", b,r,h,left,dates)
    c = [9,9,7,6,3,0]
    assert [i+x for i,x in enumerate(c)] == [9,10,9,9,7,5]
    assert next(i for i,x in enumerate(c) if x <= i+1) == 4
    i, dates = 0, [0]
    while c[i] > i+1:
        i = min(2*i+1, c[i]-1)
        dates.append(i)
    assert dates == [0,1,3,5]
    print("Table 3: sparse calendar", dates)


def guarantees(results):
    if __package__:
        from .guarantee import optimal_guarantee
    else:
        from guarantee import optimal_guarantee

    # The calculator uses only Theorem 4, not the independent finite game.
    for n, (_, _, optima) in enumerate(results, 1):
        assert [optimal_guarantee(n, b) for b in range(len(optima))] == optima
    year = [F(365), F(96, 5), F(29, 4), F(9, 2), F(156, 47), F(142, 51),
            F(19, 8), F(32, 15), F(2), F(729, 365)]
    assert [optimal_guarantee(365, b) for b in range(len(year))] == year
    for n in range(1, 65):
        saturation = (n - 1).bit_length()
        values = [optimal_guarantee(n, b) for b in range(saturation + 1)]
        assert values[0] == n and values[-1] == F(2*n-1, n)
        assert all(x >= y for x, y in zip(values, values[1:]))
    print("Exact budget-guarantee calculator passed.")


def society():
    for m in range(2, 6):
        for n in range(1, 8):
            scores = {s: sum(s) + s.count(min(s))*n for s in product(range(4),repeat=m)}
            best = min(scores.values())
            assert best == n+m-1
            winners = {s for s,v in scores.items() if v == best}
            if n == 1:
                # Starting together ties with a single inventor at this boundary.
                assert (0,) * m in winners and (0,) + (1,) * (m-1) in winners
                continue
            assert winners == {tuple(int(i != j) for j in range(m)) for i in range(m)}
            for i in range(m):
                bills = [s[i] + (n if s[i] == min(s) else 0) for s in winners]
                assert min(bills) == 1 and bills.count(1) == m-1
            assert n-(m-1)*F(n-1,m) == 1+F(n-1,m) == F(best,m)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    results = [independent_game(n) for n in range(1, 9)]
    paths = sum(count for count, _, _ in results)
    targets = sum(count for _, count, _ in results)
    assert (paths, targets) == (17576, 4488)
    print("Total paths:", paths)
    print("Rational target cases:", targets)
    tables()
    guarantees(results)
    society()
    print("Finite regressions passed.")
