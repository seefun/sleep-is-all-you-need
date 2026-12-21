"""Exact finite-budget guarantees from Theorem 4, using only the standard library.

For a target p/q, define H_0 = 0 and H_{j+1} = floor(p * (H_j + 1) / q).
By Theorem 4, b visits guarantee p/q exactly when

    q * (2*n - 1) <= p*n  and  q * (H_b + n) <= p * (H_b + 1).

Every worst-case ratio is a ratio of two bills, and the prophet's bill is at
most n, so an optimal ratio has a denominator at most n.  We therefore inspect
each denominator 1..n and binary-search its least feasible numerator.
"""

from fractions import Fraction


def feasible(n, b, p, q):
    """Whether b visits can guarantee ratio p/q when the initial quote is n."""
    if n < 1 or b < 0 or p < 1 or q < 1:
        raise ValueError("n, p and q must be positive; b must be nonnegative")
    if q * (2 * n - 1) > p * n:
        return False
    h = 0
    for _ in range(b):
        h = p * (h + 1) // q
    return q * (h + n) <= p * (h + 1)


def optimal_guarantee(n, b):
    """Return the least achievable worst-case ratio as an exact Fraction."""
    if n < 1 or b < 0:
        raise ValueError("n must be positive and b must be nonnegative")
    # With no return visits, starting today at the initial quote is forced.
    if b == 0:
        return Fraction(n)
    rho = Fraction(2 * n - 1, n)
    # Theorem 3: at this budget the unrestricted optimum rho is attainable.
    if b >= (n - 1).bit_length():
        return rho
    best = None
    for q in range(1, n + 1):
        # ceil(q * rho) = ceil(q * (2*n - 1) / n)
        lo = max(q, (q * (2 * n - 1) + n - 1) // n)
        hi = n * q
        assert feasible(n, b, hi, q)
        while lo < hi:
            mid = (lo + hi) // 2
            if feasible(n, b, mid, q):
                hi = mid
            else:
                lo = mid + 1
        candidate = Fraction(lo, q)
        if best is None or candidate < best:
            best = candidate
    return best


def _text(ratio):
    return str(ratio.numerator) if ratio.denominator == 1 else str(ratio)


def main():
    import argparse

    parser = argparse.ArgumentParser(
        description="Compute exact worst-case guarantees from Theorem 4."
    )
    parser.add_argument("n", type=int, help="initial quote (positive integer)")
    parser.add_argument(
        "visits",
        nargs="?",
        type=int,
        help="return visits; omit to show every budget through the saturation point",
    )
    args = parser.parse_args()
    if args.n < 1:
        parser.error("n must be positive")
    if args.visits is not None:
        if args.visits < 0:
            parser.error("visits must be nonnegative")
        ratio = optimal_guarantee(args.n, args.visits)
        print(
            f"n = {args.n}, visits = {args.visits}: "
            f"{_text(ratio)} ({float(ratio):.9f})"
        )
        return

    saturation = (args.n - 1).bit_length()
    print(f"n = {args.n}; {saturation} visits suffice for the unrestricted optimum.")
    print("visits  best worst-case ratio")
    for b in range(saturation + 1):
        ratio = optimal_guarantee(args.n, b)
        print(f"{b:>6}  {_text(ratio):>15}  ({float(ratio):.9f})")


if __name__ == "__main__":
    main()
