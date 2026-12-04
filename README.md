# Aztec diamond theorem

The Aztec diamond of order `n` is the set of unit lattice squares whose centres `(x, y)` (both half-integers) satisfy `|x| + |y| ≤ n`. A domino tiling is a set of dominoes (pairs of edge-sharing squares of the region) such that every square of the region lies in exactly one domino. For every natural number `n` (including `n = 0`, the empty region with one empty tiling), the number of domino tilings of the Aztec diamond of order `n` is `2 ^ (n(n+1)/2)`. The count is `Nat.card`, so the statement also asserts that there are finitely many tilings.

**Source:** Wikipedia, "Aztec diamond"; N. Elkies, G. Kuperberg, M. Larsen, J. Propp, "Alternating-sign matrices and domino tilings. I", *J. Algebraic Combin.* 1 (1992) 111–132.
**Status:** verified, Tier 3.

## What is checked

`Theorems/AztecDiamond/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.
The proof is carried out on `B.Statement` and transferred to `A` via `Equiv.lean`.

## Proof

The proof is a complementation argument, pure finset counting, not condensation, domino shuffling or Lindström–Gessel–Viennot. Fix `m ≥ 1` and let `V m` be the `m²` lattice points of parity `m - 1` with `|x| + |y| ≤ m - 1`. Each domino of the order-`m` diamond and of the order-`(m-1)` diamond has a middle segment with exactly one endpoint in `V m`, so a tiling of either is a choice of segments at each point of `V m`. Grouping by which of the four squares around each point are covered, the count is a sum over patterns `X` of `∏_P g (X P)`. Complementing the pattern at every point maps patterns for order `m - 1` to patterns for order `m`, and the local identity `g Yᶜ ^ 2 * 2 ^ |Y| = 4 * g Y ^ 2` together with `|V m| = m²` and `|AD(k)| = 2k(k+1)` gives `T(m) = 2 ^ m * T(m - 1)`.

Main Mathlib lemmas: `Finset.card_nbij'`, `Finset.card_bij`, `Finset.card_eq_sum_card_fiberwise`, `Fintype.card_piFinset`, `Finset.sum_nbij'`, `Finset.prod_pow_eq_pow_sum`, `Finset.card_sdiff_of_subset`, `Nat.pow_left_injective`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
