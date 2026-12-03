import Mathlib

/-!
# Aztec diamond theorem: statement B (Gauss, blind to A)

Source (Wikipedia, "Aztec diamond"; Elkies–Kuperberg–Larsen–Propp 1992):

> an Aztec diamond of order *n* consists of all squares of a square lattice whose centers (*x*,*y*)
> satisfy |*x*| + |*y*| ≤ *n*. [...] the square lattice consists of unit squares with the origin as a
> vertex of 4 of them, so that both *x* and *y* are half-integers.
>
> The Aztec diamond theorem states that the number of domino tilings of the Aztec diamond of order
> *n* is 2^(n(n+1)/2).

## Mapping, one line per part of the quote

* "unit squares with the origin as a vertex of 4 of them" → a square is named by its lower-left
  corner `(i, j) : ℤ × ℤ`; it is `[i, i+1] × [j, j+1]`, with centre `(i + ½, j + ½)`.
* "both x and y are half-integers" → the centre is `(i + ½, j + ½)`, so `2x = 2i+1`, `2y = 2j+1`.
* "|x| + |y| ≤ n" → `InDiamond n (i, j) : |2i+1| + |2j+1| ≤ 2n` (the source inequality times 2,
  so everything stays in `ℤ`).
* "Aztec diamond of order n" → `diamond n : Finset (ℤ × ℤ)`, the squares with `InDiamond`
  (`mem_diamond` shows the bounding box loses nothing).
* "domino" (two squares of the region sharing an edge) → `dominoes n`: the two-element sets
  `{p, q}` with `p, q ∈ diamond n` and `Adjacent p q : |p.1 - q.1| + |p.2 - q.2| = 1`.
* "domino tiling" (a set of dominoes, every square in exactly one) → `IsTiling n T`: for every
  square `p` of the diamond, exactly one domino of `T` contains `p`. `T` ranges over subsets of
  `dominoes n`, so tilings are counted as unordered, unlabelled sets of dominoes.
* "the number of domino tilings ... is 2^(n(n+1)/2)" →
  `(tilings n).card = 2 ^ (n * (n + 1) / 2)` (natural numbers; `n(n+1)` is even, so `/` is exact).
* "n is a fixed integer" → `n : ℕ`, and **order 0 is included**: `diamond 0` is empty, with
  exactly one (empty) tiling, matching `2 ^ 0 = 1`.
-/

namespace TuriMath.AztecDiamond.B

/-- The square with lower-left corner `(i, j)` (centre `(i + ½, j + ½)`) lies in the Aztec diamond
of order `n`: `|i + ½| + |j + ½| ≤ n`, multiplied by 2. -/
def InDiamond (n : ℕ) (p : ℤ × ℤ) : Prop :=
  |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * (n : ℤ)

instance (n : ℕ) (p : ℤ × ℤ) : Decidable (InDiamond n p) := by
  unfold InDiamond; infer_instance

/-- The Aztec diamond of order `n`, as a finite set of squares (named by lower-left corners).
Every square in it has both coordinates in `[-n, n-1]`; see `mem_diamond`. -/
def diamond (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1) ×ˢ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).filter (InDiamond n)

/-- Two unit squares share an edge. -/
def Adjacent (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

instance (p q : ℤ × ℤ) : Decidable (Adjacent p q) := by
  unfold Adjacent; infer_instance

/-- All dominoes in the diamond of order `n`: sets `{p, q}` of two edge-adjacent squares of it. -/
def dominoes (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  ((diamond n ×ˢ diamond n).filter (fun pq => Adjacent pq.1 pq.2)).image
    (fun pq => ({pq.1, pq.2} : Finset (ℤ × ℤ)))

/-- `T` is a domino tiling of the diamond: every square lies in exactly one domino of `T`. -/
def IsTiling (n : ℕ) (T : Finset (Finset (ℤ × ℤ))) : Prop :=
  ∀ p ∈ diamond n, (T.filter (fun d => p ∈ d)).card = 1

instance (n : ℕ) (T : Finset (Finset (ℤ × ℤ))) : Decidable (IsTiling n T) := by
  unfold IsTiling; infer_instance

/-- The domino tilings of the Aztec diamond of order `n`: sets of its dominoes that tile it. -/
def tilings (n : ℕ) : Finset (Finset (Finset (ℤ × ℤ))) :=
  (dominoes n).powerset.filter (IsTiling n)

/-- **Aztec diamond theorem.** For every order `n` (including `0`), the Aztec diamond of order `n`
has exactly `2 ^ (n (n + 1) / 2)` domino tilings. -/
def Statement : Prop :=
  ∀ n : ℕ, (tilings n).card = 2 ^ (n * (n + 1) / 2)

/-! ## Sanity section -/

/-- The bounding box in `diamond` loses no square: membership is exactly the source inequality. -/
theorem mem_diamond (n : ℕ) (p : ℤ × ℤ) : p ∈ diamond n ↔ InDiamond n p := by
  simp only [diamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  unfold InDiamond at h
  have h1 := abs_nonneg (2 * p.2 + 1)
  have h2 := abs_nonneg (2 * p.1 + 1)
  have a1 := le_abs_self (2 * p.1 + 1)
  have a2 := neg_abs_le (2 * p.1 + 1)
  have b1 := le_abs_self (2 * p.2 + 1)
  have b2 := neg_abs_le (2 * p.2 + 1)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- Region sizes: order 0 is empty, order 1 has 4 squares, order 2 has 12, order 3 has 24
(the issue's notes: 4 and 12). -/
example : (diamond 0).card = 0 := by decide
example : (diamond 1).card = 4 := by decide
example : (diamond 2).card = 12 := by decide
example : (diamond 3).card = 24 := by decide

/-- For n = 1 the centre (½, ½) is in (½ + ½ = 1 ≤ 1), the centre (3/2, ½) is out (2 > 1). -/
example : InDiamond 1 (0, 0) ∧ InDiamond 1 (-1, -1) ∧ ¬ InDiamond 1 (1, 0) := by decide

/-- Adjacency is edge-sharing: (0,0)–(1,0) and (0,0)–(0,1) yes; diagonal (0,0)–(1,1) and (0,0)
itself no. -/
example : Adjacent (0, 0) (1, 0) ∧ Adjacent (0, 0) (0, 1) ∧ ¬ Adjacent (0, 0) (1, 1) ∧
    ¬ Adjacent (0, 0) (0, 0) := by decide

/-- The order-1 diamond (a 2×2 block) has 4 dominoes. -/
example : (dominoes 1).card = 4 := by decide

/-- The hypotheses can all hold at once: two horizontal dominoes tile the order-1 diamond. -/
example : ({{(-1, 0), (0, 0)}, {(-1, -1), (0, -1)}} : Finset (Finset (ℤ × ℤ))) ∈ tilings 1 := by
  decide

/-- A non-example: one domino alone leaves two squares uncovered. -/
example : ({{(-1, 0), (0, 0)}} : Finset (Finset (ℤ × ℤ))) ∉ tilings 1 := by decide

/-- A non-example: overlapping dominoes cover (0,0) twice. -/
example : ¬ IsTiling 1 {{(-1, 0), (0, 0)}, {(0, -1), (0, 0)}, {(-1, -1), (-1, 0)}} := by decide

/-- Concrete cases of the count: n = 0 gives 1 = 2⁰ and n = 1 gives 2 = 2¹ (the 2×2 block has
the all-horizontal and the all-vertical tiling). -/
example : (tilings 0).card = 2 ^ (0 * (0 + 1) / 2) := by decide
example : (tilings 1).card = 2 ^ (1 * (1 + 1) / 2) := by decide

-- n = 2: the order-2 diamond has 16 dominoes, and exactly 8 = 2³ of the 2¹⁶ sets of them are
-- tilings (kernel check, about 80 s).
set_option maxRecDepth 100000 in
example : (dominoes 2).card = 16 := by decide +kernel
set_option maxRecDepth 100000 in
example : (tilings 2).card = 2 ^ (2 * (2 + 1) / 2) := by decide +kernel

end TuriMath.AztecDiamond.B
