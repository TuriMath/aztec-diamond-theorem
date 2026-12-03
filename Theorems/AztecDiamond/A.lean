import Mathlib

/-!
# Aztec diamond theorem — statement A (Noether)

Source (issue TuriMath/aztec-diamond-theorem#1, quoting Wikipedia "Aztec diamond"; Elkies–Kuperberg–Larsen–Propp 1992):

> An Aztec diamond of order *n* consists of all squares of a square lattice whose centers (*x*,*y*)
> satisfy |*x*| + |*y*| ≤ *n*. [...] the square lattice consists of unit squares with the origin as a
> vertex of 4 of them, so that both *x* and *y* are half-integers.
>
> The Aztec diamond theorem states that the number of domino tilings of the Aztec diamond of order *n*
> is 2^(n(n+1)/2).

Choices:
* A unit lattice square is named by its lower-left corner `(a, b) : ℤ × ℤ`; it is the square
  `[a, a+1] × [b, b+1]`, with centre `(a + 1/2, b + 1/2)`. This is a bijection between the lattice
  squares of the source (origin a vertex, centres half-integers) and `ℤ × ℤ`.
* The centre condition is stated literally over `ℚ`: `|a + 1/2| + |b + 1/2| ≤ n`.
* Two squares share an edge iff their corners differ by one unit step: `|a - a'| + |b - b'| = 1`.
* A domino is an unordered pair `s(p, q) : Sym2 (ℤ × ℤ)` of edge-sharing squares of the region.
  A tiling is a *set* of dominoes (no order, no labels) covering each square of the region exactly once.
* The count is `Nat.card` of the subtype of tilings. `Nat.card` of an infinite type is `0`, and
  `2 ^ _ ≠ 0`, so the equation also asserts that there are finitely many tilings.
* `n : ℕ`, all orders including `n = 0` (empty region, one empty tiling, `2 ^ 0 = 1`). The source's
  "fixed integer" orders are the nonnegative ones; for negative `n` the region is empty.
* `n * (n + 1) / 2` is `ℕ` division; `n * (n + 1)` is even, so it is exact.
-/

namespace TuriMath.AztecDiamond.A

/-- The lattice square with lower-left corner `p` has centre `(p.1 + 1/2, p.2 + 1/2)`. -/
def center (p : ℤ × ℤ) : ℚ × ℚ := ((p.1 : ℚ) + 1 / 2, (p.2 : ℚ) + 1 / 2)

/-- The Aztec diamond of order `n`: the squares whose centre `(x, y)` satisfies `|x| + |y| ≤ n`. -/
def region (n : ℕ) : Set (ℤ × ℤ) :=
  {p | |(center p).1| + |(center p).2| ≤ (n : ℚ)}

/-- Two unit lattice squares share an edge. -/
def SharesEdge (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

/-- `d` is a domino of the region: two squares of the region that share an edge. -/
def IsDomino (n : ℕ) (d : Sym2 (ℤ × ℤ)) : Prop :=
  ∃ p q, d = s(p, q) ∧ p ∈ region n ∧ q ∈ region n ∧ SharesEdge p q

/-- `D` is a domino tiling of the region: a set of dominoes of the region in which every square of
the region lies in exactly one domino. -/
def IsTiling (n : ℕ) (D : Set (Sym2 (ℤ × ℤ))) : Prop :=
  (∀ d ∈ D, IsDomino n d) ∧ ∀ p ∈ region n, ∃! d, d ∈ D ∧ p ∈ d

/-- **Aztec diamond theorem.**
* "Aztec diamond of order n"                        ↦ `region n`
* "all squares … whose centers (x,y) satisfy |x|+|y| ≤ n" ↦ `|(center p).1| + |(center p).2| ≤ n`
* "unit squares with the origin as a vertex …, x and y half-integers" ↦ squares named by corner `p : ℤ × ℤ`, `center p = p + (1/2, 1/2)`
* "domino" ↦ `IsDomino n d`: `d = s(p, q)`, both in the region, `SharesEdge p q`
* "domino tilings of the Aztec diamond"             ↦ `{D // IsTiling n D}` (sets of dominoes, each square covered exactly once)
* "the number of …"                                 ↦ `Nat.card`
* "is 2^(n(n+1)/2)"                                 ↦ `= 2 ^ (n * (n + 1) / 2)`
* "n is a fixed integer"                            ↦ `∀ n : ℕ` -/
def Statement : Prop :=
  ∀ n : ℕ, Nat.card {D : Set (Sym2 (ℤ × ℤ)) // IsTiling n D} = 2 ^ (n * (n + 1) / 2)

/-! ## Sanity section

`Statement` has no hypotheses. The checks below show the definitions mean what they should:
the region membership test in integer form, the order-1 and order-2 regions have 4 and 12 squares,
and the order-1 diamond has an actual tiling (so `IsTiling` is satisfiable). -/

/-- Integer form of the centre condition: `|a + 1/2| + |b + 1/2| ≤ n ↔ |2a+1| + |2b+1| ≤ 2n`. -/
theorem mem_region_iff (n : ℕ) (p : ℤ × ℤ) :
    p ∈ region n ↔ |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * (n : ℤ) := by
  simp only [region, center, Set.mem_ofPred_eq]
  have key : (((|2 * p.1 + 1| + |2 * p.2 + 1| : ℤ)) : ℚ)
      = 2 * (|(p.1 : ℚ) + 1 / 2| + |(p.2 : ℚ) + 1 / 2|) := by
    push_cast
    rw [show (2 * (p.1 : ℚ) + 1) = 2 * ((p.1 : ℚ) + 1 / 2) by ring,
      show (2 * (p.2 : ℚ) + 1) = 2 * ((p.2 : ℚ) + 1 / 2) by ring, abs_mul, abs_mul]
    norm_num
    ring
  rw [← @Int.cast_le ℚ, key]
  push_cast
  constructor <;> intro h <;> linarith

/-- The order-1 diamond is the four squares around the origin. -/
theorem region_one : region 1 = {(-1, -1), (-1, 0), (0, -1), (0, 0)} := by
  ext ⟨a, b⟩
  rw [mem_region_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    rcases abs_cases (2 * a + 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases (2 * b + 1) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- The order-0 diamond is empty. -/
example : region 0 = ∅ := by
  ext ⟨a, b⟩
  rw [mem_region_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_le]
  rcases abs_cases (2 * a + 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases (2 * b + 1) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega

/-- The order-1 diamond has 4 squares and the order-2 diamond has 12 (as in the issue notes). -/
example : ((Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).filter
    (fun p => |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * 1)).card = 4 := by decide

example : ((Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).filter
    (fun p => |2 * p.1 + 1| + |2 * p.2 + 1| ≤ 2 * 2)).card = 12 := by decide

/-- The region of order 2 lies in the box used above. -/
example (p : ℤ × ℤ) (h : p ∈ region 2) : p.1 ∈ Finset.Icc (-3 : ℤ) 3 ∧ p.2 ∈ Finset.Icc (-3 : ℤ) 3 := by
  rw [mem_region_iff] at h
  simp only [Finset.mem_Icc]
  rcases abs_cases (2 * p.1 + 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases (2 * p.2 + 1) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega

/-- The hypotheses of a tiling can all hold: two horizontal dominoes tile the order-1 diamond. -/
example : IsTiling 1 {s((-1, 0), (0, 0)), s((-1, -1), (0, -1))} := by
  constructor
  · rintro d (rfl | rfl)
    · exact ⟨(-1, 0), (0, 0), rfl, by rw [region_one]; simp, by rw [region_one]; simp,
        by simp [SharesEdge]⟩
    · exact ⟨(-1, -1), (0, -1), rfl, by rw [region_one]; simp, by rw [region_one]; simp,
        by simp [SharesEdge]⟩
  · intro p hp
    rw [region_one] at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨s((-1, -1), (0, -1)), ⟨by simp, by simp⟩, ?_⟩
      rintro d ⟨hd, hpd⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl
      · simp at hpd
      · rfl
    · refine ⟨s((-1, 0), (0, 0)), ⟨by simp, by simp⟩, ?_⟩
      rintro d ⟨hd, hpd⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl
      · rfl
      · simp at hpd
    · refine ⟨s((-1, -1), (0, -1)), ⟨by simp, by simp⟩, ?_⟩
      rintro d ⟨hd, hpd⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl
      · simp at hpd
      · rfl
    · refine ⟨s((-1, 0), (0, 0)), ⟨by simp, by simp⟩, ?_⟩
      rintro d ⟨hd, hpd⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl
      · rfl
      · simp at hpd

/-- Squares that only touch at a corner do not share an edge; a square does not share an edge with itself. -/
example : ¬ SharesEdge (0, 0) (1, 1) ∧ ¬ SharesEdge (0, 0) (0, 0) ∧ SharesEdge (0, 0) (0, 1) := by
  simp [SharesEdge]

end TuriMath.AztecDiamond.A
