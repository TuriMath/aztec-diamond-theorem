import Theorems.AztecDiamond.Equiv

/-!
# Aztec diamond theorem: proof (Euler)

We prove `B.Statement` and transfer it to `A.Statement` with the locked `equiv`.

**Idea (a complementation argument).** Fix `m ≥ 1` and let `V m` be the lattice points of
parity `m - 1` with `|x| + |y| ≤ m - 1` (there are `m²`). Each domino of `AD(m)` and each domino
of `AD(m - 1)` has a middle segment with exactly one endpoint in `V m`. So a tiling of either
diamond is a choice, at each `P ∈ V m`, of segments at `P` (`CValid`, `card_tilings`). Grouping
by which of the four squares around `P` get covered (`PatValid`), the count is
`∑_X ∏_P g (X P)` (`card_CValid`), where `g Y` counts the ways to pair up the quadrants `Y` (1, 1, 2
for no squares, two adjacent squares, all four squares).
Complementing every `X P` turns `AD(m - 1)` patterns into `AD(m)` patterns (`patValid_compl`),
and the local identity `g Yᶜ ^ 2 * 2 ^ |Y| = 4 * g Y ^ 2` (`g_compl`) together with
`|V m| = m²` and `|AD(k)| = 2k(k+1)` gives `T(m) = 2 ^ m * T(m - 1)` (`sum_compl`, `step`).

Mathlib used: only finset counting (`Finset.card_nbij'`, `Finset.card_bij`,
`Finset.card_eq_sum_card_fiberwise`, `Fintype.card_piFinset`, `Finset.sum_nbij'`,
`Finset.prod_pow_eq_pow_sum`, `Nat.pow_left_injective`) and `omega`/`decide`.
-/

namespace TuriMath.AztecDiamond.Proof
open Finset

/-- The four squares around the lattice point `P` (named by lower-left corner):
0 = NE, 1 = NW, 2 = SW, 3 = SE. -/
def quad (P : ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => P | 1 => (P.1 - 1, P.2) | 2 => (P.1 - 1, P.2 - 1) | 3 => (P.1, P.2 - 1)

/-- Quadrants covered by the unit segment from `P` in direction `d`. -/
def dq (d : Fin 4) : Finset (Fin 4) := {d, d + 1}

/-- The domino whose middle segment leaves `P` in direction `d`. -/
def seg (P : ℤ × ℤ) (d : Fin 4) : Finset (ℤ × ℤ) := {quad P d, quad P (d + 1)}

lemma quad_inj (P : ℤ × ℤ) : Function.Injective (quad P) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [quad, Prod.ext_iff] <;> omega

lemma seg_inj {P P' : ℤ × ℤ} {d d' : Fin 4} (hP : (P.1 + P.2) % 2 = (P'.1 + P'.2) % 2)
    (h : seg P d = seg P' d') : P = P' ∧ d = d' := by
  have h1 : quad P d ∈ seg P' d' := h ▸ (by simp [seg])
  have h2 : quad P (d + 1) ∈ seg P' d' := h ▸ (by simp [seg])
  have h3 : quad P' d' ∈ seg P d := h.symm ▸ (by simp [seg])
  have h4 : quad P' (d' + 1) ∈ seg P d := h.symm ▸ (by simp [seg])
  obtain ⟨a, b⟩ := P
  obtain ⟨a', b'⟩ := P'
  simp only [seg, mem_insert, mem_singleton] at h1 h2 h3 h4
  fin_cases d <;> fin_cases d' <;> simp [quad, Prod.ext_iff] at h1 h2 h3 h4 hP ⊢ <;> omega

lemma seg_adj (P : ℤ × ℤ) (d : Fin 4) : B.Adjacent (quad P d) (quad P (d + 1)) := by
  fin_cases d <;> simp [B.Adjacent, quad]

/-- Lattice points of parity `m - 1` with `|x| + |y| ≤ m - 1`. -/
def V (m : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter
    (fun P => (P.1 + P.2 + m + 1) % 2 = 0 ∧ |P.1| + |P.2| + 1 ≤ m)

lemma mem_V {m : ℕ} {P : ℤ × ℤ} :
    P ∈ V m ↔ (P.1 + P.2 + m + 1) % 2 = 0 ∧ |P.1| + |P.2| + 1 ≤ m := by
  simp only [V, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro h; simp only [Int.abs_eq_natAbs] at h; omega

lemma V_par {m : ℕ} {P P' : ℤ × ℤ} (h : P ∈ V m) (h' : P' ∈ V m) :
    (P.1 + P.2) % 2 = (P'.1 + P'.2) % 2 := by
  rw [mem_V] at h h'; omega

lemma cover_right (k m : ℕ) (hm : m = k ∨ m = k + 1) (p : ℤ × ℤ) (hp : B.InDiamond k p)
    (hp' : B.InDiamond k (p.1 + 1, p.2)) : ∃ P ∈ V m, ∃ d, seg P d = {p, (p.1 + 1, p.2)} := by
  unfold B.InDiamond at hp hp'
  simp only [Int.abs_eq_natAbs] at hp hp'
  by_cases hpar : (p.1 + 1 + p.2 + m + 1) % 2 = 0
  · refine ⟨(p.1 + 1, p.2), ?_, 0, ?_⟩
    · rw [mem_V]; simp only [Int.abs_eq_natAbs]; omega
    · simp [seg, quad, Finset.pair_comm]
  · refine ⟨(p.1 + 1, p.2 + 1), ?_, 2, ?_⟩
    · rw [mem_V]; simp only [Int.abs_eq_natAbs]; omega
    · simp [seg, quad]

lemma cover_up (k m : ℕ) (hm : m = k ∨ m = k + 1) (p : ℤ × ℤ) (hp : B.InDiamond k p)
    (hp' : B.InDiamond k (p.1, p.2 + 1)) : ∃ P ∈ V m, ∃ d, seg P d = {p, (p.1, p.2 + 1)} := by
  unfold B.InDiamond at hp hp'
  simp only [Int.abs_eq_natAbs] at hp hp'
  by_cases hpar : (p.1 + p.2 + 1 + m + 1) % 2 = 0
  · refine ⟨(p.1, p.2 + 1), ?_, 3, ?_⟩
    · rw [mem_V]; simp only [Int.abs_eq_natAbs]; omega
    · simp [seg, quad]
  · refine ⟨(p.1 + 1, p.2 + 1), ?_, 1, ?_⟩
    · rw [mem_V]; simp only [Int.abs_eq_natAbs]; omega
    · simp [seg, quad, Finset.pair_comm]

lemma cover (k m : ℕ) (hm : m = k ∨ m = k + 1) (p p' : ℤ × ℤ) (hp : p ∈ B.diamond k)
    (hp' : p' ∈ B.diamond k) (hadj : B.Adjacent p p') : ∃ P ∈ V m, ∃ d, seg P d = {p, p'} := by
  rw [B.mem_diamond] at hp hp'
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  unfold B.Adjacent at hadj
  simp only [Int.abs_eq_natAbs] at hadj
  have : (a' = a + 1 ∧ b' = b) ∨ (a = a' + 1 ∧ b = b') ∨ (a' = a ∧ b' = b + 1) ∨
      (a = a' ∧ b = b' + 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cover_right k m hm _ hp hp'
  · obtain ⟨P, hP, d, h⟩ := cover_right k m hm _ hp' hp
    exact ⟨P, hP, d, h.trans (Finset.pair_comm _ _)⟩
  · exact cover_up k m hm _ hp hp'
  · obtain ⟨P, hP, d, h⟩ := cover_up k m hm _ hp' hp
    exact ⟨P, hP, d, h.trans (Finset.pair_comm _ _)⟩

/-! ## Local configurations at a lattice point -/

/-- Quadrants covered by a set of directions. -/
def cov (D : Finset (Fin 4)) : Finset (Fin 4) := D.biUnion dq

/-- The segments in `D` cover disjoint pairs of quadrants. -/
def Good (D : Finset (Fin 4)) : Prop := ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → Disjoint (dq d) (dq d')

instance : DecidablePred Good := fun D => by unfold Good; infer_instance

/-- Number of ways to pair up the quadrants `Y` by segments at one point. -/
def g (Y : Finset (Fin 4)) : ℕ := (univ.filter (fun D => Good D ∧ cov D = Y)).card

lemma count_local : ∀ D : Finset (Fin 4), Good D → ∀ q : Fin 4,
    (D.filter (fun d => q ∈ dq d)).card = if q ∈ cov D then 1 else 0 := by decide

lemma g_compl : ∀ Y : Finset (Fin 4), g Yᶜ ^ 2 * 2 ^ Y.card = 4 * g Y ^ 2 := by decide

lemma seg_eq_image (P : ℤ × ℤ) (d : Fin 4) : seg P d = (dq d).image (quad P) := by
  simp [seg, dq, image_insert]

/-! ## Patterns and configurations over a point set `V` -/

section Generic
variable (V : Finset (ℤ × ℤ))

/-- Number of times the square `s` is covered by the quadrant pattern `X`. -/
def inc (X : V → Finset (Fin 4)) (s : ℤ × ℤ) : ℕ :=
  (univ.filter (fun x : V × Fin 4 => x.2 ∈ X x.1 ∧ quad x.1 x.2 = s)).card

/-- `X` covers every square of `R` exactly once and nothing outside `R`. -/
def PatValid (R : Finset (ℤ × ℤ)) (X : V → Finset (Fin 4)) : Prop :=
  (∀ P q, q ∈ X P → quad P q ∈ R) ∧ ∀ s ∈ R, inc V X s = 1

instance (R : Finset (ℤ × ℤ)) : DecidablePred (PatValid V R) := fun X => by
  unfold PatValid; infer_instance

/-- Configurations: a good set of segments at each point, covering `R` exactly once. -/
def CValid (R : Finset (ℤ × ℤ)) (c : V → Finset (Fin 4)) : Prop :=
  (∀ P, Good (c P)) ∧ PatValid V R (fun P => cov (c P))

instance (R : Finset (ℤ × ℤ)) : DecidablePred (CValid V R) := fun c => by
  unfold CValid; infer_instance

/-- The tiling given by a configuration. -/
def toT (c : V → Finset (Fin 4)) : Finset (Finset (ℤ × ℤ)) :=
  ((univ : Finset (V × Fin 4)).filter (fun x => x.2 ∈ c x.1)).image (fun x => seg x.1 x.2)

/-- The configuration given by a tiling. -/
def toC (T : Finset (Finset (ℤ × ℤ))) : V → Finset (Fin 4) :=
  fun P => univ.filter (fun d => seg P d ∈ T)

variable {V}

lemma inc_eq_sum (X : V → Finset (Fin 4)) (s : ℤ × ℤ) :
    inc V X s = ∑ P : V, ((X P).filter (fun q => quad P q = s)).card := by
  unfold inc
  rw [card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← card_filter]; congr 1; ext q; simp

lemma local_count (D : Finset (Fin 4)) (hD : Good D) (P s : ℤ × ℤ) :
    ((cov D).filter (fun q => quad P q = s)).card = (D.filter (fun d => s ∈ seg P d)).card := by
  by_cases h : ∃ q0, quad P q0 = s
  · obtain ⟨q0, rfl⟩ := h
    have e1 : (cov D).filter (fun q => quad P q = quad P q0) = (cov D).filter (fun q => q = q0) := by
      ext q; simp [(quad_inj P).eq_iff]
    have e2 : D.filter (fun d => quad P q0 ∈ seg P d) = D.filter (fun d => q0 ∈ dq d) := by
      ext d; simp [seg_eq_image, (quad_inj P).eq_iff]
    rw [e1, e2, count_local D hD q0, Finset.filter_eq']
    split_ifs <;> simp
  · push Not at h
    have e1 : (cov D).filter (fun q => quad P q = s) = ∅ := by
      ext q; simp [h q]
    have e2 : D.filter (fun d => s ∈ seg P d) = ∅ := by
      ext d; simp [seg_eq_image, h]
    rw [e1, e2]

lemma mem_toT {c : V → Finset (Fin 4)} {δ : Finset (ℤ × ℤ)} :
    δ ∈ toT V c ↔ ∃ P : V, ∃ d, d ∈ c P ∧ seg P d = δ := by
  simp [toT]

lemma mem_toC {T : Finset (Finset (ℤ × ℤ))} {P : V} {d : Fin 4} :
    d ∈ toC V T P ↔ seg P d ∈ T := by
  simp [toC]

lemma mem_dominoes {k : ℕ} {δ : Finset (ℤ × ℤ)} :
    δ ∈ B.dominoes k ↔ ∃ p p', p ∈ B.diamond k ∧ p' ∈ B.diamond k ∧ B.Adjacent p p' ∧
      ({p, p'} : Finset (ℤ × ℤ)) = δ := by
  simp [B.dominoes, and_assoc]

lemma sub_diamond_of_mem_dominoes {k : ℕ} {δ : Finset (ℤ × ℤ)} (h : δ ∈ B.dominoes k) :
    ∀ x ∈ δ, x ∈ B.diamond k := by
  obtain ⟨p, p', hp, hp', -, rfl⟩ := mem_dominoes.1 h
  intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption

variable (hpar : ∀ P ∈ V, ∀ P' ∈ V, (P.1 + P.2) % 2 = (P'.1 + P'.2) % 2)
include hpar

lemma seg_injV : Function.Injective (fun x : V × Fin 4 => seg x.1 x.2) := by
  rintro ⟨⟨P, hP⟩, d⟩ ⟨⟨P', hP'⟩, d'⟩ h
  obtain ⟨h1, h2⟩ := seg_inj (hpar P hP P' hP') h
  subst h1; subst h2; rfl

lemma inc_cov (c : V → Finset (Fin 4)) (hg : ∀ P, Good (c P)) (s : ℤ × ℤ) :
    inc V (fun P => cov (c P)) s = ((toT V c).filter (fun δ => s ∈ δ)).card := by
  rw [toT, filter_image, card_image_of_injective _ (seg_injV hpar), filter_filter, inc_eq_sum,
    card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [local_count _ (hg P), ← card_filter]; congr 1; ext q; simp

lemma toC_toT (c : V → Finset (Fin 4)) : toC V (toT V c) = c := by
  funext P; ext d
  rw [mem_toC, mem_toT]
  constructor
  · rintro ⟨P', d', hd', h⟩
    have := seg_injV hpar (a₁ := (P', d')) (a₂ := (P, d)) h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact hd'
  · intro hd; exact ⟨P, d, hd, rfl⟩

variable {k : ℕ}
  (hcov : ∀ p ∈ B.diamond k, ∀ p' ∈ B.diamond k, B.Adjacent p p' → ∃ P ∈ V, ∃ d, seg P d = {p, p'})
include hcov

omit hpar in
lemma toT_toC (T : Finset (Finset (ℤ × ℤ))) (hT : T ⊆ B.dominoes k) : toT V (toC V T) = T := by
  ext δ
  rw [mem_toT]
  constructor
  · rintro ⟨P, d, hd, rfl⟩; exact mem_toC.1 hd
  · intro hδ
    obtain ⟨p, p', hp, hp', hadj, rfl⟩ := mem_dominoes.1 (hT hδ)
    obtain ⟨P, hP, d, h⟩ := hcov p hp p' hp' hadj
    exact ⟨⟨P, hP⟩, d, mem_toC.2 (by simpa [h] using hδ), h⟩

theorem card_tilings : (B.tilings k).card = (univ.filter (CValid V (B.diamond k))).card := by
  refine Finset.card_nbij' (toC V) (toT V) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [B.tilings, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    obtain ⟨hsub, htil⟩ := hT
    have hgood : ∀ P, Good (toC V T P) := by
      intro P d hd d' hd' hne
      rw [Finset.disjoint_left]
      intro q hq hq'
      have h1 : quad P q ∈ seg P d := by rw [seg_eq_image]; exact mem_image_of_mem _ hq
      have h2 : quad P q ∈ seg P d' := by rw [seg_eq_image]; exact mem_image_of_mem _ hq'
      have hs := sub_diamond_of_mem_dominoes (hsub (mem_toC.1 hd)) _ h1
      have := Finset.card_le_one.1 (htil _ hs).le (seg P d) (by simp [mem_toC.1 hd, h1])
        (seg P d') (by simp [mem_toC.1 hd', h2])
      exact hne (seg_inj rfl this).2
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    refine ⟨hgood, fun P q hq => ?_, fun s hs => ?_⟩
    · obtain ⟨d, hd, hqd⟩ := mem_biUnion.1 hq
      exact sub_diamond_of_mem_dominoes (hsub (mem_toC.1 hd)) _
        (by rw [seg_eq_image]; exact mem_image_of_mem _ hqd)
    · rw [inc_cov hpar _ hgood, toT_toC hcov T hsub]; exact htil s hs
  · intro c hc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc
    obtain ⟨hgood, hR, hinc⟩ := hc
    simp only [B.tilings, coe_filter, mem_powerset, Set.mem_ofPred_eq]
    refine ⟨fun δ hδ => ?_, fun s hs => ?_⟩
    · obtain ⟨P, d, hd, rfl⟩ := mem_toT.1 hδ
      refine mem_dominoes.2 ⟨quad P d, quad P (d + 1), hR P d ?_, hR P (d + 1) ?_, seg_adj _ _, rfl⟩
      · exact mem_biUnion.2 ⟨d, hd, by simp [dq]⟩
      · exact mem_biUnion.2 ⟨d, hd, by simp [dq]⟩
    · rw [← inc_cov hpar _ hgood]; exact hinc s hs
  · intro T hT
    simp only [B.tilings, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT
    exact toT_toC hcov T hT.1
  · intro c _
    exact toC_toT hpar c

omit hpar hcov in
theorem card_CValid (R : Finset (ℤ × ℤ)) : (univ.filter (CValid V R)).card =
    ∑ X ∈ univ.filter (PatValid V R), ∏ P, g (X P) := by
  rw [card_eq_sum_card_fiberwise (f := fun c P => cov (c P)) (t := univ.filter (PatValid V R))]
  · refine sum_congr rfl fun X hX => ?_
    rw [mem_filter] at hX
    have : (univ.filter (CValid V R)).filter (fun c => (fun P => cov (c P)) = X) =
        Fintype.piFinset (fun P => univ.filter (fun D => Good D ∧ cov D = X P)) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, CValid]
      constructor
      · rintro ⟨⟨hg, -⟩, rfl⟩ P; exact ⟨hg P, rfl⟩
      · intro h
        have hX' : (fun P => cov (c P)) = X := funext fun P => (h P).2
        exact ⟨⟨fun P => (h P).1, hX' ▸ hX.2⟩, hX'⟩
    rw [this, Fintype.card_piFinset]; rfl
  · intro c hc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc ⊢
    exact hc.2

end Generic

section Compl
variable {V : Finset (ℤ × ℤ)}

lemma inc_compl (X : V → Finset (Fin 4)) (s : ℤ × ℤ) :
    inc V (fun P => (X P)ᶜ) s + inc V X s = inc V (fun _ => univ) s := by
  simp only [inc, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : x.2 ∈ X x.1 <;> by_cases h2 : quad x.1 x.2 = s <;> simp [h1, h2]

lemma inc_eq_zero {R : Finset (ℤ × ℤ)} {X : V → Finset (Fin 4)} (hX : ∀ P q, q ∈ X P → quad P q ∈ R)
    {s : ℤ × ℤ} (hs : s ∉ R) : inc V X s = 0 := by
  rw [inc, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨P, q⟩ - ⟨hq, rfl⟩
  exact hs (hX P q hq)

lemma inc_pos {X : V → Finset (Fin 4)} {P : V} {q : Fin 4} (hq : q ∈ X P) :
    0 < inc V X (quad P q) := by
  rw [inc, card_pos]; exact ⟨(P, q), by simp [hq]⟩

lemma sum_card_eq {R : Finset (ℤ × ℤ)} {X : V → Finset (Fin 4)} (hX : PatValid V R X) :
    ∑ P, (X P).card = R.card := by
  have h1 : ∑ P, (X P).card = (univ.filter (fun x : V × Fin 4 => x.2 ∈ X x.1)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun P _ => ?_
    rw [← card_filter]; congr 1; ext q; simp
  rw [h1, card_eq_sum_card_fiberwise (f := fun x : V × Fin 4 => quad x.1 x.2) (t := R)]
  · rw [card_eq_sum_ones R]
    refine sum_congr rfl fun s hs => ?_
    rw [← hX.2 s hs, inc, filter_filter]
  · rintro ⟨P, q⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    exact hX.1 P q h

variable {R R' : Finset (ℤ × ℤ)} (hR : ∀ (P : V) q, quad P q ∈ R)
  (h2 : ∀ s ∈ R', inc V (fun _ => univ) s = 2)
  (h1 : ∀ s ∈ R, s ∉ R' → inc V (fun _ => univ) s = 1)
include hR h2 h1

lemma patValid_compl (X : V → Finset (Fin 4)) :
    PatValid V R' X ↔ PatValid V R (fun P => (X P)ᶜ) := by
  constructor
  · rintro ⟨hX, hinc⟩
    refine ⟨fun P q _ => hR P q, fun s hs => ?_⟩
    have := inc_compl X s
    by_cases hs' : s ∈ R'
    · rw [hinc s hs', h2 s hs'] at this; omega
    · rw [inc_eq_zero hX hs', h1 s hs hs'] at this; omega
  · rintro ⟨-, hinc⟩
    have hq : ∀ P q, q ∈ X P → quad P q ∈ R' := by
      intro P q hq
      by_contra hs'
      have := inc_compl X (quad P q)
      rw [hinc _ (hR P q), h1 _ (hR P q) hs'] at this
      have := inc_pos hq
      omega
    refine ⟨hq, fun s hs => ?_⟩
    have := inc_compl X s
    have hsR : s ∈ R := by
      by_contra hsR
      have := inc_eq_zero (X := fun _ => (univ : Finset (Fin 4))) (fun P q _ => hR P q) hsR
      rw [h2 s hs] at this; omega
    rw [hinc s hsR, h2 s hs] at this; omega

lemma four_card (hsub : R' ⊆ R) : 4 * Fintype.card V = 2 * R'.card + (R \ R').card := by
  have e1 : 4 * Fintype.card V = (univ : Finset (V × Fin 4)).card := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [e1, card_eq_sum_card_fiberwise (f := fun x : V × Fin 4 => quad x.1 x.2) (t := R)
    (fun x _ => hR x.1 x.2)]
  rw [← Finset.sum_sdiff hsub]
  have ea : ∑ s ∈ R', (univ.filter (fun x : V × Fin 4 => quad x.1 x.2 = s)).card = 2 * R'.card := by
    rw [card_eq_sum_ones R', mul_sum, mul_one]
    refine sum_congr rfl fun s hs => ?_
    rw [← h2 s hs, inc]; congr 1; ext x; simp
  have eb : ∑ s ∈ R \ R', (univ.filter (fun x : V × Fin 4 => quad x.1 x.2 = s)).card =
      (R \ R').card := by
    rw [card_eq_sum_ones (R \ R')]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_sdiff] at hs
    rw [← h1 s hs.1 hs.2, inc]; congr 1; ext x; simp
  rw [ea, eb]; ring

theorem sum_compl (m : ℕ) (hsub : R' ⊆ R) (hcard : R.card = R'.card + 4 * m) :
    ∑ X ∈ univ.filter (PatValid V R), ∏ P, g (X P) =
      2 ^ m * ∑ X ∈ univ.filter (PatValid V R'), ∏ P, g (X P) := by
  have hV : 2 * Fintype.card V = R'.card + 2 * m := by
    have := four_card hR h2 h1 hsub
    rw [card_sdiff_of_subset hsub, hcard] at this; omega
  rw [mul_sum]
  symm
  refine Finset.sum_nbij' (fun X P => (X P)ᶜ) (fun X P => (X P)ᶜ) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX ⊢
    exact (patValid_compl hR h2 h1 X).1 hX
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX ⊢
    rw [patValid_compl hR h2 h1]; simpa using hX
  · intro X _; simp
  · intro X _; simp
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have hsum := sum_card_eq hX
    have key : (∏ P, g (X P)ᶜ) ^ 2 * 2 ^ R'.card = 4 ^ Fintype.card V * (∏ P, g (X P)) ^ 2 := by
      rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_pow, ← prod_mul_distrib, ← prod_pow,
        ← card_univ, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun P _ => g_compl (X P)
    have h4 : (4 : ℕ) ^ Fintype.card V = 2 ^ R'.card * (2 ^ m) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [h4] at key
    have key2 : (∏ P, g (X P)ᶜ) ^ 2 = (2 ^ m * ∏ P, g (X P)) ^ 2 := by
      have hp : 0 < 2 ^ R'.card := by positivity
      rw [mul_pow]
      nlinarith [key]
    exact (Nat.pow_left_injective two_ne_zero key2).symm

end Compl
/-! ## The Aztec diamond instance -/

lemma card_V (m : ℕ) : (V m).card = m * m := by
  have : V m = (range m ×ˢ range m).image
      (fun uv : ℕ × ℕ => ((uv.1 : ℤ) + uv.2 - (m - 1), (uv.1 : ℤ) - uv.2)) := by
    ext ⟨x, y⟩
    simp only [mem_V, mem_image, mem_product, mem_range, Prod.mk.injEq, Prod.exists,
      Int.abs_eq_natAbs]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨((x + y + m - 1) / 2).toNat, ((x - y + m - 1) / 2).toNat, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩
      constructor <;> omega
  rw [this, card_image_of_injective, card_product, card_range]
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  omega

lemma diamond_mono {k : ℕ} : B.diamond k ⊆ B.diamond (k + 1) := by
  intro s hs
  rw [B.mem_diamond] at hs ⊢
  unfold B.InDiamond at hs ⊢
  push_cast; linarith

lemma quad_mem (m : ℕ) (P : ℤ × ℤ) (hP : P ∈ V m) (q : Fin 4) : quad P q ∈ B.diamond m := by
  rw [mem_V] at hP
  rw [B.mem_diamond]; unfold B.InDiamond
  obtain ⟨a, b⟩ := P
  fin_cases q <;> simp [quad] <;> simp only [Int.abs_eq_natAbs] at * <;> omega

/-- The corner `P` with `quad P q = s`. -/
def corner (s : ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => s | 1 => (s.1 + 1, s.2) | 2 => (s.1 + 1, s.2 + 1) | 3 => (s.1, s.2 + 1)

lemma quad_eq_iff (P s : ℤ × ℤ) (q : Fin 4) : quad P q = s ↔ P = corner s q := by
  obtain ⟨a, b⟩ := P
  obtain ⟨x, y⟩ := s
  fin_cases q <;> simp [quad, corner] <;> omega

lemma inc_univ (m : ℕ) (s : ℤ × ℤ) :
    inc (V m) (fun _ => univ) s = (univ.filter (fun q : Fin 4 => corner s q ∈ V m)).card := by
  unfold inc
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · rintro ⟨⟨P, hP⟩, q⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [quad_eq_iff] at h; rw [← h]; exact hP
  · rintro ⟨⟨P, hP⟩, q⟩ h ⟨⟨P', hP'⟩, q'⟩ h' (rfl : q = q')
    simp only [mem_filter, mem_univ, true_and, quad_eq_iff] at h h'
    subst h; subst h'; rfl
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    exact ⟨(⟨corner s q, hq⟩, q), by simp [quad_eq_iff], rfl⟩

lemma card_corners (m : ℕ) (s : ℤ × ℤ) :
    (univ.filter (fun q : Fin 4 => corner s q ∈ V m)).card =
      (if corner s 0 ∈ V m then 1 else 0) + (if corner s 1 ∈ V m then 1 else 0) +
      (if corner s 2 ∈ V m then 1 else 0) + (if corner s 3 ∈ V m then 1 else 0) := by
  rw [card_filter, Fin.sum_univ_four]

lemma inc_two (m : ℕ) (s : ℤ × ℤ) (hs : s ∈ B.diamond (m - 1)) (hm : 1 ≤ m) :
    inc (V m) (fun _ => univ) s = 2 := by
  rw [inc_univ, card_corners]
  rw [B.mem_diamond] at hs; unfold B.InDiamond at hs
  obtain ⟨x, y⟩ := s
  simp only [corner, mem_V] at hs ⊢
  split_ifs <;> simp only [Int.abs_eq_natAbs] at * <;> omega

lemma inc_one (m : ℕ) (s : ℤ × ℤ) (hs : s ∈ B.diamond m) (hs' : s ∉ B.diamond (m - 1))
    (hm : 1 ≤ m) : inc (V m) (fun _ => univ) s = 1 := by
  rw [inc_univ, card_corners]
  rw [B.mem_diamond] at hs hs'; unfold B.InDiamond at hs hs'
  obtain ⟨x, y⟩ := s
  simp only [corner, mem_V] at hs hs' ⊢
  split_ifs <;> simp only [Int.abs_eq_natAbs] at * <;> omega

lemma hR_inst (m : ℕ) : ∀ (P : V m) (q : Fin 4), quad P q ∈ B.diamond m :=
  fun P q => quad_mem m P P.2 q

lemma h2_inst (j : ℕ) : ∀ s ∈ B.diamond j, inc (V (j + 1)) (fun _ => univ) s = 2 :=
  fun s hs => inc_two (j + 1) s (by simpa using hs) (by omega)

lemma h1_inst (j : ℕ) :
    ∀ s ∈ B.diamond (j + 1), s ∉ B.diamond j → inc (V (j + 1)) (fun _ => univ) s = 1 :=
  fun s hs hs' => inc_one (j + 1) s hs (by simpa using hs') (by omega)

lemma card_diamond (k : ℕ) : (B.diamond k).card = 2 * k * (k + 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
    have := four_card (hR_inst (j + 1)) (h2_inst j) (h1_inst j) diamond_mono
    have hle := card_le_card (diamond_mono (k := j))
    rw [Fintype.card_coe, card_V, card_sdiff_of_subset diamond_mono, ih] at this
    rw [ih] at hle
    zify [hle] at this ⊢
    nlinarith

lemma step (j : ℕ) : (B.tilings (j + 1)).card = 2 ^ (j + 1) * (B.tilings j).card := by
  have hpar : ∀ P ∈ V (j + 1), ∀ P' ∈ V (j + 1), (P.1 + P.2) % 2 = (P'.1 + P'.2) % 2 :=
    fun P hP P' hP' => V_par hP hP'
  rw [card_tilings hpar (fun p hp p' hp' => cover (j + 1) (j + 1) (Or.inl rfl) p p' hp hp'), card_CValid,
    sum_compl (hR_inst (j + 1)) (h2_inst j) (h1_inst j) (j + 1) diamond_mono
      (by rw [card_diamond, card_diamond]; ring),
    ← card_CValid, ← card_tilings hpar (fun p hp p' hp' => cover j (j + 1) (Or.inr rfl) p p' hp hp')]

theorem B_statement : B.Statement := by
  intro n
  induction n with
  | zero => decide
  | succ j ih =>
    rw [step, ih, ← pow_add]
    congr 1
    have : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    omega

end TuriMath.AztecDiamond.Proof

namespace TuriMath.AztecDiamond

/-- **Aztec diamond theorem**: the Aztec diamond of order `n` has `2 ^ (n (n + 1) / 2)` domino
tilings. -/
theorem main : A.Statement := equiv.mpr Proof.B_statement

end TuriMath.AztecDiamond
