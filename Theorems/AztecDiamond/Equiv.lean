import Theorems.AztecDiamond.A
import Theorems.AztecDiamond.B

/-!
# Aztec diamond: A ↔ B (Euler)

We build a bijection between A's tilings (sets of `Sym2` dominoes) and B's tilings (finsets of
two-element finsets). A domino `s(p, q)` is sent to `{p, q}`; a B-tiling `T` goes back to the
set of dominoes whose image lies in `T`. Every step uses the hypotheses of both sides
(region membership, edge sharing, covering exactly once).
-/

namespace TuriMath.AztecDiamond.Equiv

open TuriMath.AztecDiamond

/-- Domino `s(p, q)` ↦ the finset `{p, q}`. -/
def phi : Sym2 (ℤ × ℤ) → Finset (ℤ × ℤ) :=
  Sym2.lift ⟨fun p q => ({p, q} : Finset (ℤ × ℤ)), fun p q => Finset.pair_comm p q⟩

@[simp] lemma phi_mk (p q : ℤ × ℤ) : phi s(p, q) = {p, q} := rfl

lemma phi_injective : Function.Injective phi := by
  intro x y h
  induction x using Sym2.ind with | _ p q =>
  induction y using Sym2.ind with | _ p' q' =>
  simp only [phi_mk] at h
  have h1 : p ∈ ({p', q'} : Finset (ℤ × ℤ)) := h ▸ (by simp)
  have h2 : q ∈ ({p', q'} : Finset (ℤ × ℤ)) := h ▸ (by simp)
  have h3 : p' ∈ ({p, q} : Finset (ℤ × ℤ)) := h ▸ (by simp)
  have h4 : q' ∈ ({p, q} : Finset (ℤ × ℤ)) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
  rw [Sym2.eq_iff]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> subst_vars <;> simp_all

lemma mem_phi (p : ℤ × ℤ) (d : Sym2 (ℤ × ℤ)) : p ∈ phi d ↔ p ∈ d := by
  induction d using Sym2.ind with | _ a b => simp [Sym2.mem_iff]

lemma mem_region_iff_diamond (n : ℕ) (p : ℤ × ℤ) : p ∈ A.region n ↔ p ∈ B.diamond n := by
  rw [A.mem_region_iff, B.mem_diamond]; rfl

lemma isDomino_iff (n : ℕ) (d : Sym2 (ℤ × ℤ)) : A.IsDomino n d ↔ phi d ∈ B.dominoes n := by
  constructor
  · rintro ⟨p, q, rfl, hp, hq, he⟩
    simp only [B.dominoes, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(p, q), ⟨⟨(mem_region_iff_diamond n p).1 hp, (mem_region_iff_diamond n q).1 hq⟩, he⟩, rfl⟩
  · intro h
    simp only [B.dominoes, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, he⟩, hpq⟩ := h
    have : d = s(p, q) := phi_injective (by simpa using hpq.symm)
    exact ⟨p, q, this, (mem_region_iff_diamond n p).2 hp, (mem_region_iff_diamond n q).2 hq, he⟩

lemma exists_of_mem_dominoes {n : ℕ} {t : Finset (ℤ × ℤ)} (h : t ∈ B.dominoes n) :
    ∃ d, A.IsDomino n d ∧ phi d = t := by
  simp only [B.dominoes, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, he⟩, rfl⟩ := h
  exact ⟨s(p, q), ⟨p, q, rfl, (mem_region_iff_diamond n p).2 hp, (mem_region_iff_diamond n q).2 hq,
    he⟩, rfl⟩

/-- B-tiling ↦ A-tiling. -/
lemma isTiling_preimage (n : ℕ) (T : Finset (Finset (ℤ × ℤ))) (hT : T ∈ B.tilings n) :
    A.IsTiling n {d | phi d ∈ T} := by
  simp only [B.tilings, Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hsub, hT⟩ := hT
  refine ⟨fun d hd => (isDomino_iff n d).2 (hsub hd), fun p hp => ?_⟩
  have := hT p ((mem_region_iff_diamond n p).1 hp)
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 this
  have htm : t ∈ T.filter (fun d => p ∈ d) := by rw [ht]; simp
  rw [Finset.mem_filter] at htm
  obtain ⟨d, -, rfl⟩ := exists_of_mem_dominoes (hsub htm.1)
  refine ⟨d, ⟨htm.1, (mem_phi p d).1 htm.2⟩, ?_⟩
  rintro d' ⟨hd', hpd'⟩
  have : phi d' ∈ T.filter (fun d => p ∈ d) := Finset.mem_filter.2 ⟨hd', (mem_phi p d').2 hpd'⟩
  rw [ht, Finset.mem_singleton] at this
  exact phi_injective this

open Classical in
/-- A-tiling ↦ B-tiling. -/
noncomputable def toB (n : ℕ) (D : Set (Sym2 (ℤ × ℤ))) : Finset (Finset (ℤ × ℤ)) :=
  (B.dominoes n).filter (fun t => ∃ d ∈ D, phi d = t)

lemma toB_mem (n : ℕ) (D : Set (Sym2 (ℤ × ℤ))) (hD : A.IsTiling n D) : toB n D ∈ B.tilings n := by
  classical
  simp only [B.tilings, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.filter_subset _ _, fun p hp => ?_⟩
  obtain ⟨d0, ⟨hd0, hpd0⟩, huniq⟩ := hD.2 p ((mem_region_iff_diamond n p).2 hp)
  rw [Finset.card_eq_one]
  refine ⟨phi d0, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton, toB]
  constructor
  · rintro ⟨⟨-, d, hd, rfl⟩, hpt⟩
    exact congrArg phi (huniq d ⟨hd, (mem_phi p d).1 hpt⟩)
  · rintro rfl
    exact ⟨⟨(isDomino_iff n d0).1 (hD.1 d0 hd0), d0, hd0, rfl⟩, (mem_phi p d0).2 hpd0⟩

lemma preimage_toB (n : ℕ) (D : Set (Sym2 (ℤ × ℤ))) (hD : A.IsTiling n D) :
    {d | phi d ∈ toB n D} = D := by
  ext d
  simp only [Set.mem_ofPred_eq, toB, Finset.mem_filter]
  constructor
  · rintro ⟨-, d', hd', h⟩
    exact phi_injective h ▸ hd'
  · intro hd
    exact ⟨(isDomino_iff n d).1 (hD.1 d hd), d, hd, rfl⟩

lemma toB_preimage (n : ℕ) (T : Finset (Finset (ℤ × ℤ))) (hT : T ∈ B.tilings n) :
    toB n {d | phi d ∈ T} = T := by
  simp only [B.tilings, Finset.mem_filter, Finset.mem_powerset] at hT
  ext t
  simp only [toB, Finset.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, d, hd, rfl⟩; exact hd
  · intro ht
    obtain ⟨d, -, rfl⟩ := exists_of_mem_dominoes (hT.1 ht)
    exact ⟨hT.1 ht, d, ht, rfl⟩

theorem card_eq (n : ℕ) :
    Nat.card {D : Set (Sym2 (ℤ × ℤ)) // A.IsTiling n D} = (B.tilings n).card := by
  have e : {D : Set (Sym2 (ℤ × ℤ)) // A.IsTiling n D} ≃ ↥(B.tilings n) :=
    { toFun := fun D => ⟨toB n D.1, toB_mem n D.1 D.2⟩
      invFun := fun T => ⟨{d | phi d ∈ T.1}, isTiling_preimage n T.1 T.2⟩
      left_inv := fun D => Subtype.ext (preimage_toB n D.1 D.2)
      right_inv := fun T => Subtype.ext (toB_preimage n T.1 T.2) }
  rw [Nat.card_congr e]
  simp

end TuriMath.AztecDiamond.Equiv

namespace TuriMath.AztecDiamond

theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  exact forall_congr' fun n => by rw [Equiv.card_eq n]

end TuriMath.AztecDiamond
