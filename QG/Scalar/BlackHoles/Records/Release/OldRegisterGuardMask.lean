import QG.ScalarModel.BlackHoles.LaunchPair
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureGapScale
import QG.Scalar.BlackHoles.Records.Release.OldRegisterSymmetry
import Mathlib.Tactic.DeriveFintype

/-! The old-register mask and the support arithmetic on ordered momentum slots. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Records.OldRegister.Guard

open ScalarModel ScalarModel.BH

/-- The finite centre labels, the distance outcome, and the residual outcome. -/
inductive Outcome (ι : Type*)
  | cube (label : ι)
  | star
  | residual
  deriving DecidableEq, Fintype

def mesh (R : ℝ) : ℝ := R ^ (-0.96 : ℝ)
def width (R : ℝ) : ℝ := R ^ (1.05 : ℝ)
def count (R ν : ℝ) : ℕ := ⌊R ^ (2 + ν)⌋₊
def starCap (R : ℝ) : ℕ := ⌊R ^ (1.03 : ℝ)⌋₊
def starRadius (R : ℝ) : ℝ := 2 * (growth R)^12

variable {ι : Type*} {n : ℕ}

def starCount (w : Fin n → Outcome ι) : ℕ :=
  ∑ j, if w j = .star then 1 else 0

def centre (centres : ι → Space3) : Outcome ι → Space3
  | .cube a => centres a
  | .star | .residual => 0

/-- The star contributes to its own count but contributes no cube centre. -/
def mask (centres : ι → Space3) (R t ν : ℝ) (n : ℕ) : Set (Fin n → Outcome ι) :=
  {w | n ≤ count R ν ∧ (∀ j, w j ≠ .residual) ∧ starCount w ≤ starCap R ∧
    |(∑ j, ‖centre centres (w j)‖) - R * (R - t)| ≤ width R ∧
    ‖∑ j, centre centres (w j)‖ ≤ width R}

/-- The outcome mask can be used directly with the symmetric product formula. -/
theorem mask_perm (centres : ι → Space3) (R t ν : ℝ) (n : ℕ)
    (w : Fin n → Outcome ι) (π : Equiv.Perm (Fin n)) :
    w ∘ π ∈ mask centres R t ν n ↔ w ∈ mask centres R t ν n := by
  have hn : (∀ j, (w ∘ π) j ≠ .residual) ↔ ∀ j, w j ≠ .residual :=
    (π.surjective.forall (p := fun j => w j ≠ .residual)).symm
  have hs : starCount (w ∘ π) = starCount w :=
    Equiv.sum_comp π (fun j => if w j = .star then 1 else 0)
  have he : (∑ j, ‖centre centres ((w ∘ π) j)‖) = ∑ j, ‖centre centres (w j)‖ :=
    Equiv.sum_comp π (fun j => ‖centre centres (w j)‖)
  have hm : (∑ j, centre centres ((w ∘ π) j)) = ∑ j, centre centres (w j) :=
    Equiv.sum_comp π (centre centres ∘ w)
  change (_ ∧ _ ∧ starCount (w ∘ π) ≤ _ ∧
    |(∑ j, ‖centre centres ((w ∘ π) j)‖) - R * (R - t)| ≤ _ ∧
    ‖∑ j, centre centres ((w ∘ π) j)‖ ≤ _) ↔ _
  rw [hn, hs, he, hm]
  rfl

/-- Convert the momentum coordinate used by the Fock wave to the cube coordinates. -/
def scaledPoint (c : Constants) (R : ℝ) (k : Space3) : Space3 := R • (c.length • k)

theorem norm_scaledPoint (c : Constants) {R : ℝ} (hR : 0 ≤ R) (k : Space3) :
    ‖scaledPoint c R k‖ = R * frequency c k := by
  have hlength : 0 ≤ c.length := Real.sqrt_nonneg _
  rw [scaledPoint, norm_smul, norm_smul, Real.norm_of_nonneg hR,
    Real.norm_of_nonneg hlength, frequency]

theorem sum_scaledPoint (c : Constants) (R : ℝ) (k : Fin n → Space3) :
    (∑ j, scaledPoint c R (k j)) = R • (c.length • ∑ j, k j) := by
  simp only [scaledPoint, Finset.smul_sum]

theorem norm_sum_scaledPoint (c : Constants) {R : ℝ} (hR : 0 ≤ R) (k : Fin n → Space3) :
    ‖∑ j, scaledPoint c R (k j)‖ = R * ‖c.length • ∑ j, k j‖ := by
  rw [sum_scaledPoint, norm_smul, Real.norm_of_nonneg hR]

/-- Per-slot support on either side of an effect, stated in physical momenta. -/
def legSupport (centres : ι → Space3) (C : ℝ) (c : Constants) (R : ℝ)
    (label : Outcome ι) (k : Space3) : Prop :=
  match label with
  | .cube a => ‖scaledPoint c R k - centres a‖ ≤ C * mesh R
  | .star => ‖scaledPoint c R k‖ ≤ starRadius R
  | .residual => True

def ambiguity (C R ν : ℝ) : ℝ :=
  (count R ν : ℝ) * (C * mesh R) + (starCap R : ℝ) * starRadius R

/-- The same total slot error bounds the sum of frequencies and the vector sum. -/
theorem support_discrepancy (centres : ι → Space3) (c : Constants) {C R ν : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (w : Fin n → Outcome ι) (k : Fin n → Space3)
    (hn : n ≤ count R ν) (hs : starCount w ≤ starCap R) (hr : ∀ j, w j ≠ .residual)
    (hk : ∀ j, legSupport centres C c R (w j) (k j)) :
    |R * (∑ j, frequency c (k j)) - ∑ j, ‖centre centres (w j)‖| ≤ ambiguity C R ν ∧
      ‖(∑ j, scaledPoint c R (k j)) - ∑ j, centre centres (w j)‖ ≤ ambiguity C R ν := by
  let a (j : Fin n) := scaledPoint c R (k j)
  let b (j : Fin n) := centre centres (w j)
  have hmesh : 0 ≤ C * mesh R := mul_nonneg hC (Real.rpow_nonneg hR _)
  have hstar : 0 ≤ starRadius R := by unfold starRadius; positivity
  have hslot (j : Fin n) : ‖a j - b j‖ ≤ C * mesh R + if w j = .star then starRadius R else 0 := by
    have hj := hk j
    cases h : w j with
    | cube q =>
      have hj' : ‖scaledPoint c R (k j) - centres q‖ ≤ C * mesh R := by
        simpa only [h, legSupport] using hj
      simpa [a, b, h, centre] using hj'
    | star =>
      have hb : b j = 0 := by simp only [b, h, centre]
      have hj' : ‖a j‖ ≤ starRadius R := by simpa only [a, h, legSupport] using hj
      rw [hb, sub_zero, ite_eq_left rfl]
      exact hj'.trans (le_add_of_nonneg_left hmesh)
    | residual => exact (hr j h).elim
  have hsumStar :
      (∑ j, if w j = .star then starRadius R else 0) = (starCount w : ℝ) * starRadius R := by
    rw [starCount, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  have hoff : (∑ j, ‖a j - b j‖) ≤ ambiguity C R ν := by
    calc
      _ ≤ ∑ j, (C * mesh R + if w j = .star then starRadius R else 0) :=
        Finset.sum_le_sum fun j _ => hslot j
      _ = (n : ℝ) * (C * mesh R) + (starCount w : ℝ) * starRadius R := by
        rw [Finset.sum_add_distrib, hsumStar]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hmesh)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hstar)
  have hnorm : (∑ j, ‖a j‖) = R * ∑ j, frequency c (k j) := by
    simp only [a, norm_scaledPoint c hR, Finset.mul_sum]
  constructor
  · rw [← hnorm, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      abs_norm_sub_norm_le (a j) (b j)).trans hoff)
  · rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans hoff

/-- Retained terms meet the physical energy and momentum windows at the enlarged width. -/
theorem support_of_mem_mask (centres : ι → Space3) (c : Constants) {C R t ν : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hsmall : ambiguity C R ν ≤ width R / 2)
    {w : Fin n → Outcome ι} {k : Fin n → Space3}
    (hw : w ∈ mask centres R t ν n) (hk : ∀ j, legSupport centres C c R (w j) (k j)) :
    |R * (∑ j, frequency c (k j)) - R * (R - t)| ≤ 3 * width R / 2 ∧
      R * ‖c.length • ∑ j, k j‖ ≤ 3 * width R / 2 := by
  obtain ⟨hn, hr, hs, he, hm⟩ := hw
  obtain ⟨hE, hM⟩ := support_discrepancy centres c hC hR w k hn hs hr hk
  constructor
  · rw [← sub_add_sub_cancel (R * (∑ j, frequency c (k j)))
      (∑ j, ‖centre centres (w j)‖) (R * (R - t))]
    exact (abs_add_le _ _).trans (by linarith only [hE, he, hsmall])
  · rw [← norm_sum_scaledPoint c hR]
    rw [← sub_add_cancel (∑ j, scaledPoint c R (k j)) (∑ j, centre centres (w j))]
    exact (norm_add_le _ _).trans (by linarith only [hM, hm, hsmall])

/-- On the simultaneous physical half-width tests, any term with acceptable
count and star count and with all of its slot supports is retained. -/
theorem mem_mask_of_half_width (centres : ι → Space3) (c : Constants) {C R t ν : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hsmall : ambiguity C R ν ≤ width R / 2)
    {w : Fin n → Outcome ι} {k : Fin n → Space3}
    (hn : n ≤ count R ν) (hs : starCount w ≤ starCap R) (hr : ∀ j, w j ≠ .residual)
    (hk : ∀ j, legSupport centres C c R (w j) (k j))
    (he : |R * (∑ j, frequency c (k j)) - R * (R - t)| ≤ width R / 2)
    (hm : R * ‖c.length • ∑ j, k j‖ ≤ width R / 2) :
    w ∈ mask centres R t ν n := by
  obtain ⟨hE, hM⟩ := support_discrepancy centres c hC hR w k hn hs hr hk
  refine ⟨hn, hr, hs, ?_, ?_⟩
  · rw [abs_sub_comm] at hE
    rw [← sub_add_sub_cancel (∑ j, ‖centre centres (w j)‖)
      (R * (∑ j, frequency c (k j))) (R * (R - t))]
    exact (abs_add_le _ _).trans (by linarith only [hE, he, hsmall])
  · rw [← norm_sum_scaledPoint c hR] at hm
    rw [norm_sub_rev] at hM
    rw [← sub_add_cancel (∑ j, centre centres (w j)) (∑ j, scaledPoint c R (k j))]
    exact (norm_add_le _ _).trans (by linarith only [hM, hm, hsmall])

/-- A rejected ordered term of acceptable counts vanishes on the half-width
tests when its scalar legs vanish off their respective input supports. -/
theorem rejected_product_eq_zero (centres : ι → Space3) (c : Constants) {C R t ν : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hsmall : ambiguity C R ν ≤ width R / 2)
    {w : Fin n → Outcome ι} {k : Fin n → Space3}
    (hn : n ≤ count R ν) (hs : starCount w ≤ starCap R) (hr : ∀ j, w j ≠ .residual)
    (hbad : w ∉ mask centres R t ν n)
    (he : |R * (∑ j, frequency c (k j)) - R * (R - t)| ≤ width R / 2)
    (hm : R * ‖c.length • ∑ j, k j‖ ≤ width R / 2)
    (f : Fin n → ℂ) (hf : ∀ j, f j ≠ 0 → legSupport centres C c R (w j) (k j)) :
    ∏ j, f j = 0 := by
  by_contra h
  have hk (j : Fin n) : legSupport centres C c R (w j) (k j) :=
    hf j (fun hz => h (Finset.prod_eq_zero (Finset.mem_univ j) hz))
  exact hbad (mem_mask_of_half_width centres c hC hR hsmall hn hs hr hk he hm)

end QG.Scalar.Records.OldRegister.Guard
