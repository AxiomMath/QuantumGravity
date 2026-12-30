import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialDivision

/-! Smooth division at zero in the width parameter of a cell. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem iteratedDeriv_mul_radius_zero {g : ℝ → ℝ} (j : ℕ)
    (hg : ContDiffAt ℝ (j + 1 : ℕ) g 0) :
    iteratedDeriv (j + 1) (fun t => t * g t) 0 = (j + 1 : ℝ) * iteratedDeriv j g 0 := by
  rw [iteratedDeriv_fun_mul (f := fun t : ℝ => t) contDiff_id.contDiffAt hg]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro hi
    exact (hi (Finset.mem_range.mpr (by omega))).elim

/-- Vanishing of the radial derivatives of order below `m` gives a jointly smooth quotient
by `t^m`. Its value at zero is determined by the derivative of order `m`. -/
theorem stationCellDivision {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {U : Set P} (hU : IsOpen U) {R : ℝ} (hR : 0 < R) (f : P × ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.Ioo (-R) R)) (m : ℕ)
    (h : ∀ p ∈ U, ∀ j < m, iteratedDeriv j (fun t => f (p, t)) 0 = 0) :
    ∃ g : P × ℝ → ℝ, ContDiffOn ℝ ∞ g (U ×ˢ Set.Ioo (-R) R) ∧
      (∀ p ∈ U, ∀ t ∈ Set.Ioo (-R) R, f (p, t) = t ^ m * g (p, t)) ∧
      ∀ p ∈ U, iteratedDeriv m (fun t => f (p, t)) 0 = (Nat.factorial m : ℝ) * g (p, 0) := by
  let O := U ×ˢ Ioo (-R) R
  have hO : IsOpen O := hU.prod isOpen_Ioo
  have hZero : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
  have hSegment : O ⊆ QG.Scalar.Laboratory.radialSegmentDomain O := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩ s hs
    refine ⟨hp, abs_lt.mp ?_⟩
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt (abs_lt.mpr ht)
  induction m generalizing f with
  | zero =>
    exact ⟨f, hf, fun p _ t _ => by rw [pow_zero, one_mul],
      fun p _ => by rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul]⟩
  | succ m ih =>
    let q := QG.Scalar.Laboratory.radialDivision f
    have hq : ContDiffOn ℝ ∞ q O := by
      apply contDiffOn_infty.mpr
      intro n
      exact (QG.Scalar.Laboratory.radialDivision_contDiffOn hO n
        (F := f) (hf.of_le (by simp))).mono hSegment
    have hFactor (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo (-R) R) :
        f (p, t) = t * q (p, t) := by
      have hfZero : f (p, 0) = 0 := by
        simpa only [iteratedDeriv_zero] using h p hp 0 (Nat.zero_lt_succ m)
      have hqFactor := QG.Scalar.Laboratory.radialDivision_factor hO
        (F := f) (hf.of_le (by simp)) (hSegment (show (p, t) ∈ O from ⟨hp, ht⟩))
      change t * q (p, t) = f (p, t) - f (p, 0) at hqFactor
      simpa only [hfZero, sub_zero] using hqFactor.symm
    have hStep (p : P) (hp : p ∈ U) (j : ℕ) :
        iteratedDeriv (j + 1) (fun t => f (p, t)) 0 =
          (j + 1 : ℝ) * iteratedDeriv j (fun t => q (p, t)) 0 := by
      have hNear : (fun t => f (p, t)) =ᶠ[𝓝 (0 : ℝ)] fun t => t * q (p, t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hZero] with t ht
        exact hFactor p hp t ht
      have hSection : ContDiffAt ℝ ∞ (fun t : ℝ => q (p, t)) 0 :=
        (hq.contDiffAt (hO.mem_nhds (show (p, 0) ∈ O from ⟨hp, hZero⟩))).comp 0
          (contDiffAt_const.prodMk contDiffAt_id)
      rw [hNear.iteratedDeriv_eq (j + 1)]
      exact iteratedDeriv_mul_radius_zero j (hSection.of_le (by simp))
    have hqVanishing (p : P) (hp : p ∈ U) (j : ℕ) (hj : j < m) :
        iteratedDeriv j (fun t => q (p, t)) 0 = 0 := by
      have hProd := hStep p hp j
      rw [h p hp (j + 1) (Nat.succ_lt_succ hj)] at hProd
      exact (mul_eq_zero.mp hProd.symm).resolve_left (by positivity)
    obtain ⟨g, hg, hgFactor, hgJet⟩ := ih q hq hqVanishing
    refine ⟨g, hg, ?_, ?_⟩
    · intro p hp t ht
      rw [hFactor p hp t ht, hgFactor p hp t ht, pow_succ]
      ring
    · intro p hp
      rw [hStep p hp m, hgJet p hp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]

end QG.Scalar.Measurements.Stations
