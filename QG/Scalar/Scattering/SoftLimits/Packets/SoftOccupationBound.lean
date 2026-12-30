import QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

/-! A componentwise bound in the occupation spectral measure gives a
Cartesian sector norm bound on the tested output band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_hardShiftCartesian from QG.Scalar.Scattering.Shifts.HardShiftCartesian
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
open private sectorDiag_ofReal sectorDiag_ofReal' from QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

/-- The spectral normalization cancels between the incoming spin sum and
each outgoing spin. Summing the component bounds gives the spin cardinality. -/
theorem softOccupation_bound (c : Constants) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (P : Set (Shell 3)) (hP : MeasurableSet P) (u : Sector 2) (w : Sector 3)
    (hu : ∀ i, Measurable (fun k => u k i)) (hw : ∀ j, Measurable (fun k => w k j))
    (hU : Ordered (cartesian c u))
    (h : ∀ j, (∫⁻ k in P, ENNReal.ofReal (‖w k j‖ ^ 2) ∂occupationSpectralMeasure 1) ≤
      C * ∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) :
    (∀ j, MemLp (fun k => cartesian c (P.indicator w) k j) 2 volume) ∧
      normSector (cartesian c (P.indicator w)) ≤
        Real.sqrt ((Fintype.card (Spins 3) : ℝ) * C.toReal) * normSector (cartesian c u) := by
  let f := cartesian c (P.indicator w)
  let g := cartesian c u
  let R := (sectorInner g g).re
  have hInd (j : Spins 3) :
      (fun k => P.indicator w k j) = P.indicator (fun k => w k j) := by
    funext k
    by_cases hk : k ∈ P <;> simp [hk]
  have hMasked (j : Spins 3) : Measurable (fun k => P.indicator w k j) := by
    rw [hInd j]
    exact (hw j).indicator hP
  have hRestrict (j : Spins 3) :
      (∫⁻ k, ENNReal.ofReal (‖P.indicator w k j‖ ^ 2) ∂occupationSpectralMeasure 1) =
        ∫⁻ k in P, ENNReal.ofReal (‖w k j‖ ^ 2) ∂occupationSpectralMeasure 1 := by
    rw [← lintegral_indicator hP]
    apply lintegral_congr
    intro k
    by_cases hk : k ∈ P <;> simp [hk]
  have hNormPos : spectralNormalization ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi) ^ 4)).ne'
  have hNormFin : spectralNormalization ≠ ⊤ := ENNReal.ofReal_ne_top
  have hComponent (j : Spins 3) :
      (∫⁻ k, ENNReal.ofReal (‖f k j‖ ^ 2)) ≤ C * ENNReal.ofReal R := by
    have h' := h j
    rw [← hRestrict j, lintegral_hardShiftCartesian_sq c 1 (hMasked j),
      lintegral_hardShiftCartesian_spinSq c hu, ← sectorDiag_ofReal' hU.1] at h'
    change spectralNormalization * (∫⁻ k, ENNReal.ofReal (‖f k j‖ ^ 2)) ≤
      C * (spectralNormalization * ENNReal.ofReal R) at h'
    rw [mul_left_comm C spectralNormalization] at h'
    have hCancel := mul_le_mul_right h' spectralNormalization⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hNormPos hNormFin, one_mul] using hCancel
  have hF (j : Spins 3) : MemLp (fun k => f k j) 2 volume := by
    have hMeas : Measurable (fun k => f k j) := measurable_hardShiftCartesian c (hMasked j)
    apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
    refine ⟨(hMeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
    exact (hComponent j).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
  refine ⟨hF, ?_⟩
  let T := (Fintype.card (Spins 3) : ℝ) * C.toReal
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hDiag : (sectorInner f f).re ≤ T * R := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT (sectorInner_diag_nonneg g))).mp
    rw [sectorDiag_ofReal hF, ENNReal.ofReal_mul hT]
    have hCast : ENNReal.ofReal T = (Fintype.card (Spins 3) : ℝ≥0∞) * C := by
      dsimp only [T]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hC]
    rw [hCast]
    calc
      _ ≤ ∑ _j : Spins 3, C * ENNReal.ofReal R := Finset.sum_le_sum fun j _ => hComponent j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  change Real.sqrt (sectorInner f f).re ≤ Real.sqrt T * Real.sqrt R
  rw [← Real.sqrt_mul hT]
  exact Real.sqrt_le_sqrt hDiag

end QG.Scalar.Scattering
