import QG.Scalar.Scattering.Radial.OccupationSpectralDisintegration
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreDilation
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreLorentz
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.Radial.OccupationRestMeasure

/-! The physical measure in the canonical log-mass and unit-rest-shape coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

theorem occupationFibreIntegral_shellAt (n : ℕ) (P : Four) (hP : P ∈ futureCone)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral n P F =
      ENNReal.ofReal (invariantMass P ^ (2*n)) *
        occupationFibreIntegral n (1, 0) (fun q => F (shellAt q (invariantMass P) P)) := by
  let m := invariantMass P
  let L := pairBoost P hP
  let B (p : Shell (2+n)) (j : Fin (2+n)) := momentumMap L (p j)
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hL : L.L (m, 0) = P := boostTo_mass_rest P hP
  have hB : Measurable B := by
    apply Measurable.of_eval
    intro j
    have hM : Continuous (momentumMap L) := continuous_momentumMap L
    exact hM.measurable.comp (measurable_pi_apply j)
  calc
    _ = occupationFibreIntegral n (m, 0) (fun q => F (B q)) := by
      rw [← hL]
      exact occupationFibreIntegral_lorentz L n _ hF
    _ = ENNReal.ofReal (m ^ (2*n)) *
        occupationFibreIntegral n (1, 0) (fun q => F (B (m • q))) :=
      occupationFibreIntegral_rest_mass hm n (hF.comp hB)
    _ = _ := by
      congr 1
      refine occupationFibreIntegral_congr_total n _ fun q _ => ?_
      congr 1
      funext j
      change (L.L (nullVec (m • q j))).2 = (boostTo P (m • nullVec (q j))).2
      have hnull : nullVec (m • q j) = m • nullVec (q j) :=
        Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le]) rfl
      rw [hnull]
      rfl

private theorem lintegral_occupationFibreIntegral_lab (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ P : Four, occupationFibreIntegral n P F) =
      ∫⁻ v : Space3, ∫⁻ E in Ioi ‖v‖, occupationFibreIntegral n (E, v) F := by
  let f := fun P => occupationFibreIntegral n P F
  have hf : Measurable f := measurable_occupationFibreIntegral n hF
  have hcut : futureCone.indicator f = f := by
    funext P
    by_cases hP : P ∈ futureCone
    · rw [Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP]
      exact (occupationFibreIntegral_eq_zero_outside n hP (F := F)).symm
  change (∫⁻ P : Four, f P) = _
  rw [← hcut, Measure.volume_eq_prod, lintegral_prod_symm' _
    (hf.indicator isOpen_futureCone.measurableSet)]
  refine lintegral_congr (μ := (volume : Measure Space3)) fun v => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr (μ := (volume : Measure ℝ)) fun E => ?_
  rfl

theorem lintegral_occupationSpectralMeasure_logMass (ϑ : Cutoff) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationSpectralMeasure n) =
      ∫⁻ v : Space3, ∫⁻ y : ℝ,
        ENNReal.ofReal (massAt ϑ y ^ 2 / (momentumAt ϑ v y).1 * massAt ϑ y ^ (2*n)) *
          occupationFibreIntegral n (1, 0)
            (fun q => F (shellAt q (massAt ϑ y) (momentumAt ϑ v y))) := by
  rw [lintegral_occupationSpectralMeasure n hF, lintegral_occupationFibreIntegral_lab n hF]
  refine lintegral_congr fun v => ?_
  rw [lintegral_momentumAt_energy]
  refine lintegral_congr fun y => ?_
  have hP : momentumAt ϑ v y ∈ futureCone := momentumAt_future ϑ v y
  have hm : invariantMass (momentumAt ϑ v y) = massAt ϑ y :=
    invariantMass_momentumAt ϑ v y
  change ENNReal.ofReal (massAt ϑ y ^ 2 / (momentumAt ϑ v y).1) *
      occupationFibreIntegral n (momentumAt ϑ v y) F = _
  rw [occupationFibreIntegral_shellAt n _ hP hF, hm, ← mul_assoc, ← ENNReal.ofReal_mul]
  exact div_nonneg (sq_nonneg _) ((norm_nonneg v).trans_lt hP).le

/-- The invariant packet measure without the common Fourier factor. -/
def occupationPacketMeasure (n : ℕ) : Measure (Shell (2+n)) :=
  volume.withDensity (fun p => ENNReal.ofReal (onShell p))

theorem measurable_shellAt_fixed {n : ℕ} (m : ℝ) (P : Four) :
    Measurable (fun q : Shell n => shellAt q m P) := by
  refine Measurable.of_eval fun j => ?_
  unfold shellAt boostTo nullVec
  fun_prop

/-- The square of the half density is the exact occupation-packet measure
in lab spatial momentum, log mass and the unit-rest phase-space measure. -/
theorem lintegral_occupationPacketMeasure_logMass (ϑ : Cutoff) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationPacketMeasure n) =
      ∫⁻ v : Space3, ∫⁻ y : ℝ,
        ENNReal.ofReal (halfDensity (2+n) (massAt ϑ y) (momentumAt ϑ v y).1 ^ 2) *
          ∫⁻ q, F (shellAt q (massAt ϑ y) (momentumAt ϑ v y)) ∂occupationRestMeasure n := by
  let Z := (2 * Real.pi)^4
  have hZ : 0 < Z := by dsimp [Z]; positivity
  let C := ENNReal.ofReal Z⁻¹
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let G := fun p : Shell (2+n) => C * F p
  have hG : Measurable G := measurable_const.mul hF
  have hW : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  have hWZ : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (Z * onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  calc
    _ = ∫⁻ p, G p ∂occupationSpectralMeasure n := by
      rw [occupationPacketMeasure, occupationSpectralMeasure,
        lintegral_withDensity_eq_lintegral_mul _ hW hF,
        lintegral_withDensity_eq_lintegral_mul _ hWZ hG]
      refine lintegral_congr fun p => ?_
      change ENNReal.ofReal (onShell p) * F p = ENNReal.ofReal (Z * onShell p) * (C * F p)
      have hCZ : ENNReal.ofReal Z * C = 1 := by
        change ENNReal.ofReal Z * ENNReal.ofReal Z⁻¹ = 1
        rw [← ENNReal.ofReal_mul hZ.le, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul hZ.le]
      calc
        _ = (ENNReal.ofReal Z * C) * (ENNReal.ofReal (onShell p) * F p) := by rw [hCZ, one_mul]
        _ = _ := by ac_rfl
    _ = _ := by
      rw [lintegral_occupationSpectralMeasure_logMass ϑ n hG]
      refine lintegral_congr fun v => lintegral_congr fun y => ?_
      let m := massAt ϑ y
      let P := momentumAt ϑ v y
      let T := fun q => F (shellAt q m P)
      change ENNReal.ofReal (m ^ 2 / P.1 * m ^ (2*n)) *
          occupationFibreIntegral n (1, 0) (fun q => C * T q) =
        ENNReal.ofReal (halfDensity (2+n) m P.1 ^ 2) * ∫⁻ q, T q ∂occupationRestMeasure n
      have hT : Measurable T := hF.comp (measurable_shellAt_fixed m P)
      rw [occupationFibreIntegral_const_mul n _ C hC T, lintegral_occupationRestMeasure n hT,
        ← mul_assoc]
      congr 1
      have hn : 2 + n - 2 = n := by omega
      have hsq := halfDensity_momentumAt_sq ϑ (2+n) v y
      rw [hn] at hsq
      change halfDensity (2+n) m P.1 ^ 2 = _ at hsq
      rw [hsq]
      have hA : 0 ≤ m ^ 2 / P.1 * m ^ (2*n) := by
        have hE := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
        have hm := massAt_pos ϑ y
        change 0 ≤ m ^ 2 / (momentumAt ϑ v y).1 * m ^ (2*n)
        exact mul_nonneg (div_nonneg (sq_nonneg _) hE.le) (pow_nonneg hm.le _)
      change ENNReal.ofReal (m ^ 2 / P.1 * m ^ (2*n)) * ENNReal.ofReal Z⁻¹ =
        ENNReal.ofReal (m ^ (2*n) * (m ^ 2 / P.1 / Z))
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      simp only [div_eq_mul_inv]
      ring

end QG.Scalar.Scattering
