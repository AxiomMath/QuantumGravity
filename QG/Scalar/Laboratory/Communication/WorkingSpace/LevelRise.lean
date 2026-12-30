import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelOperator
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison

/-! Bounded level rises and the exact signed paths for their adjoints. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator Recognition Fields
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection weylIntegral weylIntegral_apply)

variable {H K : Hilbert} {d : ℕ}

private theorem weylPath_integrand {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    (A : PlaneAction H d) {k : Y → ℂ} {p : Y → PhaseSpace d}
    (hk : Continuous k) (hki : Integrable k μ) (hp : Continuous p) (v : H.E) :
    StronglyMeasurable (fun t => k t • A.W (p t) v) ∧
      Integrable (fun t => k t • A.W (p t) v) μ := by
  have hc := (hk.smul ((A.cont v).comp hp)).stronglyMeasurable
  refine ⟨hc, (hki.norm.mul_const ‖v‖).mono' hc.aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun t => by rw [norm_smul, (A.W (p t)).norm_map]

private theorem weylPath_adjoint_apply {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    (A : PlaneAction H d) (k : Y → ℂ) (p : Y → PhaseSpace d) (T : Op H)
    (hT : ∀ v, T v = ∫ t, k t • A.W (p t) v ∂μ)
    (hI : ∀ v, Integrable (fun t => k t • A.W (p t) v) μ)
    (hI' : ∀ v, Integrable (fun t => conj (k t) • A.W (-p t) v) μ) (v : H.E) :
    T.adjoint v = ∫ t, conj (k t) • A.W (-p t) v ∂μ := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, hT, inner_integral_first (H := H) (hI u),
    ← integral_inner (hI' v)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [inner_smul_left, inner_smul_right, A.undo]

variable (A : PlaneAction H (1 + 0)) (B : Resolution 1 0) (n : ℕ)

theorem levelRise_integrand (v : H.E) :
    StronglyMeasurable (fun t => levelCoeff n t • A.W (levelPath B n t) v) ∧
      IntegrableOn (fun t => levelCoeff n t • A.W (levelPath B n t) v)
        (Icc (0 : ℝ) (2 * Real.pi)) :=
  weylPath_integrand A (levelCoeff_continuous n) (levelCoeff_continuous n).integrableOn_Icc
    (levelPath_continuous B n) v

theorem levelRise_adjoint_integrand (v : H.E) :
    StronglyMeasurable (fun t => conj (levelCoeff n t) • A.W (-levelPath B n t) v) ∧
      IntegrableOn (fun t => conj (levelCoeff n t) • A.W (-levelPath B n t) v)
        (Icc (0 : ℝ) (2 * Real.pi)) :=
  weylPath_integrand A (Complex.continuous_conj.comp (levelCoeff_continuous n))
    (Complex.continuous_conj.comp (levelCoeff_continuous n)).integrableOn_Icc
    (levelPath_continuous B n).neg v

/-- The level-n coherent circle integral as a bounded operator on the full carrier. -/
def levelRise : Op H := by
  let T : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∫ t in Icc (0 : ℝ) (2 * Real.pi), levelCoeff n t • A.W (levelPath B n t) v
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (levelRise_integrand A B n u).2 (levelRise_integrand A B n v).2
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply, smul_comm (levelCoeff n _) c, integral_smul] }
  refine T.mkContinuous (∫ t in Icc (0 : ℝ) (2 * Real.pi), ‖levelCoeff n t‖) fun v => ?_
  change ‖∫ t in Icc (0 : ℝ) (2 * Real.pi), levelCoeff n t • A.W (levelPath B n t) v‖ ≤
    (∫ t in Icc (0 : ℝ) (2 * Real.pi), ‖levelCoeff n t‖) * ‖v‖
  simpa only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const] using
    norm_integral_le_integral_norm (fun t => levelCoeff n t • A.W (levelPath B n t) v)

theorem levelRise_apply (v : H.E) :
    levelRise A B n v =
      ∫ t in Icc (0 : ℝ) (2 * Real.pi), levelCoeff n t • A.W (levelPath B n t) v := rfl

theorem levelRise_adjoint_apply (v : H.E) :
    (levelRise A B n).adjoint v =
      ∫ t in Icc (0 : ℝ) (2 * Real.pi), conj (levelCoeff n t) • A.W (-levelPath B n t) v :=
  weylPath_adjoint_apply A (levelCoeff n) (levelPath B n) (levelRise A B n)
    (levelRise_apply A B n) (fun v => (levelRise_integrand A B n v).2)
    (fun v => (levelRise_adjoint_integrand A B n v).2) v

theorem levelRise_vacuum (U : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos B U)) (v : A.spectator.E) :
    levelRise A B n (A.includeGround v) = (A.columns B U ht).V (fun _ => n) v :=
  levelColumn_integral A B U ht n v

/-- The normalized Gaussian symbol of the vacuum projection. -/
def gaussianVacuumCoeff (d : ℕ) (z : PhaseSpace d) : ℂ :=
  (gVolume 1 d)⁻¹ * (weightG 1 z : ℂ)

private theorem gaussianVacuumCoeff_continuous (d : ℕ) : Continuous (gaussianVacuumCoeff d) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (weightG_continuous 1))

private theorem gaussianVacuumCoeff_integrable (d : ℕ) : Integrable (gaussianVacuumCoeff d) :=
  ((weightG_int (n := d) one_pos).ofReal).const_mul _

variable (C : PlaneAction H d)

theorem vacuumProjection_integrand (v : H.E) :
    StronglyMeasurable (fun z => gaussianVacuumCoeff d z • C.W z v) ∧
      Integrable (fun z => gaussianVacuumCoeff d z • C.W z v) :=
  weylPath_integrand C (gaussianVacuumCoeff_continuous d) (gaussianVacuumCoeff_integrable d)
    continuous_id v

theorem vacuumProjection_adjoint_integrand (v : H.E) :
    StronglyMeasurable (fun z => conj (gaussianVacuumCoeff d z) • C.W (-z) v) ∧
      Integrable (fun z => conj (gaussianVacuumCoeff d z) • C.W (-z) v) := by
  have hc := Complex.continuous_conj.comp (gaussianVacuumCoeff_continuous d)
  refine weylPath_integrand C hc
    ((gaussianVacuumCoeff_integrable d).norm.mono' hc.aestronglyMeasurable ?_) continuous_neg v
  exact ae_of_all _ fun z => by simp only [Function.comp_apply, Complex.norm_conj, le_refl]

theorem vacuumProjection_apply_integral (v : H.E) :
    vacuumProjection C v = ∫ z, gaussianVacuumCoeff d z • C.W z v := by
  change (gVolume 1 d)⁻¹ • weylIntegral C (fun z => (weightG 1 z : ℂ))
    ((weightG_int (n := d) one_pos).ofReal) v = _
  rw [weylIntegral_apply, ← integral_smul]
  simp only [gaussianVacuumCoeff, mul_smul]

theorem vacuumProjection_adjoint_apply_integral (v : H.E) :
    (vacuumProjection C).adjoint v = ∫ z, conj (gaussianVacuumCoeff d z) • C.W (-z) v :=
  weylPath_adjoint_apply C (gaussianVacuumCoeff d) id (vacuumProjection C)
    (vacuumProjection_apply_integral C) (fun v => (vacuumProjection_integrand C v).2)
    (fun v => (vacuumProjection_adjoint_integrand C v).2) v

end QG.Scalar.Measurements.Laboratory
