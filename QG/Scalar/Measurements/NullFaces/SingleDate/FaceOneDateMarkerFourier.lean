import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSpatialTail
/-! The normalized copy-false marker on the nine Cartesian comoving
momentum coordinates with their original Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory Set LineDeriv QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff FourierTransform SchwartzMap
open private markerDerivative from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSpatialTail
namespace QG.Scalar.Laboratory

abbrev OneDateMarkerCartesian := EuclideanSpace ℝ (Fin 3 × Fin 3)

private def markerCurry := MeasurableEquiv.curry (Fin 3) (Fin 3) ℝ

private theorem markerCurry_preserving : MeasurePreserving markerCurry := by
  have h : MeasurePreserving markerCurry.symm := by
    refine ⟨markerCurry.symm.measurable, ?_⟩
    symm
    apply Measure.pi_eq
    intro S hS
    have hpre : markerCurry.symm ⁻¹' (pi univ S) =
        pi univ (fun i => pi univ (fun j => S (i,j))) := by
      ext z
      simp only [mem_preimage, mem_univ_pi]
      exact ⟨fun h i j => h (i,j), fun h p => h p.1 p.2⟩
    rw [Measure.map_apply markerCurry.symm.measurable (MeasurableSet.univ_pi hS), hpre,
      volume_pi_pi, Fintype.prod_prod_type]
    simp only [volume_pi_pi]
  exact h.symm markerCurry.symm

private def markerCartesianMeasurable : OneDateMarkerCartesian ≃ᵐ Shell 3 :=
  ((MeasurableEquiv.toLp 2 ((Fin 3 × Fin 3) → ℝ)).symm.trans markerCurry).trans
    (MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

/-- Group the Fourier coordinates into the original three physical legs. -/
def oneDateMarkerCartesianChart : OneDateMarkerCartesian ≃L[ℝ] Shell 3 :=
  (show OneDateMarkerCartesian ≃ₗ[ℝ] Shell 3 from
    { toEquiv := markerCartesianMeasurable.toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem oneDateMarkerCartesianChart_preserving : MeasurePreserving oneDateMarkerCartesianChart :=
  (volume_preserving_pi fun _ : Fin 3 => PiLp.volume_preserving_toLp (Fin 3)).comp
    (markerCurry_preserving.comp (PiLp.volume_preserving_ofLp (Fin 3 × Fin 3)))

private def markerComovingArg (a : ℝ) : OneDateMarkerCartesian → Shell 3 :=
  fun p => oneDateMarkerCartesianChart (a⁻¹ • p)

/-- The inverse scale in momentum and the accompanying half-density
preserve the norm when passing to comoving Fourier coordinates. -/
def oneDateMarkerComovingValue (a ρ : ℝ) (p : OneDateMarkerCartesian) : ℂ :=
  ((Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) *
    oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (markerComovingArg a p) : ℝ) : ℂ)

/-- This is the actual correlated wave as a Schwartz function in the
Cartesian coordinates used by the simultaneous spatial-tail estimate. -/
def oneDateMarkerComoving {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) : 𝓢(OneDateMarkerCartesian, ℂ) := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  let e := (Homeomorph.smulOfNeZero (α := OneDateMarkerCartesian) a⁻¹ (inv_ne_zero hp.ne')).trans
    oneDateMarkerCartesianChart.toHomeomorph
  have hReal : HasCompactSupport (oneDateMarkerWave a (oneDateMarkerEnvelope ρ) ∘ e) :=
    (oneDateMarkerWave_compact hp _).comp_homeomorph e
  have hC : HasCompactSupport (oneDateMarkerComovingValue a ρ) :=
    (hReal.mul_left (f := fun _ => Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian))).comp_left
      Complex.ofReal_zero
  have hD : ContDiff ℝ ∞ (oneDateMarkerComovingValue a ρ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((oneDateMarkerWave_smooth ha hρ hw).comp
        (oneDateMarkerCartesianChart.contDiff.comp (by
          change ContDiff ℝ ∞ (fun p : OneDateMarkerCartesian => a⁻¹ • p)
          fun_prop))))
  exact hC.toSchwartzMap hD

/-- The normalized Cartesian wave has exactly unit Lebesgue L² mass. -/
theorem oneDateMarkerComoving_mass {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    (∫ p, ‖oneDateMarkerComovingValue a ρ p‖ ^ 2) = 1 := by
  let J := a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian
  have hJ : 0 < J := pow_pos (inv_pos.mpr ha) _
  have hPoint (p : OneDateMarkerCartesian) : ‖oneDateMarkerComovingValue a ρ p‖ ^ 2 =
      J * oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (markerComovingArg a p) ^ 2 := by
    rw [oneDateMarkerComovingValue, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hJ.le]
  simp_rw [hPoint]
  rw [integral_const_mul]
  let f := fun q : OneDateMarkerCartesian =>
    oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (oneDateMarkerCartesianChart q) ^ 2
  change J * (∫ p, f (a⁻¹ • p)) = 1
  rw [Measure.integral_comp_smul_of_nonneg volume f (a⁻¹) (hR := inv_nonneg.mpr ha.le), smul_eq_mul]
  unfold f
  have hvol := oneDateMarkerCartesianChart_preserving.integral_comp
    oneDateMarkerCartesianChart.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun k => oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k ^ 2)
  rw [hvol, (oneDateMarkerWave_unit ha hρ hw).2.1, mul_one]
  exact mul_inv_cancel₀ hJ.ne'

/-- The prescribed total-momentum scale is strictly inside the positive
normalization region for every sufficiently large date. -/
theorem oneDateMarkerRadius_strict_eventually {τ : ℝ} (hτ : τ ≤ 1 / 8) :
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧ 0 < a ^ (-1 + τ) ∧
      a ^ (-1 + τ) < (20 * a ^ (3 / 4 : ℝ))⁻¹ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < 1 / 4 - τ by linarith)).eventually_gt_atTop 20] with a ha hlarge
  have hp : 0 < a := zero_lt_one.trans_le ha
  refine ⟨ha, Real.rpow_pos_of_pos hp _, ?_⟩
  rw [← one_div, lt_div_iff₀ (show 0 < 20 * a ^ (3 / 4 : ℝ) by positivity)]
  calc
    _ = 20 * a ^ (-(1 / 4 - τ)) := by
      rw [← mul_assoc, mul_comm (a ^ (-1 + τ)) 20, mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring
    _ < 1 := by
      rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hp _)]
      exact hlarge

/-- The exact comoving marker satisfies the simultaneous spatial bound
outside a Cartesian collar on any of its three legs. The only right-hand
inputs are the nine genuine Cartesian derivative norms. -/
theorem oneDateMarkerComoving_tail {a ρ b : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) (hb : 0 < b) (j : ℕ) :
    let f := oneDateMarkerComoving ha hρ hw
    (2 * Real.pi * b) ^ (2 * j) *
      (∫ x in {x : OneDateMarkerCartesian | ∃ i : Fin 3 × Fin 3, b ≤ |x i|}, ‖𝓕⁻ f x‖ ^ 2) ≤
        ∑ i : Fin 3 × Fin 3, ∫ p, ‖((lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[j] f) p‖ ^ 2 := by
  simpa only [markerDerivative, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul] using oneDateMarkerSpatialTail (fun i : Fin 3 × Fin 3 => EuclideanSpace.single i (1 : ℝ))
    (oneDateMarkerComoving ha hρ hw) hb j

end QG.Scalar.Laboratory
