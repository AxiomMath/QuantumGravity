import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalInnerLocalization

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel (Angle Space3 cis solid)
open QG.ScalarModel.BH.Driven (Bplus)

namespace QG.Scalar.Evaporation.TerminalOuterLocalization

open TerminalRadialWindow (Taper)

/-- The radial Jacobian identifies the Cartesian exterior wave and the
inner angular-radial wave on the same tapered positive-frequency band. -/
theorem positionWave_eq_inner (T : Taper) (physical cottonInv : Space3 → ℂ)
    (hpositive : tsupport T.χ ⊆ Ioi 0)
    (hA : Continuous (cartesianSymbol T physical cottonInv))
    (hAc : HasCompactSupport (cartesianSymbol T physical cottonInv))
    (d : ℝ) (x : Space3) :
    positionWave (cartesianSymbol T physical cottonInv) d x =
      TerminalInnerLocalization.positionWave T
        (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical (r • (n : Space3)))
        (fun (n : Angle) (r : ℝ) => cottonInv (r • (n : Space3))) d x := by
  let P := fun k => cis (cartesianPhase x d k)
  let F := fun k => P k * cartesianSymbol T physical cottonInv k
  have hP : Continuous P := by unfold P cartesianPhase cis; fun_prop
  have hF : Integrable F := (hP.mul hA).integrable_of_hasCompactSupport hAc.mul_left
  have hm := MeasurePreserving.symm (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hdim] at hm
  let G := fun z : Angle × Ioi (0 : ℝ) => F (z.2.val • z.1.val)
  have hG : Integrable G (solid.prod (Measure.volumeIoiPow 2)) := by
    have hsub := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hF.integrableOn
    exact (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := F ∘ Subtype.val)).mpr hsub
  have he : (∫ z, G z ∂solid.prod (Measure.volumeIoiPow 2)) = ∫ k, F k := by
    have eq := hm.integral_comp' (fun k => F k.val)
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton] at eq
    exact eq
  unfold positionWave TerminalInnerLocalization.positionWave
  congr 1
  change (∫ k, F k) = _
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  rw [← he, integral_prod _ hG]
  apply integral_congr_ae
  filter_upwards with n
  simp only [G, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const 2).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r^2) • F (r • (n : Space3))), Bplus, ← integral_div]
  let H := fun r : ℝ => cis (-TerminalInnerLocalization.phaseGap d x n * r) *
    TerminalInnerLocalization.radialSymbol T
      (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical (r • (n : Space3)))
      (fun (n : Angle) (r : ℝ) => cottonInv (r • (n : Space3))) n r / Real.sqrt (2 * Real.pi)
  have hcut : (∫ r in Ioi (0 : ℝ), H r) = ∫ r, H r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    have hz := image_eq_zero_of_notMem_tsupport (f := T.χ) (fun ht => hr (hpositive ht))
    simp [H, TerminalInnerLocalization.radialSymbol, hz]
  change _ = ∫ r, H r
  rw [← hcut]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hn : ‖(n : Space3)‖ = 1 := by simp
  have hrad : ‖r • (n : Space3)‖ = r := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
  have hphase : cartesianPhase x d (r • (n : Space3)) =
       -TerminalInnerLocalization.phaseGap d x n * r := by
    unfold cartesianPhase TerminalInnerLocalization.phaseGap
    rw [real_inner_smul_right, hrad]
    ring
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul,
    F, P, cartesianSymbol, hrad, hphase, H, TerminalInnerLocalization.radialSymbol]
  push_cast
  ring

end QG.Scalar.Evaporation.TerminalOuterLocalization
