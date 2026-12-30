import QG.Scalar.Geometry.Radial.Evolution.RadialBase
import QG.Scalar.Geometry.MassVariation.ContinuationAuxBounds
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Dirichlet.PositionOrbit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-! The native spherical projection is well defined on Lebesgue L² data. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol

private theorem memLp_angularIntegral {R : Type*} [MeasurableSpace R] {ν : Measure R} [SigmaFinite ν]
    {f : Angle × R → ℂ} (hf : MemLp f 2 (solid.prod ν)) :
    MemLp (fun r => ∫ n, f (n,r) ∂solid) 2 ν := by
  let _ : IsFiniteMeasure solid := inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)
  let _ : NeZero solid := ⟨(volume : Measure Space3).toSphere_ne_zero⟩
  let G (r : R) := ⨍ n, f (n,r) ∂solid
  have hm : AEStronglyMeasurable G ν := by
    simp_rw [G, average_eq]
    exact hf.aestronglyMeasurable.prod_swap.integral_prod_right'.const_smul _
  have hs : Integrable (fun p => ‖f p‖ ^ 2) (solid.prod ν) :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).mp hf.norm
  have ht : Integrable (fun r => ⨍ n, ‖f (n,r)‖ ^ 2 ∂solid) ν := by
    simp_rw [average_eq]
    exact (hs.integral_prod_right).const_mul _
  have hG : MemLp G 2 ν := by
    apply (memLp_congr_norm hm.norm hm (Eventually.of_forall fun _ => norm_norm _)).mp
    apply (memLp_two_iff_integrable_sq hm.norm).mpr
    refine ht.mono' (hm.norm.pow 2) ?_
    filter_upwards [hf.aestronglyMeasurable.prodMk_right, hs.prod_left_ae] with r hmeas hi
    have hfi : MemLp (fun n => f (n,r)) 2 solid := by
      apply (memLp_congr_norm hmeas.norm hmeas (Eventually.of_forall fun _ => norm_norm _)).mp
      exact (memLp_two_iff_integrable_sq hmeas.norm).mpr hi
    have hc : ConvexOn ℝ (univ : Set ℂ) (fun z => ‖z‖ ^ (2 : ℕ)) :=
      (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
    have hJ := hc.map_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hfi.integrable (by norm_num)) hi
    simpa only [G, Real.norm_of_nonneg (sq_nonneg _)] using hJ
  have he : solid.real univ • G = fun r => ∫ n, f (n,r) ∂solid := by
    funext r
    exact measure_smul_average (μ := solid) (f := fun n : Angle => f (n,r))
  rw [← he]
  exact hG.const_smul (solid.real univ)

/-- Angular integration preserves square-integrability with respect to
spatial Lebesgue measure. The representative is the actual sphere integral. -/
theorem sphericalIntegral_memLp {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun k : Space3 => ∫ n : Angle, f (‖k‖ • (n : Space3)) ∂solid) 2 volume := by
  let _ : IsFiniteMeasure solid := inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)
  let μ : Measure Space3 := volume
  let T := homeomorphUnitSphereProd Space3
  let C : Set Space3 := {0}ᶜ
  let ν := Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1)
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have hmap : (μ.comap ((↑) : C → Space3)).map ((↑) : C → Space3) = μ :=
    (map_comap_subtype_coe hC μ).trans (restrict_compl_singleton 0)
  have hp : MeasurePreserving ((↑) : C → Space3) (μ.comap ((↑) : C → Space3)) μ :=
    ⟨measurable_subtype_coe, hmap⟩
  have hT : MeasurePreserving T (μ.comap ((↑) : C → Space3)) (solid.prod ν) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hg := (hf.comp_measurePreserving hp).comp_measurePreserving (hT.symm T.toMeasurableEquiv)
  have hF : MemLp (fun p : Angle × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : Space3))) 2 (solid.prod ν) := by
    simpa only [T, Function.comp_def, Homeomorph.toMeasurableEquiv_symm_coe,
      homeomorphUnitSphereProd_symm_apply_coe] using hg
  have hG := (memLp_angularIntegral hF).comp_snd solid
  have hcomp := hG.comp_measurePreserving hT
  change MemLp _ 2 μ
  rw [← hmap, (MeasurableEmbedding.subtype_coe hC).memLp_map_measure_iff]
  simpa only [T, Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe] using hcomp

/-- The native stage's bounded-band taper and actual spherical projection
take every amplitude to smooth energy data in every Fourier order. -/
theorem stage_radialData_smoothEnergy {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) : SmoothEnergy (toEnergy units (S.radialData z)) := by
  intro m
  let u := DS.translate (-centre S.probe S.cutoff z) z
  let w (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  let f (k : Space3) := w k • u k sc
  have hu : Amplitude u := by
    have h (b : Amp) : xWeight 0 b = b := by
      funext k i
      simp [xWeight, weightedAmp]
    have hX : X 0 z := by simpa only [X, h] using hz
    simpa only [u, X, h] using X_translate hX (-centre S.probe S.cutoff z)
  have hs : Continuous S.taper := by
    have hc : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using hc
  have hwc : Continuous w := (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).pow m |>.mul
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).mul (hs.comp continuous_norm))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space3) (s.band j)).exists_bound_of_continuousOn hwc.continuousOn
  have hwb (k : Space3) : ‖w k‖ ≤ max M 0 := by
    by_cases hk : ‖k‖ ≤ s.band j
    · exact (hM k (by simpa only [mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · have ht : 1 - S.taper ‖k‖ = 1 := S.taperStep.2.2.2.2 _ (le_of_not_ge hk)
      have ht₀ : S.taper ‖k‖ = 0 := by linarith
      simp only [w, ht₀, mul_zero, norm_zero, le_max_right]
  have hw : MemLp w ∞ volume := memLp_top_of_bound hwc.aestronglyMeasurable _ (.of_forall hwb)
  have hf : MemLp f 2 volume := hw.smul (hu.1 sc)
  have hn (k : Space3) (n : Angle) : ‖‖k‖ • (n : Space3)‖ = ‖k‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have he (k : Space3) : xWeight m (toEnergy units (S.radialData z)) k sc =
      (∫ n : Angle, f (‖k‖ • (n : Space3)) ∂solid) / (4*Real.pi : ℝ) := by
    change bracket k ^ m • (Real.sqrt (units.hbar * ‖k‖) •
      ((∫ n : Angle, S.taper ‖‖k‖ • (n : Space3)‖ • u (‖k‖ • (n : Space3)) sc ∂solid) /
        (4*Real.pi : ℝ))) = _
    simp only [f, w, bracket, hn, mul_smul, integral_smul]
    simp [Complex.real_smul, div_eq_mul_inv, mul_assoc]
  refine ⟨fun i => ?_, .of_forall ?_⟩
  · rcases i with i | ⟨⟩
    · have hz₀ : (fun k => xWeight m (toEnergy units (S.radialData z)) k (Sum.inl i)) =
          (0 : Space3 → ℂ) := by
        funext k
        change bracket k ^ m • (Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ)) = 0
        simp
      rw [hz₀]
      exact MemLp.zero
    · change MemLp (fun k => xWeight m (toEnergy units (S.radialData z)) k sc) 2 volume
      simp_rw [he, div_eq_mul_inv]
      exact (sphericalIntegral_memLp hf).mul_const _
  · intro k
    simp [Screen, xWeight, toEnergy, weightedAmp, Stage.radialData, spherical, tt]

/-- Projected translations in the native fitted symbol have smooth energy
after applying the same stage's centring, taper, and spherical projection. -/
theorem stage_radialData_project_smoothEnergy {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) (x : Space3) :
    SmoothEnergy (toEnergy units (S.radialData (S.project (DS.translate x z)))) := by
  apply stage_radialData_smoothEnergy S
  unfold Stage.project meshProject
  exact DifferenceProof.amplitudeSum Finset.univ fun i _ =>
    QG.Boson.amplitude_smul _ (S.modes.valid i)

end QG.Scalar.Geometry
