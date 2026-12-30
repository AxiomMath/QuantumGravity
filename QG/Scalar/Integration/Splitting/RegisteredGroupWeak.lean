import QG.Scalar.Integration.Splitting.RegisteredGroupChart
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFramePhase

/-! Weak decay of signed phases at almost every fixed spatial momentum. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering
open Canonical.CellFrame (atSpatial)
open private fieldFramePhase_total_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.FieldFramePhase

set_option autoImplicit false

/-- Joint absolute continuity of spatial momentum and the signed phase gives
weak decay in almost every momentum fibre, for every square-integrable
amplitude and test vector in that fibre. -/
theorem groupPhase_weak (c : Constants) {k n : ℕ} (w : Shell n)
    (π : SignedPhasePartition (k+1+n))
    (hac : (volume : Measure (Shell (k+1))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (cocompact ℝ)) :
    ∀ᵐ P ∂trialSpatialMeasure c, ∀ (V : Lp ℂ 2 (groupMeasure k))
      (u : ℕ → Lp ℂ 2 (groupMeasure k)),
      (∀ i, ⇑(u i) =ᵐ[groupMeasure k] fun z =>
        signedPhaseFactor c π (t i) (Fin.append (atSpatial c P z.1) w) * V z) →
      (∀ i, ‖u i‖ ≤ ‖V‖) ∧
        ∀ v : Lp ℂ 2 (groupMeasure k), Tendsto (fun i => ⟪v, u i⟫_ℂ) atTop (𝓝 0) := by
  let σ := trialSpatialMeasure c
  let μ := (volume : Measure (Shell k))
  let Φ (q : Shell (k+1)) := signedPhaseEnergy c π (Fin.append q w)
  let C (z : Space3 × Shell k) := c.hbar • atSpatial c z.1 z.2
  let E (z : Space3 × Shell k) := Φ (atSpatial c z.1 z.2)
  let J (q : Shell (k+1)) := ((total q).2, Φ (c.hbar⁻¹ • q))
  have hΦ : Measurable Φ :=
    (signedPhaseEnergy_continuous c π).measurable.comp
      ((fin_append_volume_preserving (V := Space3) (k+1) n).measurable.comp
        (measurable_id.prodMk measurable_const))
  have hC : QuasiMeasurePreserving C (σ.prod μ) volume :=
    (quasiMeasurePreserving_smul (volume : Measure (Shell (k+1))) c.quantum.ne').comp
      (trialSpatialChart_measurePreserving c k).quasiMeasurePreserving
  have hE : Measurable E := hΦ.comp (measurable_atSpatial c k)
  have hJ : Measurable J := (fieldFramePhase_total_measurable _).prodMk
    (hΦ.comp (measurable_const_smul _))
  have hJC : J ∘ C = fun z => (z.1, E z) := by
    funext z
    exact Prod.ext (total_atSpatial c z.1 z.2)
      (congrArg Φ (inv_smul_smul₀ c.quantum.ne' (atSpatial c z.1 z.2)))
  have hσ : (volume : Measure Space3) ≪ σ := by
    intro A hA
    change trialSpatialMeasure c A = 0 at hA
    rw [trialSpatialMeasure, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hA
    exact hA.resolve_left (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos c.quantum _))))
  have hJoint := ((hC.absolutelyContinuous.map hJ).trans hac).trans
    (hσ.prod (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure ℝ))))
  rw [Measure.map_map hJ hC.measurable, hJC] at hJoint
  have hLaw : ∀ᵐ P ∂σ, μ.map (fun q => E (P, q)) ≪ (volume : Measure ℝ) := by
    have h := fieldFibrePhase_ac σ μ MeasurableSet.univ hE (by rw [restrict_univ]; exact hJoint)
    simpa only [Set.mem_univ, Set.ofPred_true, restrict_univ] using h
  have htime : Tendsto (fun s : ℝ => s / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun s : ℝ => ‖s / c.hbar‖) (cocompact ℝ) atTop
    simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
    exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum
  filter_upwards [hLaw] with P hP
  intro V u hu
  refine ⟨fun i => Lp.norm_le_norm_of_ae_le ?_, fun v => ?_⟩
  · filter_upwards [hu i] with z hz
    rw [hz, norm_mul, signedPhaseFactor_norm, one_mul]
  · have hEP : Measurable (fun q => E (P, q)) :=
      hE.comp (measurable_const.prodMk measurable_id)
    have hProj : QuasiMeasurePreserving Prod.fst (groupMeasure k) μ :=
      quasiMeasurePreserving_fst
    have hSpin := (hProj.absolutelyContinuous.map hEP).trans hP
    rw [Measure.map_map hEP measurable_fst] at hSpin
    let A (z : Shell k × Spins (k+1)) := conj (v z) * V z
    have hA : Integrable A (groupMeasure k) := by
      simpa only [A, RCLike.inner_apply'] using (L2.integrable_inner (𝕜 := ℂ) v V)
    have hlim := (fieldOrbit_tendsto_of_ac (hEP.comp measurable_fst) hSpin A hA).comp
      (htime.comp ht)
    refine hlim.congr fun i => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu i] with z hz
    simp only [A, E, Φ, Function.comp_apply, RCLike.inner_apply', hz, signedPhaseFactor, neg_mul]
    ring


end QG.Scalar.Integration.RegisteredSplitting
