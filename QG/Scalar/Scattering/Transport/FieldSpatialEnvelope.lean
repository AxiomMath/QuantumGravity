import QG.ScalarModel.Realization
import QG.Spectral.Translations

/-! A common finite spatial measure bounds charge tests on a time-dependent family. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

def FieldSpatialEnvelope {c : Constants} (x : Realized c) (u : ℝ → x.H.E) : Prop :=
  ∃ μ : Measure Space3, IsFiniteMeasure μ ∧
    ∀ t (g : Space3 → ℂ), IsBoundedBorel g →
      ‖x.F.charge.bounded (fun P => g P.2) (u t)‖^2 ≤ ∫ P, ‖g P‖^2 ∂μ

variable {c : Constants} {x : Realized c} {u : ℝ → x.H.E}

/-- Testing with the constant symbol gives a uniform bound on the family. -/
theorem FieldSpatialEnvelope.bounded (hu : FieldSpatialEnvelope x u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖u t‖ ≤ B := by
  obtain ⟨μ, _, hμ⟩ := hu
  refine ⟨Real.sqrt (μ.real Set.univ), Real.sqrt_nonneg _, fun t => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  simpa only [show (fun _ : Four => (1 : ℂ)) = 1 from rfl, Recognition.boundedOne,
    norm_one, one_pow, integral_const, smul_eq_mul, mul_one] using
      hμ t (fun _ => 1) Recognition.bbOne

/-- Uniformly bounded spatial symbols tending pointwise to zero also tend to
zero when applied to any dates in the enveloped family. -/
theorem FieldSpatialEnvelope.vanish (hu : FieldSpatialEnvelope x u)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (t : ι → ℝ) (g : ι → Space3 → ℂ) (hg : ∀ i, Measurable (g i))
    (hb : ∃ B : ℝ, ∀ i P, ‖g i P‖ ≤ B) (hl : ∀ P, Tendsto (fun i => g i P) l (𝓝 0)) :
    Tendsto (fun i => ‖x.F.charge.bounded (fun P => g i P.2) (u (t i))‖) l (𝓝 0) := by
  obtain ⟨μ, hμFinite, hμ⟩ := hu
  let _ : IsFiniteMeasure μ := hμFinite
  obtain ⟨B, hB⟩ := hb
  have hlim : Tendsto (fun i => ∫ P, ‖g i P‖ ^ 2 ∂μ) l (𝓝 0) := by
    rw [← integral_zero Space3 ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B^2)
      (.of_forall fun i => ((hg i).norm.pow_const 2).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · exact .of_forall fun i => .of_forall fun P => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB i P) 2
    · exact .of_forall fun P => by simpa using (hl P).norm.pow 2
  have hsq : Tendsto (fun i => ‖x.F.charge.bounded (fun P => g i P.2) (u (t i))‖^2)
      l (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun i => hμ (t i) (g i) ⟨hg i, B, hB i⟩) hlim
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- A spatially commuting contraction preserves the same envelope measure. -/
theorem FieldSpatialEnvelope.map (hu : FieldSpatialEnvelope x u)
    (T : Op x.H) (hT : ‖T‖ ≤ 1)
    (hComm : ∀ g : Space3 → ℂ, IsBoundedBorel g →
      Commute T (x.F.charge.bounded (fun P => g P.2))) :
    FieldSpatialEnvelope x (fun t => T (u t)) := by
  obtain ⟨μ, hFin, hμ⟩ := hu
  refine ⟨μ, hFin, fun t g hg => ?_⟩
  have h := DFunLike.congr_fun (hComm g hg).eq (u t)
  change T (x.F.charge.bounded (fun P => g P.2) (u t)) =
    x.F.charge.bounded (fun P => g P.2) (T (u t)) at h
  rw [← h]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hμ t g hg)
  simpa only [one_mul] using T.le_of_opNorm_le hT (x.F.charge.bounded (fun P => g P.2) (u t))

/-- A constant family has its own spatial charge law as an envelope. -/
theorem FieldSpatialEnvelope.const (x : Realized c) (v : x.H.E) :
    FieldSpatialEnvelope x (fun _ => v) := by
  let σ := x.F.charge.law v
  let _ : IsFiniteMeasure σ := x.F.charge.finite v
  let proj : Four → Space3 := Prod.snd
  refine ⟨σ.map proj, Measure.isFiniteMeasure_map σ proj, fun _ g hg => ?_⟩
  have hB : IsBoundedBorel (fun P : Four => g P.2) :=
    ⟨hg.1.comp measurable_snd, hg.2.imp fun _ h P => h P.2⟩
  have hGraph : Graph (x.F.charge.mult (fun P => g P.2)) v
      (x.F.charge.bounded (fun P => g P.2) v) := by
    rw [x.F.charge.agrees _ hB]
    exact ⟨Submodule.mem_top, rfl⟩
  rw [Recognition.graphNorm x.F.charge hB.1 hGraph]
  exact (integral_map measurable_snd.aemeasurable (hg.1.norm.pow_const 2).aestronglyMeasurable).ge

end QG.Scalar.Scattering
