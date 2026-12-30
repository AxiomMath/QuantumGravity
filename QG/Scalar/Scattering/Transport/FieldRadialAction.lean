import QG.Scalar.Scattering.Transport.FieldRadialAnalytic
import QG.Scalar.Scattering.Transport.FieldRadialDense
import QG.Scalar.Scattering.Transport.FieldRadialProduct
import QG.Scalar.Scattering.Transport.FieldRadialStar
import QG.Scalar.Scattering.LowerClock.LowerClockRestInput
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint

/-! Strong limits of the exact radial transforms for the field group phase,
including groups containing both active legs and spectators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- A single partition on a momentum chart. -/
def fieldPacketPhase {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : Constants)
    {k : ℕ} {q : X → Shell k} (hq : Measurable q) (π : SignedPhasePartition k) (t : ℝ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  trialPhaseIsometry μ (((signedPhaseEnergy_continuous c π).measurable.comp hq).const_mul
    (-(t / c.hbar)))

theorem fieldPacketPhase_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : Constants)
    {k : ℕ} {q : X → Shell k} (hq : Measurable q) (π : SignedPhasePartition k) (t : ℝ)
    (v : Lp ℂ 2 μ) :
    (fieldPacketPhase μ c hq π t v : X → ℂ) =ᵐ[μ]
      fun z => signedPhaseFactor c π t (q z) * v z :=
  trialPhaseIsometry_ae μ (((signedPhaseEnergy_continuous c π).measurable.comp hq).const_mul
    (-(t / c.hbar))) v

theorem fieldRadialScalar (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {E : ℝ → ℝ} (hE : AnalyticOnNhd ℝ E univ) (out : Bool) (u : RadialScalarL2) :
    ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ) (hE.continuous.measurable.const_mul (-t))
      U.symm (radialWidthOperator ϑ w (U u))) (times out) (𝓝 v) := by
  apply fieldRadialDense _ hE out _ u
  intro a b hab hd f g hg hs he
  cases w with
  | none => exact fieldRadialStar ϑ hE.contDiff out hab hd f hg hs he
  | some w => exact fieldRadialLocal ϑ hw.1 hE.contDiff out hab hd f hg hs he

theorem fieldRadialAction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : Constants) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {k : ℕ} {q : X × ℝ → Shell k} (hq : Measurable q) (π : SignedPhasePartition k)
    (ha : ∀ᵐ z ∂μ, AnalyticOnNhd ℝ (fun y => signedPhaseEnergy c π (q (z,y))) univ)
    (out : Bool) (u : RadialProductL2 μ) :
    ∃ v, Tendsto (fun t =>
      let U := fieldPacketPhase (μ.prod volume) c hq π t
      U.symm (radialProductOperator μ (radialWidthOperator ϑ w) (U u))) (times out) (𝓝 v) := by
  have htime : Tendsto (fun t : ℝ => t / c.hbar) (times out) (times out) := by
    cases out
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot).atBot_div_const c.quantum
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_div_const c.quantum
  obtain ⟨v, hv⟩ := fieldRadialProduct μ (radialWidthOperator ϑ w)
    ((signedPhaseEnergy_continuous c π).measurable.comp hq) out
    (ha.mono fun _ h f => fieldRadialScalar ϑ hw h out f) u
  exact ⟨v, hv.comp htime⟩

open private spectatorRestVolume restBaseVolume
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_restFullMomentum lowerClock_restFullMomentum_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockRestInput

def fieldRestPhase (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) :
    Lp ℂ 2 (spectatorRestVolume m n) ≃ₗᵢ[ℂ] Lp ℂ 2 (spectatorRestVolume m n) :=
  fieldPacketPhase _ c (lowerClock_restFullMomentum_quasi c ϑ m n).measurable π t

def fieldRestWidth (ϑ : Cutoff) (w : Option ℝ) (m n : ℕ) :
    Lp ℂ 2 (spectatorRestVolume m n) →L[ℂ] Lp ℂ 2 (spectatorRestVolume m n) :=
  radialProductOperator ((volume : Measure (Shell n)).prod (restBaseVolume m))
    (radialWidthOperator ϑ w)

theorem fieldRestWidth_adjoint (ϑ : Cutoff) (w : Option ℝ) (m n : ℕ) :
    (fieldRestWidth ϑ w m n).adjoint = -fieldRestWidth ϑ w m n := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
  have h := radialProductOperator_skew_inner ((volume : Measure (Shell n)).prod (restBaseVolume m))
    (radialWidthOperator ϑ w) (radialWidthOperator_adjoint ϑ w) u v
  change ⟪fieldRestWidth ϑ w m n u, v⟫_ℂ = -⟪u, fieldRestWidth ϑ w m n v⟫_ℂ at h
  rw [h, neg_neg]

/-- The transform acts on each oscillating input as the same oscillation
on a fixed coefficient, up to an error tending to zero in norm. -/
theorem fieldRestPhase_width (c : Constants) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {m n : ℕ} (π : SignedPhasePartition (2+m+n)) (out : Bool)
    (u : Lp ℂ 2 (spectatorRestVolume m n)) :
    let T := fieldRestWidth ϑ w m n
    ∃ v, Tendsto (fun t => T (fieldRestPhase c ϑ π t u) - fieldRestPhase c ϑ π t v)
      (times out) (𝓝 0) := by
  intro T
  obtain ⟨v,hv⟩ := fieldRadialAction ((volume : Measure (Shell n)).prod (restBaseVolume m))
    c ϑ hw (lowerClock_restFullMomentum_quasi c ϑ m n).measurable π
    (fieldRadialAnalytic c ϑ (m := m) (n := n) π) out u
  let v' : Lp ℂ 2 (spectatorRestVolume m n) := v
  refine ⟨v', tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hv).congr fun t => ?_
  let U := fieldRestPhase c ϑ (m := m) (n := n) π t
  change dist (U.symm (T (U u))) v' = ‖T (U u) - U v'‖
  rw [← U.isometry.dist_eq, U.apply_symm_apply, dist_eq_norm]

end QG.Scalar.Scattering
