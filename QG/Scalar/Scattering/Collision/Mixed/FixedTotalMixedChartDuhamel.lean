import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMeasuredMiddle

/-! Measured two-crossing limit of the dressed scalar-first chart columns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

/-- The chart correction uses the adjoint signed time on the outgoing
column, the forward time on the incoming one, and the full middle group. -/
def fixedTotalMixedChartDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  mixedRestDuhamelKernel (fixedTotalCrossingMiddle P P.property G)
    (fun s => fixedTotalDressedMixedRestColumn A c β hβ P (s.2-1))
    (fun s => fixedTotalDressedMixedRestColumn A c β hβ P s.1) hω hM hωB

private theorem eventually_norm_le_on_compact_time {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] {Q : X} {f : X → ℝ → E} {K : Set ℝ}
    (hK : IsCompact K) (hTime : Continuous (f Q))
    (hf : ∀ s ∈ K, ContinuousAt (fun q : X × ℝ => f q.1 q.2) (Q,s)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in 𝓝 Q, ∀ s ∈ K, ‖f P s‖ ≤ C := by
  obtain ⟨B, hB⟩ := (hK.image hTime.norm).bddAbove
  let C := max 0 B + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  apply hK.eventually_forall_of_forall_eventually
  intro s hs
  have hle : ‖f Q s‖ ≤ B := hB ⟨s, hs, rfl⟩
  have hlt : ‖f Q s‖ < C := hle.trans_lt
    ((le_max_right 0 B).trans_lt (lt_add_one (max 0 B)))
  exact ((hf s hs).norm.eventually (Iio_mem_nhds hlt)).mono fun q hq => hq.le

private theorem eventually_norm_le_chartDuhamelEndpoints
    (Q : futureCone) (f : futureCone → ℝ → ExitColumn)
    (hTime : Continuous (f Q))
    (hf : ∀ s : ℝ, ContinuousAt (fun q : futureCone × ℝ => f q.1 q.2) (Q,s)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in 𝓝 Q, ∀ s ∈ mixedDuhamelTimes,
      ‖f P (s.2-1)‖ ≤ C ∧ ‖f P s.1‖ ≤ C := by
  obtain ⟨C, hC, hloc⟩ := eventually_norm_le_on_compact_time
    (K := Icc (-1 : ℝ) 1) isCompact_Icc hTime (fun s _ => hf s)
  refine ⟨C, hC, hloc.mono ?_⟩
  intro P hP s hs
  obtain ⟨h₁, h₂, h₃⟩ := hs
  exact ⟨hP (s.2-1) ⟨by linarith, by linarith⟩, hP s.1 ⟨by linarith, by linarith⟩⟩

set_option maxHeartbeats 1000000 in
private theorem continuousAt_fixedTotalMixedChartDuhamel_of_endpoints
    (Q : futureCone)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (hG : ∀ (s : ℝ) (u : RestHilbert.E), ContinuousAt
      (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s u) Q)
    (f : futureCone → ℝ → ExitColumn)
    (hTime : ∀ P, Continuous (f P))
    (hf : ∀ s : ℝ, ContinuousAt (fun q : futureCone × ℝ => f q.1 q.2) (Q,s))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    ContinuousAt (fun P : futureCone =>
      mixedRestDuhamelKernel (fixedTotalCrossingMiddle P P.property (G P))
        (fun s => f P (s.2-1)) (fun s => f P s.1) hω hM hωB) Q := by
  obtain ⟨C, hC, hBound⟩ := eventually_norm_le_chartDuhamelEndpoints Q f (hTime Q) hf
  have hp (s : ℝ) : Tendsto (fun P => f P s) (𝓝 Q) (𝓝 (f Q s)) := by
    have hPair : Continuous (fun P : futureCone => (P,s)) :=
      continuous_id.prodMk continuous_const
    exact (hf s).comp_of_eq hPair.continuousAt rfl
  have hCont (P : futureCone) :
      Continuous (fun s : ℝ × ℝ => f P (s.2-1)) ∧
        Continuous (fun s : ℝ × ℝ => f P s.1) :=
    ⟨(hTime P).comp (continuous_snd.sub continuous_const), (hTime P).comp continuous_fst⟩
  exact tendsto_fixedTotalMeasuredMiddle (ι := futureCone) (l := 𝓝 Q)
    (μ := angularPhase) (ν := angularPhase) (P := Subtype.val) (Q := Q.val)
    (fun P => P.property) Q.property G (G Q) hG
    (f := fun P s => f P (s.2-1)) (f₀ := fun s => f Q (s.2-1))
    (g := fun P s => f P s.1) (g₀ := fun s => f Q s.1) hω hM hC hωB
    (Eventually.of_forall hCont) hBound
    (ae_of_all _ fun s => hp (s.2-1)) (ae_of_all _ fun s => hp s.1)

/-- At a regular total the two dressed chart columns admit one local
bound on the entire unit Duhamel triangle. Thus the measured correction
is continuous when the transported full group is strongly continuous. -/
theorem continuousAt_fixedTotalMixedChartDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (Q : futureCone)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (hG : ∀ (s : ℝ) (u : RestHilbert.E), ContinuousAt
      (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s u) Q)
    (hColumn : ContinuousAt (fixedTotalMixedRestColumnLp A c) Q.val)
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ M) :
    ContinuousAt (fun P => fixedTotalMixedChartDuhamel A c β hβ P (G P) hω hM hωB) Q :=
  continuousAt_fixedTotalMixedChartDuhamel_of_endpoints Q G hG
    (fixedTotalDressedMixedRestColumn A c β hβ)
    (continuous_fixedTotalDressedMixedRestColumn_time A c β hβ)
    (fun s => continuousAt_fixedTotalDressedMixedRestColumn A c β hβ Q s hColumn) hω hM hωB

end QG.Scalar.Scattering
