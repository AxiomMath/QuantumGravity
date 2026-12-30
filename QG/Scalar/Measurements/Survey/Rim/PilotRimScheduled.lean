import QG.Scalar.Measurements.Survey.Rim.PilotRimCombined
import QG.Scalar.Measurements.Survey.Rim.StationPilotCap

/-! Uniform scheduled rim tests for the design with cap-dependent grazing offsets. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Canonical.PilotSettings QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.Scalar.Laboratory.PilotRimPhaseComparison
open QG.ScalarModel.Stations (Record frequency faceSlopes)
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

/-- Changing grazing offsets preserves all fields of the chosen schedule. -/
private def rimScheduleBase {D : Design} {κ O : Fin 6 → ℝ} {hO : ∀ i, 0 ≤ O i}
    {N : ℕ} {t₀ C : ℝ} (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C) :
    PilotChosenSchedule D κ N t₀ C where
  ready := A.ready
  finish := A.finish
  start := A.start
  stop := A.stop
  ready_eq := A.ready_eq
  ready_pos := A.ready_pos
  finish_pos := A.finish_pos
  finish_lt := A.finish_lt
  ready_lt_start := A.ready_lt_start
  stop_lt_finish := A.stop_lt_finish
  forward := A.forward
  ordered := A.ordered
  rimStartFactor_pos := A.rimStartFactor_pos
  rimStart := A.rimStart
  rimStop := A.rimStop
  grazingStart := A.grazingStart
  grazingStop := A.grazingStop
  dateGap := A.dateGap
  dateInside := A.dateInside
  bumpInside := A.bumpInside
  bumpApart := A.bumpApart
  constant_pos := A.constant_pos
  rimFactor := A.rimFactor
  width := A.width
  depth := A.depth
  sine := A.sine

/-- Choose the smallest tolerance among the first `N+1` reciprocal tests
that hold at resolution `N`. -/
private theorem rimSchedule_diagonal {G : ℝ → ℕ → Prop}
    (h : ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, G ε N) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N in atTop, G (ε N) N := by
  classical
  let tolerance (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
  have hPos (k : ℕ) : 0 < tolerance k := inv_pos.mpr (by positivity)
  let index (N : ℕ) := Nat.findGreatest (fun k => G (tolerance k) N) N
  have hValid (k : ℕ) : ∀ᶠ N in atTop, G (tolerance k) N := h (tolerance k) (hPos k)
  have hIndex : Tendsto index atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop k, hValid k] with N hKN hN
    exact Nat.le_findGreatest (P := fun j => G (tolerance j) N) hKN hN
  have hDen : Tendsto (fun N => (index N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp hIndex)
  refine ⟨fun N => tolerance (index N),fun N => hPos (index N),tendsto_inv_atTop_zero.comp hDen,?_⟩
  filter_upwards [hValid 0] with N hN
  exact Nat.findGreatest_spec (P := fun k => G (tolerance k) N) (Nat.zero_le N) hN

theorem pilotRimScheduled (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ M ≥ (1:ℝ), ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∃ ε : ℕ → ℝ,
    (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {O : Fin 6 → ℝ} {hO : ∀ i, 0 ≤ O i} {L t₀ : ℝ}
      (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C) (T : PilotPlan w P N L C),
    T.design = stationPilotDesign D O hO C →
    T.h₀ = pilotChosenPulse → 0 < T.ready → ∀ r : Record,
    (∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
      (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
      ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
        ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    (∀ i : Fin 6, i.val < 2 → ∀ θ : P.box, rim S T i (T.arms i r) θ (ε N)) ∧
    (let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
       ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) := by
  obtain ⟨δ,hδ,hCombined⟩ := pilotRimCombined_rimX w hF hLift hRadius hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨M,hM,U,hU,hCombined⟩ := hCombined B hSize V I hI J D κ hκ
  refine ⟨M,hM,U,hU,?_⟩
  intro C hC
  obtain ⟨ε,hε,hLimit,hEventually⟩ := rimSchedule_diagonal (hCombined C hC)
  refine ⟨ε,hε,hLimit,?_⟩
  apply hEventually.mono
  intro N hN O hO L t₀ A T hDesign hPulse hReady r hSites
  have hRimX := congrArg Design.rimX hDesign
  exact hN (rimScheduleBase A) T hRimX hPulse hReady r hSites

end QG.Scalar.Measurements.Stations
