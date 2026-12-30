import QG.Scalar.Fields.Flight.Grazing.FlightFrameTrial
import QG.Scalar.Fields.Flight.Grazing.FlightFramePredicted
import QG.Scalar.Fields.Flight.Screen.FlightFrameScales
import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule

/-! The signed frozen generator test supplies the trials on the four scheduled grazing arms. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped SchwartzMap Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Phase" => Space3 × Space3

/-- The frozen generator bound for the two momentum signs on a common physical frame. -/
def PilotGrazingFrozenTest {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    (F : EinsteinFlow c) (J : SeedPilotAnnulus B) (ρ : ℝ)
    (n : ℕ) (S : ℕ × ℕ → ℝ) : Prop :=
  ∃ L : ℕ, ∃ W ≥ (1:ℝ),
  ∀ D ≥ (0:ℝ), ∀ R ≥ (1:ℝ), ∀ E ≥ (1:ℝ), ∀ d > (0:ℝ),
  ∀ T₀ : ℕ → ℝ, (∀ j, 0 ≤ T₀ j) →
  ∃ c' > (0:ℝ), ∃ (order : ℕ → ℕ) (T : ℕ → ℝ), (∀ j, 0 ≤ T j) ∧
  ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop, ∀ {θ : Param} {t : ℝ} {y p : Space3} {m : Amp},
    θ ∈ closedBall center B.r → t ∈ Icc 0 J.T → ‖y‖ ∈ Icc J.lo J.hi →
    1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → FlightFrameSeries n S l y p m →
    ∀ β ∈ closedBall θ ρ, ∀ Y : ℝ → FrameOp,
      (∀ s, |s| < τ/2 → FlightFrameLogAt B β s D (Y s)) →
      ∃ q : List (ℝ → Factor), q.length ≤ L ∧
        (∀ g ∈ q, FlightFrameShift b W (g t) ∧
          DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
          ‖deriv (fun s => (g s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g s).2) t‖ ≤ W) ∧
        let a := fun s => q.map (fun g => g s)
        let P := fun s => flightFrameInverse (Y s) (a s)
        DifferentiableAt ℝ P t → ‖P t‖ ≤ E → ‖deriv P t‖ ≤ E →
        ∀ U : Tangent, FlightFrameAt b R (Y t) (a t) U →
        ∀ (k : Space3) (u : Amp), (k = p ∧ u = m) ∨ (k = -p ∧ u = realMate m) →
        1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 → FlightFrameSeries n S l y k u →
        ∀ (hu : Amplitude u) (A : Phase → ℂ),
        (∀ z ∈ ball (0:Phase) d, A z =
          (ScalarModel.Stations.coneFrequency (B.D β).g t (y+z.1) (k+z.2) : ℂ)) →
        PilotGrazingSymbolBounds l c' 0 0 order (T₀+T) A →
        ∃ G : Component → Component → Phase → ℂ,
          (∀ i j, PilotGrazingSymbolBounds l c' 0 0 order (T₀+T) (G i j)) ∧
          ∀ w, FlightFrameSymbol n S l y k A G (amplitudePoint hu) w →
            normAmp (flightFrameVelocity c l (P t) (deriv P t) 1 (amplitudePoint hu) w -
              vectorField (F.gradient.linearization (F.flow (energyData c (seedLabel c χ β)) t)
                (flightFrameSeed c U l u))) ≤ M

/-- The frozen test yields the physical trial at every scheduled date. -/
theorem pilotGrazingFrameTrial {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.small ≤ F.size → e.time ≤ F.time →
    e.radius ≤ F.base.radius → e.lift = F.base.lift →
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    ∀ {C : ℝ} (_V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C)
      {I : Band}, I.B ≤ 7*b/8 → ∀ J : SeedPilotAnnulus B,
    ∀ (κ : Fin 6 → ℝ), (∀ i, 1 ≤ κ i) →
    ∀ {R W H : ℝ}, 1 ≤ R → 1 ≤ W → 1 ≤ H →
    ∃ A ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ ξ > (0:ℝ), ∀ {D V' R' M : ℝ}, 0 ≤ D → ∀ L : ℕ,
      1 ≤ V' → 1 ≤ R' → 0 ≤ M → ∀ (n : ℕ) (S : ℕ × ℕ → ℝ), (∀ j, 0 ≤ S j) →
    PilotGrazingFrozenTest F J ρ n S →
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ θ ∈ closedBall center B.r,
      let K := κ i * ScalarModel.Stations.frequency N i
      let l := Real.sqrt K
      let z := energyData c (seedLabel c χ θ)
      ∀ {T : Tangent} {Z : Amp} {lam₀ : ℝ}, FlightFrameAxis c T N l R W H ε lam₀ Z →
      FlightFrameAxis c T N l R W H ε lam₀ (Complex.I • Z) →
      let f := flightFrameSeed c T l Z
      let g := flightFrameSeed c T l (Complex.I • Z)
      |(pairAmp (toAmp c f) (toAmp c g)).im - 1| ≤ ε →
      ∀ t₀ ∈ Ioc 0 J.T,
      PilotGrazingForcedPath F z N b t₀ R A f (F.tangent z f) 0 ∧
      ∀ t ∈ Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i),
        t ∈ Ioo 0 t₀ ∧
        ∀ {y p : Space3}, ‖y‖ ∈ Ioo J.lo J.hi → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
        ∀ {Y : FrameOp} {q : List (Factor)} {U : Tangent},
        FlightFrameLogAt B θ t D Y → q.length ≤ L → (∀ d ∈ q, FlightFrameShift b V' d) →
        FlightFrameAt b R' Y q U →
        ∀ {m : Amp}, FlightFrameSeries n S l y p m →
        normAmp (F.tangent z f t - toEnergy c (U.inverse m)) ≤ M*(l⁻¹)^8 →
        normAmp (F.tangent z g t - toEnergy c (U.inverse (Complex.I • m))) ≤ M*(l⁻¹)^8 →
        FlightGrazingTrial F B τ A ρ ε ξ θ t y p K f := by
  obtain ⟨cap,hcap,trial⟩ := flight_frame_trial F hτ
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hFlow hSmall hTime hRadius hLift hCap ρ hIn C V I hI J
    κ hκ R W H hR hW hH
  obtain ⟨A,hA,hTrial⟩ := trial B hFlow hSmall hTime hCap hIn κ hκ hR hW hH
  obtain ⟨hPath,hTest⟩ := hTrial A le_rfl
  refine ⟨A,hA,?_⟩
  intro ε hε ξ hξ D V' R' M hD L hV' hR' hM n S hS hFrozen
  obtain ⟨L₀,W₀,hW₀,hFrozen⟩ := hFrozen
  obtain ⟨D₀,hD₀,R₀,hR₀,E,hE,d,hd,T₀,hT₀,hPredict⟩ :=
    flight_frame_predicted F B hτ hFlow hSmall hTime hRadius hLift hIn V hI J L₀ hW₀
  obtain ⟨c',hc',order,T,hT,M₀,hM₀,hBound⟩ :=
    hFrozen D₀ hD₀ R₀ hR₀ E hE d hd T₀ hT₀
  have hPrediction := hPredict hc' order T hT n S hS M₀ hM₀ (ξ/2) (half_pos hξ)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hPrediction.and hBound)
  have hLarge : ∀ᶠ N : ℕ in atTop, a ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  filter_upwards [hPath,hTest ε hε ξ hξ hD L hV' hR' hM n S hS,
    flight_frame_scales κ hκ hM,hLarge] with N hNPath hNTest hNScale hNLarge
  intro i hi θ hθ K l z T Z lam₀ hf hg f g hPair t₀ ht₀
  obtain ⟨_,hNle,_,hSquare,_⟩ := hNScale i hi
  have heq : l^2 = K := hSquare
  obtain ⟨hPrediction,hBound⟩ := ha l (hNLarge.trans hNle)
  have hAnnulus : J.T < τ/2 := J.cap.trans_le (min_le_right _ _)
  have ht₀τ : t₀ ≤ τ := (ht₀.2.trans_lt (hAnnulus.trans (half_lt_self hτ))).le
  refine ⟨hNPath i hi θ hθ hf t₀ ht₀τ,?_⟩
  intro t ht
  have hi₀ : (2 : ℝ) ≤ i.val := by exact_mod_cast hi
  have hi₁ : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  have hδ : 0 < t₀/32 := div_pos ht₀.1 (by norm_num)
  have hStart : 0 < pilotChosenGrazingStart t₀ i := by
    unfold pilotChosenGrazingStart
    exact mul_pos (by linarith only [hi₀]) hδ
  have hStop : pilotChosenGrazingStop t₀ i < t₀ := by
    have hFactor : 4 * (i.val : ℝ) - 7 ≤ 13 := by linarith only [hi₁]
    have hBound := mul_le_mul_of_nonneg_right hFactor hδ.le
    dsimp [pilotChosenGrazingStop, pilotChosenGrazingStart]
    linarith only [hBound,ht₀.1]
  have htInside : t ∈ Ioo 0 t₀ := ⟨hStart.trans_le ht.1,ht.2.trans_lt hStop⟩
  refine ⟨htInside,?_⟩
  intro y p hy hp₀ hp₁ Y q U hY hq hShift hU m hm hFirst hSecond
  have htJ : t ∈ Icc 0 J.T := ⟨htInside.1.le,htInside.2.le.trans ht₀.2⟩
  have htτ : |t| < τ/2 := by
    rw [abs_of_nonneg htJ.1]
    exact htJ.2.trans_lt hAnnulus
  have hy₀ : y ≠ 0 := by
    intro h
    simpa [h] using J.posRadius.trans hy.1
  have hyJ : ‖y‖ ∈ Icc J.lo J.hi := Ioo_subset_Icc_self hy
  have hPrincipal :=
    hPrediction hθ htJ hyJ hp₀ hp₁ hm (hBound hθ htJ hyJ hp₀ hp₁ hm)
  rw [heq] at hPrincipal
  exact hNTest i hi θ hθ hf hg hPair (Δ := τ) le_rfl htτ hy₀ hp₀ hp₁
    hY hq hShift hU hm hFirst hSecond hPrincipal

end QG.Scalar.Measurements.Stations
