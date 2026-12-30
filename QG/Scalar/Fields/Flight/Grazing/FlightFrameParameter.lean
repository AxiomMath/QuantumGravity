import QG.Scalar.Fields.Flight.Grazing.FlightFrameSign
import QG.Scalar.Fields.Flight.Grazing.FlightFrameReverse
import QG.Scalar.Fields.Flight.Grazing.FlightFrameRecombine
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSpeed

/-! The symplectic inverse is frozen at the predicted parameter.
At nearby parameters the two carrier signs recover its two physical
slots. The velocity error used here may be bounded independently of
frequency. The sharper propagation rate is only needed at the prediction. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

theorem flight_frame_parameter {c : Constants} (F : EinsteinFlow c)
    {x : Realized c} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) (hFlow : e.flow = F.flow) (hSize : e.small ≤ F.size) (hTime : e.time ≤ F.time)
    (hRadius : e.radius ≤ F.base.radius) (hLift : e.lift = F.base.lift)
    {ρ : ℝ} (hIn : cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r,
      Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
    {D W R M : ℝ} (hD : 0 ≤ D) (L : ℕ) (hW : 1 ≤ W) (hR : 1 ≤ R) (hM : 1 ≤ M)
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∀ ξ > (0:ℝ), ∀ᶠ l : ℝ in atTop, ∀ {θ : Param} {t : ℝ} {y p : Space3} {m : Amp},
      θ ∈ closedBall center B.r → t ∈ Icc 0 J.T → ‖y‖ ∈ Icc J.lo J.hi →
      1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → FlightFrameSeries n S l y p m →
      (∀ β ∈ closedBall θ ρ, ∃ (Y : FrameOp) (d : List (Factor)) (T : Tangent) (U : FrameOp),
        FlightFrameLogAt B β t D Y ∧ d.length ≤ L ∧ (∀ g ∈ d, FlightFrameShift b W g) ∧
        FlightFrameAt b R Y d T ∧ ‖U‖ ≤ M ∧
        ∀ (k : Space3) (u : Amp), (k = p ∧ u = m) ∨ (k = -p ∧ u = realMate m) →
        ∀ hu : Amplitude u, ∃ G : amplitudeSpace,
          ‖G - (l^2 * ScalarModel.Stations.coneFrequency (B.D β).g t y k) • amplitudePoint hu‖ ≤ M*l ∧
          normAmp (flightFrameVelocity c l (flightFrameInverse Y d) U 1 (amplitudePoint hu) G -
            vectorField (F.gradient.linearization (F.flow (energyData c (seedLabel c χ β)) t)
              (flightFrameSeed c T l u))) ≤ M) →
      let u := (ball (l^2 • p) (l * Real.sqrt l)).indicator m
      let lam := (B.A θ).ψ (t,‖y‖)^4
      FlightGrazingPrincipal F B ρ ξ θ t y p (l^2) (toEnergy c (ordinaryPacket lam u)) u := by
  let K := cthickening ρ (closedBall center B.r)
  have hK : IsCompact K := (isCompact_closedBall center B.r).cthickening
  obtain ⟨A,_,hSpeed⟩ := flight_frame_speed B hτ V hI F.base hLift
    hRadius J hK hIn
  have hP : M ≤ max M A := le_max_left ..
  obtain ⟨Q,hQ,hSign⟩ := flight_frame_sign F B hτ hFlow hSize hTime hK hIn
    hD L hW hR (hM.trans hP) n S hS
  have hQ₀ := zero_lt_one.trans_le hQ
  intro ξ hξ
  let η := ξ / (2*Q^2)
  have hη : 0 < η := div_pos hξ (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hSign η hη] with l hl hRead
  intro θ t y p m hθ ht hy hp₀ hp₁ hm hPhysical u lam β hβ
  have hl₀ := zero_lt_one.trans_le hl
  have hy₀ := norm_pos_iff.mp (J.posRadius.trans_le hy.1)
  have ht' : |t| ≤ τ/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (J.cap.trans_le (min_le_right ..)).le
  let test (γ : Param) (k : Space3) (a : Amp) : Prop :=
    let lam' := (B.A γ).ψ (t,‖y‖)^4
    let w := toEnergy c (ordinaryPacket lam' a)
    let d := ScalarModel.Stations.coneFrequency (B.D γ).g t y k
    let z := flightGrazingFrozen c (l^2) lam' d 0 a
    X 2 w ∧ Amplitude z ∧
      normAmp (F.gradient.linearization (F.flow (energyData c (seedLabel c χ γ)) t) w - z) ≤ η*l
  have hAt (γ : Param) (hγ : γ ∈ closedBall θ ρ) :
      let lam' := (B.A γ).ψ (t,‖y‖)^4
      (0 < lam' ∧ Real.sqrt lam' ≤ Q ∧ (Real.sqrt lam')⁻¹ ≤ Q ∧ test γ p u) ∧
        test γ (-p) (realMate u) := by
    have hγK := closedBall_subset_cthickening hθ ρ hγ
    obtain ⟨Y,d,T,U,hY,hd,hShift,hT,hU,hTest⟩ := hPhysical γ hγ
    have hSide {k : Space3} {f : Amp}
        (hk : (k = p ∧ f = m) ∨ (k = -p ∧ f = realMate m))
        (hNorm : ‖k‖ = ‖p‖) (hf : FlightFrameSeries n S l y k f) :
        let lam' := (B.A γ).ψ (t,‖y‖)^4
        0 < lam' ∧ Real.sqrt lam' ≤ Q ∧ (Real.sqrt lam')⁻¹ ≤ Q ∧
          test γ k ((ball (l^2 • k) (l * Real.sqrt l)).indicator f) := by
      have hk₀ := hp₀.trans hNorm.ge
      have hk₁ := hNorm.le.trans hp₁
      have hq := (hSpeed hγK ht hy hk₁).1
      obtain ⟨G,hG,hVel⟩ := hTest k f hk hf.1
      exact hRead hγK ht' hy₀ hk₀ hk₁ hY hd hShift hT hf
        (hq.trans (le_max_right ..)) (hU.trans hP)
        (hG.trans (mul_le_mul_of_nonneg_right hP hl₀.le)) (hVel.trans hP)
    obtain ⟨hMirror,hCut⟩ := hm.reverse
    have hPlus := hSide (Or.inl ⟨rfl,rfl⟩) rfl hm
    have hMinus := hSide (Or.inr ⟨rfl,rfl⟩) (norm_neg p) hMirror
    dsimp only at hMinus
    rw [hCut] at hMinus
    exact And.intro hPlus hMinus.2.2.2
  have hθρ : θ ∈ closedBall θ ρ := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hβ))
  obtain ⟨⟨hLam,hs,hi,_⟩,_⟩ := hAt θ hθρ
  obtain ⟨⟨hLam',hs',hi',hPlus⟩,hMinus⟩ := hAt β hβ
  have hβK := closedBall_subset_cthickening hθ ρ hβ
  obtain ⟨_,h₁,h₂⟩ := hSpeed hβK ht hy hp₁
  dsimp only [test] at hPlus hMinus
  rw [h₁] at hPlus
  rw [h₂] at hMinus
  have hDate : t ∈ Ioo (-τ) τ := Icc_subset_Ioo (neg_lt_neg (half_lt_self hτ))
    (half_lt_self hτ) (abs_le.mp ht')
  have hb' := flight_frame_domain F B hFlow hSize hTime β hDate
  rw [hFlow,B.label β (hIn hβK).1] at hb'
  have hJoined := flight_frame_recombine F hb' hLam hLam' hs hi hs' hi'
    (‖p‖ * (B.A β).lightSpeed (t,‖y‖)) (⟪grazingUnitRadius y,p⟫_ℝ * (B.A β).shift (t,‖y‖))
    (l^2) u (mul_nonneg hη.le hl₀.le) (by
      intro f d h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hPlus
      · exact hMinus)
  rw [Real.sqrt_sq hl₀.le]
  exact hJoined.trans_eq (by rw [← mul_assoc,mul_div_cancel₀ ξ (by positivity : 2*Q^2 ≠ 0)])

end QG.Scalar.Fields
