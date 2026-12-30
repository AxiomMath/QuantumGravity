import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFar
import QG.Scalar.Measurements.Stations.Waves.StationWaveSharpTests

/-! The single excluded frequency test after paying for the time
derivative and all very large indices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}

open Records

/-- The remaining price in the spatial frequency s.  The one power of k
is the cost of moving the physical time derivative to the cutoff and dial. -/
def FlightFrameTimeSpatial (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (T : ℝ) (ψ : ℝ → ℝ)
    (W : Param → FrameOp) (j : ℕ) : Prop :=
  ∀ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ M ≥ (0:ℝ), ∃ S ≥ (2:ℝ),
    ∀ s ≥ S, ∀ ε > (0:ℝ), ∃ η > (0:ℝ),
    ∀ θ ∈ closedBall center B.r, ∀ k : ℤ,
    (0 ≤ k ∨ |dialCenteredFreq T k| < δ*(1+s^2)) →
    ∀ a : Space3, ‖a‖ = 1 →
    ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
    let y := amplitudePoint hz.1
    ∀ w u : Label, Annular (amplitude c.hbar w) → Annular (amplitude c.hbar u) →
    ‖amplitudePoint (amplitude_valid c.quantum w) - W θ y‖ ≤ η →
    ‖amplitudePoint (amplitude_valid c.quantum u) - W θ (Complex.I • y)‖ ≤ η →
    xNorm 17 (energyData c w) ≤ D*(1+s^2)^18 →
    xNorm 17 (energyData c u) ≤ D*(1+s^2)^18 →
    ∀ r ∈ Icc 0 (2*b), ∀ i : Axis, ∀ v : Angle,
      ‖flightFrameTimeMoment e (B.z θ) (fun p => Q (θ,p)) T ψ k w u r i v.val‖ ≤
        (1+|(k:ℝ)|) * (M*(s⁻¹)^j + ε)

private theorem timeSpatial_price {s K M : ℝ} (hs : 2 ≤ s) (hK : 1 ≤ K)
    (hM : 0 ≤ M) {d : ℕ} (hd : 0 < d) (hk : K ≤ (1+s^2)^d) :
    K * (M * (s⁻¹)^(32*d)) ≤ (2^15 * 2^(d*16) * M)/(1+s^2+(K-1))^15 := by
  have hs₀ : 0 < s := by linarith only [hs]
  have h1 : 1 ≤ s^2 := one_le_pow₀ (one_le_two.trans hs)
  have hR : 0 < 1+s^2+(K-1) := by linarith only [h1,hK]
  have hR' : 1+s^2+(K-1) ≤ 2*(1+s^2)^d := by
    have h : 1+s^2 ≤ (1+s^2)^d := (pow_one _).symm.le.trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) hd)
    linarith only [h,hk]
  have hpow : (1+s^2)^(d*16) ≤ 2^(d*16) * s^(32*d) := by
    have h := pow_le_pow_left₀ (by positivity) (show 1+s^2 ≤ 2*s^2 by linarith only [h1]) (d*16)
    rwa [mul_pow,← pow_mul,show 2*(d*16) = 32*d by ring] at h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1+s^2)^d * (M*(s⁻¹)^(32*d)) * (2*(1+s^2)^d)^15 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity))
        (pow_le_pow_left₀ hR.le hR' _) (by positivity) (by positivity)
    _ = 2^15 * ((1+s^2)^(d*16) / s^(32*d)) * M := by
      rw [pow_mul,div_eq_mul_inv,inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 hpow) (by positivity)) hM

theorem flight_frame_time_sharp (A : StationOpticalPair B (2*b) ε cap O Q)
    (F : EinsteinFlow c) (hτ : 0 < τ) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo 0 T) :
    ∃ j : ℕ, ∀ {V : In} {n m : ℕ} {I : Set (Time)}
      {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
      {G : Component → Component → Fin (n+1) → Time → Symbol},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    FlightFrameTimeSpatial B Q T ψ (fun θ => W θ 0) j →
    ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∃ H : ℝ, ∀ θ ∈ closedBall center B.r,
      StationWaveSharpTests e (B.z θ) (fun t => Q (θ,t)) (2*b) T ψ
        (pilotGrazingLogOp (p (θ,0))) ((pilotGrazingCorrections g θ).map fun f => f 0) M δ H := by
  obtain ⟨d,hd,labels⟩ := flight_frame_time_far A F hτ hLift hRadius hT hψ hsupp
  refine ⟨32*d,?_⟩
  intro V n m I p g G h W spatial
  obtain ⟨C,hC,D,hD,test⟩ := labels h
  obtain ⟨δ,hδ,M,hM,S,hS,near⟩ := spatial (D 17) (hD 17)
  let R := 2^15 * 2^(d*16) * M
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,flow⟩,_⟩ := h
  refine ⟨max C R,hC.trans (le_max_left ..),δ,hδ,2*(1+S^2)^d,?_⟩
  intro θ hθ k s hs a ha hk big z hz hn support H y
  have undo (v : amplitudeSpace) : W θ 0 v = H v :=
    ((flow θ hθ).1 0 (by rw [abs_zero]; positivity)).2.1 v
  let K := 1+|(k:ℝ)|
  have hK : 1 ≤ K := le_add_of_nonneg_right (abs_nonneg _)
  have hK₀ := zero_lt_one.trans_le hK
  refine .of_forall fun r hr ε hε => ?_
  have ht := test θ hθ hs ha hz.1 hn support 17
  by_cases far : (1+s^2)^d ≤ K
  · obtain ⟨w,u,_,_,hw,hu,_,_,price⟩ := ht ε hε
    rw [undo] at hw hu
    refine ⟨w,u,hw,hu,fun i v => ?_⟩
    exact (price k far r (Ioo_subset_Icc_self hr) i v).trans
      (le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (le_max_left ..)
        (by positivity)) hε.le)
  have hs' : S ≤ s := by
    by_contra! lt
    have hs₀ : 0 ≤ s := (by norm_num : (0:ℝ) ≤ 2).trans hs
    have h : 1+s^2 ≤ (1+s^2)^d :=
      (pow_one _).symm.le.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) hd)
    have bound := pow_le_pow_left₀ (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hs₀ lt.le 2) (1:ℝ)) d
    unfold K at far
    linarith only [h,bound,far,big]
  obtain ⟨η,hη,price⟩ := near s hs' (ε/K) (div_pos hε hK₀)
  obtain ⟨w,u,aw,au,hw,hu,xw,xu,_⟩ := ht _ (lt_min hε hη)
  have eq := price θ hθ k hk a ha z hz hn support w u aw au
    (hw.trans (min_le_right ..)) (hu.trans (min_le_right ..)) xw xu r (Ioo_subset_Icc_self hr)
  rw [undo] at hw hu
  refine ⟨w,u,hw.trans (min_le_left ..),hu.trans (min_le_left ..),?_⟩
  intro i v
  refine (eq i v).trans ?_
  change K * _ ≤ _
  rw [mul_add,mul_div_cancel₀ _ hK₀.ne']
  have price' := timeSpatial_price hs hK hM hd (le_of_not_ge far)
  simp only [K,add_sub_cancel_left] at price'
  exact add_le_add_left (price'.trans
    (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))) _

end QG.Scalar.Fields
