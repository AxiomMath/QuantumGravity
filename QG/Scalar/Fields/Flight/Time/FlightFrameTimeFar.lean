import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighIndex
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeStrong

/-! Very large time indices on the two physical columns.  The exponent
in the frequency split is fixed before the correction order. -/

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


private theorem timeFar_weight {A D S K X : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : 1 ≤ S) (hK : 1 ≤ K) (hX : 0 ≤ X)
    {j : ℕ} (far : S^(j+1) ≤ K)
    {w u : ℝ} (hw : w ≤ D*S^(j+1)) (hu : u ≤ D*S^(j+1))
    (h : K^16 * X ≤ A * (1+w+u)) :
    X ≤ 2^15*(A*(1+D+D))/(S+(K-1))^15 := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hR : 0 < S+(K-1) := by linarith only [hK,hS]
  have hSK : S ≤ K := (pow_one S).symm.le.trans
    ((pow_le_pow_right₀ hS (by omega : 1 ≤ j+1)).trans far)
  have hw' := hw.trans (mul_le_mul_of_nonneg_left far hD)
  have hu' := hu.trans (mul_le_mul_of_nonneg_left far hD)
  have h' : K^15 * X ≤ A * (1+D+D) := by
    apply le_of_mul_le_mul_left _ hK₀
    rw [← mul_assoc,← pow_succ']
    apply h.trans
    rw [mul_left_comm, mul_comm K, add_mul, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hK hw') hu') hA
  rw [le_div_iff₀ (by positivity),mul_comm X]
  calc
    _ ≤ (2*K)^15 * X := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hR.le (by linarith only [hSK]) _) hX
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h' (by positivity)

theorem flight_frame_time_far (A : StationOpticalPair B (2*b) ε cap O Q)
    (F : EinsteinFlow c) (hτ : 0 < τ) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo 0 T) :
    ∃ d : ℕ, 0 < d ∧ ∀ {V : In} {n m : ℕ} {I : Set (Time)}
      {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
      {G : Component → Component → Fin (n+1) → Time → Symbol},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    ∃ C ≥ (0:ℝ), ∃ D : ℕ → ℝ, (∀ j, 1 ≤ D j) ∧ ∀ θ ∈ closedBall center B.r,
      ∀ {s : ℝ}, 2 ≤ s → ∀ {a : Space3}, ‖a‖ = 1 →
      ∀ {z : Amp} (hz : Amplitude z), normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let y := amplitudePoint hz
      ∀ J : ℕ, ∀ η > (0:ℝ), ∃ w u : Label,
        Annular (amplitude c.hbar w) ∧ Annular (amplitude c.hbar u) ∧
        ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 y‖ ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum u) - W θ 0 (Complex.I • y)‖ ≤ η ∧
        xNorm J (energyData c w) ≤ D J * (1+s^2)^(J+1) ∧
        xNorm J (energyData c u) ≤ D J * (1+s^2)^(J+1) ∧
        ∀ k : ℤ, (1+s^2)^d ≤ 1+|(k:ℝ)| →
        ∀ r ∈ Icc 0 (2*b), ∀ i : Axis, ∀ a : Angle,
          ‖flightFrameTimeMoment e (B.z θ) (fun p => Q (θ,p)) T ψ k w u r i a.val‖ ≤
            C/(1+s^2+|(k:ℝ)|)^15 := by
  obtain ⟨j,L,hL,rapid⟩ := flight_frame_time_high_index A F.base hLift hRadius hT hψ hsupp 16
  refine ⟨j+1,Nat.succ_pos _,?_⟩
  intro V n m I p g G h W
  obtain ⟨D,hD,labels⟩ := h.strong hτ
  have hD₀ : 0 ≤ D j := zero_le_one.trans (hD j)
  refine ⟨2^15*(L*(1+D j+D j)),by positivity,D,hD,?_⟩
  intro θ hθ s hs a ha z hz hn hb y J η hη
  obtain ⟨_,w,hw,tw,bw⟩ := labels θ hθ hs ha hz hn hb y (mem_insert ..)
  obtain ⟨_,u,hu,tu,bu⟩ := labels θ hθ hs ha hz hn hb (Complex.I • y)
    (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨l,ew,eu,cw,cu,dw,du⟩ :=
    ((tw.eventually (ball_mem_nhds _ hη)).and ((tu.eventually (ball_mem_nhds _ hη)).and
      ((bw J).2.and ((bu J).2.and ((bw j).2.and (bu j).2))))).exists
  rw [dist_eq_norm] at ew eu
  refine ⟨w l,u l,hw l,hu l,ew.le,eu.le,cw,cu,?_⟩
  intro k hk r hr i q
  simpa only [add_sub_cancel_left] using timeFar_weight hL hD₀
    (le_add_of_nonneg_right (sq_nonneg s)) (le_add_of_nonneg_right (abs_nonneg (k:ℝ)))
    (norm_nonneg _) hk dw du (rapid θ hθ (w l) (u l) r hr i q k)

end QG.Scalar.Fields
