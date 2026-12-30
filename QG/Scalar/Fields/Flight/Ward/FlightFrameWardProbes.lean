import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFieldRate
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFamily

/-! Joint excluded tests of the complete physical jet in the optical chart.
The small seed is selected before the order of decay. The tolerance
and the excluded frequency region work for all smooth test families. -/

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
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}

open Records

local notation "Place" => Param × ℝ × Space3


private theorem ward_threshold {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∃ R > (1:ℝ), ∀ (k : ℤ) (s : ℝ),
      (0 ≤ k ∨ 1+|(k:ℝ)| > R*(1+s^2) ∨ R*(1+|(k:ℝ)|) < 1+s^2) →
        FlightFrameWardIndex δ T k s := by
  let A := 2 * Real.pi / T
  have hA : 0 < A := by unfold A; positivity
  let R := 1 + max 1 (max (2/(δ*A)) (A/δ))
  have hR : 1 < R := by
    unfold R
    exact lt_add_of_pos_right 1 (zero_lt_one.trans_le (le_max_left ..))
  have hHi : 2/(δ*A) ≤ R :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_add_of_nonneg_left zero_le_one))
  have hLo : A/δ ≤ R :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨R,hR,?_⟩
  intro k s off
  by_contra h
  simp only [FlightFrameWardIndex, not_or, not_le, not_lt] at h
  obtain ⟨hk,near,far⟩ := h
  have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have big : 1 ≤ |(k:ℝ)| := by
    rw [abs_of_nonpos (hk'.trans (by norm_num))]
    linarith only [hk']
  have freq : |dialCenteredFreq T k| = A * |(k:ℝ)| := by
    rw [dialCenteredFreq,abs_div,abs_mul,abs_of_pos hT,
      abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    unfold A
    ring
  rw [freq] at near far
  rcases off with h|h|h
  · exact hk.not_ge h
  · apply h.not_ge
    calc
      1+|(k:ℝ)| ≤ 2*|(k:ℝ)| := by linarith only [big]
      _ = 2/(δ*A) * (δ * (A*|(k:ℝ)|)) := by field_simp
      _ ≤ R*(1+s^2) := mul_le_mul hHi far (by positivity) (zero_lt_one.trans hR).le
  · apply h.not_ge
    calc
      1+s^2 ≤ A*|(k:ℝ)| / δ := (le_div_iff₀ hδ).2 (by rwa [mul_comm])
      _ = A/δ * |(k:ℝ)| := by ring
      _ ≤ R*(1+|(k:ℝ)|) := mul_le_mul hLo (le_add_of_nonneg_left zero_le_one)
        (abs_nonneg _) (zero_lt_one.trans hR).le

def FlightFrameWardProbes (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (W : Param → FrameOp)
    (T : ℝ) (j : ℕ) : Prop :=
  ∀ D ≥ (1:ℝ), ∃ R > (1:ℝ), ∃ S ≥ (2:ℝ), ∃ ρ : ℝ → ℝ, (∀ s ≥ S, 0 < ρ s) ∧
    ∀ (i : Option (Index × Index)) (a : Option ScalarModel.Four)
      {Α : Type} {f : Α → ℝ → ℂ}, FlightFrameWardFamily T f →
    ∃ M ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ r ∈ Icc (0:ℝ) (2*b), ∀ v : Angle,
    ∀ s ≥ S, ∀ k : ℤ,
    (0 ≤ k ∨ 1+|(k:ℝ)| > R*(1+s^2) ∨ R*(1+|(k:ℝ)|) < 1+s^2) → ∀ w u : Label,
    FlightFrameWardPacket c (W θ) s (ρ s) D w u →
    ∀ y, ‖∫ t in (0:ℝ)..T,
      let q := flightFrameTimeTrack Q ((θ,r,v.val),t)
      let Y := fun z => (flightFrameWardEntry (faceWardVariation (B.D θ) z) i a q : ℂ)
      f y t * (fourier k (t : AddCircle T) : ℂ) * (Y w + Complex.I * Y u)‖ ≤
        (1+|(k:ℝ)|) * (M * (s⁻¹)^j)

theorem flight_frame_ward_probes (F : EinsteinFlow c) (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap₀ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ}
      {b : ℝ} {center : Param} {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O Q},
    StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
    ∀ {T : ℝ}, T ∈ Ioc 0 b → ∀ j : ℕ,
    ∃ m : ℕ, ∀ {I : Set (Time)} {p : Time → Function3} {n : ℕ}
      {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    FlightFrameWardEchoes F V B Q W m →
    FlightFrameWardProbes B Q (fun θ => W θ 0) T j := by
  obtain ⟨cap₀,h₀,test⟩ := flight_frame_ward_field_rate F hτ hFlow hLift hRadius hU hV hVU
  refine ⟨cap₀,h₀,?_⟩
  intro χ hχ b center B ε cap O Q A hCap T hT j
  obtain ⟨m,S,hS,ρ,hρ,all⟩ := test A hCap hT j
  refine ⟨m,?_⟩
  intro I p n g G screen W echo D hD
  obtain ⟨δ,hδ,rate⟩ := all screen echo D hD
  obtain ⟨Q₀,hQ₀,band⟩ := ward_threshold hδ hT.1
  refine ⟨Q₀,hQ₀,S,hS,ρ,fun s hs => (hρ s hs).1,?_⟩
  intro i a Α f hf
  let K := flightFrameTimePlaces (closedBall center B.r) b
  let Mark := Place × ℝ × ℤ × Label × Label
  let Ξ := {z : Mark // z.1 ∈ K ∧ S ≤ z.2.1 ∧ FlightFrameWardIndex δ T z.2.2.1 z.2.1 ∧
    FlightFrameWardPacket c (W z.1.1 0) z.2.1 (ρ z.2.1) D z.2.2.2.1 z.2.2.2.2}
  let q (x : Ξ) := x.val.1
  let s (x : Ξ) := x.val.2.1
  let k (x : Ξ) := x.val.2.2.1
  let w (x : Ξ) := x.val.2.2.2.1
  let u (x : Ξ) := x.val.2.2.2.2
  have hs (x : Ξ) : S ≤ s x := x.property.2.1
  have hRate := rate q s k w u (fun x => x.property.1) hs
    (fun x => x.property.2.2.1) (fun x => x.property.2.2.2) i a
  obtain ⟨M,hM,est⟩ := hRate.family hT.1
    (fun x => zero_lt_one.trans_le (one_le_two.trans (hS.trans (hs x)))) hf
  refine ⟨M,hM,?_⟩
  intro θ hθ r hr v l hl t ht z p₀ hP y
  let x : Ξ := ⟨((θ,r,v.val),l,t,z,p₀),⟨hθ,hr,v.property⟩,hl,band t l ht,hP⟩
  let Y (w : Label) (u : ℝ) :=
    (flightFrameWardEntry (faceWardVariation (B.D θ) w) i a
      (flightFrameTimeTrack Q ((θ,r,v.val),u)) : ℂ)
  let R (u : ℝ) := (fourier t (u : AddCircle T) : ℂ) * (Y z u + Complex.I * Y p₀ u)
  let d := 1+|(t:ℝ)|
  have hd : 0 < d := by unfold d; positivity
  have bnd : ‖∫ u in (0:ℝ)..T, f y u * ((d:ℂ)⁻¹ * R u)‖ ≤ M * (l⁻¹)^j := est x y
  have eq : (∫ u in (0:ℝ)..T, f y u * R u) =
      (d:ℂ) * ∫ u in (0:ℝ)..T, f y u * ((d:ℂ)⁻¹ * R u) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  simp only [mul_assoc]
  change ‖∫ u in (0:ℝ)..T, f y u * R u‖ ≤ _
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
  exact mul_le_mul_of_nonneg_left bnd hd.le

end QG.Scalar.Fields
