import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFlow

/-! Simultaneous cutoff and derivative estimates from the signed
motion. The same constants apply to all unit complex phases. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (N+1) → Time → Symbol}
  {V : In} {U : Out} {θ : Param}

theorem flight_frame_time_compare (hI : IsOpen I)
    (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    (hU : ∀ (u : amplitudeSpace) (i : Component), ⇑(U u i) =ᵐ[volume] fun k => frameRep u.val k i)
    (hVU : ∀ u, V (U u) = u)
    {X : Set Param} (hX : IsCompact X)
    {σ : ℝ} (hXI : X ×ˢ Icc (-σ) σ ⊆ I)
    {y : Param → Amp} {K : ℝ}
    (core : ∀ θ ∈ X, ∀ t, |t| ≤ σ →
      (∃ T, |t| < T ∧ F.TangentInterval K (y θ) T) ∧
      CoreOperator c K (fun v => F.tangent (y θ) v t))
    {m N₀ : ℕ} {C : ℝ}
    (packet : ∀ i, FlightFramePacket (X ×ˢ Icc (-σ) σ) (fun t l u =>
      U (pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p t l u).1 i))
    (motion : ∀ θ ∈ X, ∀ t, |t| ≤ σ →
      ∀ {l : ℝ}, 2 ≤ l → ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
      ∀ {u : Slots} {L : ℝ}, 0 ≤ L → (∀ i, FlightFrameMoment l k N₀ (u i) L) →
      let w := pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p (θ,t) l u
      let d := flightFrameRestore c l w.2 -
        vectorField (F.gradient.linearization (F.flow (y θ) t) (flightFrameRestore c l w.1))
      Amplitude (toAmp c d) ∧ normAmp (toAmp c d) ≤ C*L*(l⁻¹)^m) :
    let a := pilotGrazingCorrections g
    let W := flightFrameTimeUndo p a
    ∃ M : ℕ, ∃ D ≥ (1:ℝ), ∀ θ ∈ X,
      (∀ t, |t| ≤ σ → ‖W θ t‖ ≤ D ∧
        (∀ u, W θ t u = stationWaveUndo (pilotGrazingLogOp (p (θ,t)))
          ((a θ).map fun f => f t) u) ∧
        (∀ u v, (⟪W θ t u,W θ t v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧
          Function.Surjective (W θ t)) ∧
      FlightFrameTimeFlow F χ (y θ) V (W θ) G θ σ D m M := by
  intro a W
  have hS := hX.prod (isCompact_Icc (a := -σ) (b := σ))
  obtain ⟨B,hB,hW⟩ := flight_frame_time_frame hI hp hg hS hXI
  let Y := fun t l u => (pilotGrazingMarchState F χ a V G p t l u).1
  obtain ⟨N₁,R,_,tail⟩ :=
    flight_frame_time_tail c hI hS hXI hU hVU (v := Y) packet m
  let D := max (max B (K*B*‖V‖)) (max R (2*K*C))
  have hBD : B ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hKD : K*B*‖V‖ ≤ D := (le_max_right ..).trans (le_max_left ..)
  have hRD : R ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hCD : 2*K*C ≤ D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨max N₀ N₁,D,hB.trans hBD,?_⟩
  intro θ hθ
  constructor
  · intro t ht
    obtain ⟨h,h'⟩ := hW θ t ⟨hθ,abs_le.mp ht⟩
    exact ⟨h.trans hBD,h'⟩
  intro t ht l hl A
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  have hD := hXI (show (θ,t) ∈ X ×ˢ Icc (-σ) σ from ⟨hθ,abs_le.mp ht⟩)
  obtain ⟨⟨S,hS',hF⟩,hb⟩ := core θ hθ t ht
  obtain ⟨ha,hA⟩ := flight_frame_time_cut c l
  constructor
  · intro v hv
    have hw : ‖W θ t‖ ≤ B := (hW θ t ⟨hθ,abs_le.mp ht⟩).1
    have hf := flight_frame_time_row (V := V) (W := W θ) ha hw hv hb
    unfold flightFrameTimeTest
    rw [StrongDual.norm_extendRCLike]
    refine hf.trans ?_
    have hv₀ : 0 ≤ normAmp (toAmp c v) := (ampLp_norm hv.2) ▸ norm_nonneg _
    calc
      _ = (K*B*‖V‖)*normAmp (toAmp c v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKD hv₀
  intro k hk hk' L hL
  constructor
  · intro u hu
    obtain ⟨_,he⟩ := tail (θ,t) ⟨hθ,abs_le.mp ht⟩ hl k hk hk' hL
      (u := u) (fun i => (hu i).lower (le_max_right ..))
    have heq : Y (θ,t) l u = W θ t (V u) :=
      congrArg Prod.fst ((flight_frame_time_column F χ hI hp hg V G hD).2.2 l u)
    rw [← heq,(hA _).2]
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRD hL)
      (by positivity))
  intro v hv s r T hT hT' z z' hz hu Z H
  subst t
  have hErr (b : ℂ) (hb' : ‖b‖ = 1) :=
    motion θ hθ (T s) ht hl k hk hk' hL (u := b • z s) (fun i => by
      have h := ((hu i).lower (le_max_left N₀ N₁)).smul b
      rwa [hb',one_mul] at h)
  obtain ⟨e,he,hs⟩ := flight_frame_time_transport hF hv hb hS' hT' hl₁ hA
    hI hp hg G hD hz hErr
  refine ⟨e,he.trans ?_,hs⟩
  have hv₀ : 0 ≤ normAmp (toAmp c v) := (ampLp_norm hv.2) ▸ norm_nonneg _
  calc
    _ = (2*K*C) * normAmp (toAmp c v) * L * (l⁻¹)^m := by ring
    _ ≤ _ := by gcongr

end QG.Scalar.Fields
