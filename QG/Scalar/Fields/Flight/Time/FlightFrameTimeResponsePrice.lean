import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSourcePrice
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLoadRecover
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeReadValue
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetEntry

/-! Recover an arbitrary real gradient reading on a packet by the
cut pairing with the explicit response of the stationary system.
One neighborhood of the origin works for every requested order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameTimeResponse (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) (l : ℝ) (V : In) (i : Config) (a : Axis) (g : FourierLp) : amplitudeSpace :=
  flightFrameTimeCharge V l (flightFrameTimeResidual c z H m l (flightFrameTimeForce i a g))

omit [NormedSpace ℝ E] in
theorem flight_frame_time_gradient_continuous (B : StationaryEnergy c)
    {y : E → Amp} (hy : ∀ t ∈ K, inBall B.radius (y t))
    (hc : ContinuousOn (coordinates 2 ∘ y) K) (i : Config) (a : Axis) :
    ContinuousOn (fun t => flightFrameTimeGradient B i (y t) a) K := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ B.w) (Metric.ball 0 B.radius) :=
    fun q hq => ((B.graph_analytic q hq).contDiffAt (n := ∞) |>.fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  have hg : ContinuousOn (fun t => flightFrameTimeGraph B i (y t)) K := by
    cases i with
    | inl i => exact continuousOn_const
    | inr i =>
      exact continuousOn_const.clm_comp (hd.continuousOn.comp hc fun t ht =>
        reading_coordinates_ball B (hy t ht))
  exact continuousOn_const.clm_comp (continuousOn_const.clm_comp hg)

theorem flight_frame_time_response_price (B : StationaryEnergy c) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I K : Set E} {y : E → Amp}, IsOpen I → IsCompact K → K ⊆ I →
    (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
    (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
    let H := fun t => baseDensityValues c (y t) (B.lift (y t))
    let z := fun t => flightFrameBase c (y t) (B.lift (y t))
    (∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3)) →
    (∀ i j, FlightFrameSeparable I (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j)) →
    ∀ (n : ℕ) (i : Config) (a : Axis) {g : E → ℝ → (Slots) → FourierLp},
    FlightFramePacket K g →
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
    (∀ j, FlightFrameMoment l p N (u j) L) →
    let b := Real.sqrt c.hbar / Real.sqrt 2
    let w := flightFrameTimeResponse c (z t) (H t) (5*n+4) l V i a (g t l u)
    ∀ v, AmpCore c v →
      |(⟪g t l u,flightFrameTimeGradient B i (y t) a (coordinates 2 v)⟫_ℂ).re +
        c.hbar / b * l * (⟪ampLp (toAmp c v),flightFrameTimeCut c l w⟫_ℂ).im| ≤
        C * L * (xNorm 2 v + normAmp (toAmp c v)) * (l⁻¹)^n := by
  obtain ⟨r₀,hr₀,D,hD,load⟩ := flight_frame_time_load_recover B hU hV
  filter_upwards [flight_frame_jet_entries (E := E) B,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr₀ B.positive))] with r entry hr
  intro I K y hI hK hKI hy hc H z hH hN n i a g hg
  have hsmall := lt_min_iff.mp hr
  have ball (t) (ht : t ∈ K) : inBall B.radius (y t) :=
    ⟨(hy t (hKI ht)).1 2,(hy t (hKI ht)).2.trans_lt hsmall.2⟩
  obtain ⟨G,hG⟩ := hK.exists_bound_of_continuousOn
    (flight_frame_time_gradient_continuous B ball ((hc 2).continuousOn.mono hKI) i a)
  obtain ⟨A,hA,read⟩ := flight_frame_time_read_value B (le_max_right G 0)
  obtain ⟨hCoeff,hFourier⟩ := entry hI hy hc
  obtain ⟨J,hJ,hLow⟩ := hFourier hK hKI
  obtain ⟨P,hP,jet⟩ := flight_frame_time_jet_price c hU hV hJ
  have hz (t) (_ : t ∈ I) (x) : ∃ R : DensityRates, z t x = ((H t x).coords,R.entry) :=
    ⟨baseDensityRates c (y t) (B.lift (y t)) x,rfl⟩
  obtain ⟨N,C,hC,source⟩ := flight_frame_time_source_price hI hK hKI hH hz hCoeff hN
    (m := 5*n+4) (n := 3*n) (by omega) i a hg
  have hC₀ := zero_le_one.trans hC
  have hP₀ := zero_le_one.trans hP
  have hD₀ := zero_le_one.trans hD
  refine ⟨N,A * (D * (P * C)),by positivity,?_⟩
  intro t ht l hl p hp hq u L hL hu b w
  let R := flightFrameTimeForce i a (g t l u)
  let v := flightFrameTimeTrial c (z t) (H t) (5*n+4) l R
  have hCL := mul_nonneg hC₀ hL
  have hl₀ : 0 < l := by linarith
  obtain ⟨hSize,hBand,hX,hReal,hTail,hAux⟩ := source t ht hl p hp hq hL hu
  obtain ⟨δ,hδ,hδ₁,M,hM,hMδ,low,price⟩ := jet hl hCL (3*n) (z t) v i a
    (g t l u + flightFrameJ (g t l u)) (hLow t ht) hX hReal hTail hAux
  have hsc (j) : flightFrameBandCut l (((b/l:ℝ) • v) j) = ((b/l:ℝ) • v) j := by
    rw [Pi.smul_apply,(flightFrameBandCut l).map_smul_of_tower (b/l),hBand]
  have coeff (j k : Index) : Measurable (flightFrameJetEntry c (z t) j k) ∧
      ∃ B : ℝ, ∀ x, ‖flightFrameJetEntry c (z t) j k x‖ ≤ B := by
    obtain ⟨W,_,hW⟩ := (hCoeff j k).multiplier hI hK hKI
    exact ⟨(hW t ht).1.continuous.measurable,W,fun x =>
      (Complex.norm_real _).symm.trans_le ((hW t ht).2.2.1 x)⟩
  have htest := load (ball t ht) (hy t (hKI ht)).1
    ((hy t (hKI ht)).2.trans hsmall.1.le) coeff hl ((mul_nonneg hM hδ.le).trans hMδ)
    hδ hδ₁ hM hMδ ((b/l:ℝ) • v) hsc i a (g t l u + flightFrameJ (g t l u))
    (b*l) ((l^2:ℝ) • w) low price
  have hSize' := hSize.trans (le_mul_of_one_le_left hCL
    (one_le_mul_of_one_le_of_one_le hD hP))
  rw [mul_assoc D P] at hSize'
  have hread := read i a (y t) ((hG t ht).trans (le_max_left ..)) hl
    ((norm_nonneg _).trans hSize') n (g t l u) w hSize'
  intro q hq₀
  rw [mul_assoc A _ L,mul_assoc D _ L,mul_assoc P C L]
  refine hread ?_ q hq₀
  intro f hf
  have htest' := htest f hf
  rw [← mul_assoc D] at htest'
  exact htest'

end QG.Scalar.Fields
