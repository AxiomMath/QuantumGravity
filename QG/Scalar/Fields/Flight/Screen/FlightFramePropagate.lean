import QG.Scalar.Fields.Flight.Screen.FlightFrameEvolve
import QG.Scalar.Fields.Flight.Screen.FlightFrameProductRate
import QG.Scalar.Fields.Flight.Screen.FlightFrameDerivative
import QG.Scalar.Fields.Flight.Screen.FlightFrameStart
import QG.Scalar.Fields.Flight.Columns.FlightFramePacket
import QG.Scalar.Fields.Flight.Screen.FlightFrameTruncate

/-! The energy comparison for the full uncut inverse at one date. The
short signed hierarchy is only differentiated in the unweighted norm.
Neither the cutoff nor the chosen background changes with the phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

theorem flight_frame_propagate {c : Constants} (F : EinsteinFlow c)
    {x : Realized c} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    {d A δ : ℝ} (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d)
    (hτ : 0 < τ) (hStrip : 4*τ < F.time/δ) {R M : ℝ} (hR : 1 ≤ R) (hM : 1 ≤ M)
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ J ≥ (1:ℝ), ∀ {θ : Param}, θ ∈ B.V ∩ {θ : Param | 0 < θ.1} →
    let z := energyData c (B.z θ)
    SmoothEnergy z → xNorm 6 z ≤ δ → (∀ s, |s| ≤ τ → xNorm 6 (F.flow z s) ≤ δ) →
    ∀ {D t l D₀ : ℝ}, D < τ → |t| < D → 16 ≤ l →
    ∀ (Y : ℝ → FrameOp) (p : List (ℝ → Factor)) (U : ℝ → Tangent)
      (m w : ℝ → amplitudeSpace),
    let q := fun s => p.map (fun f => f s)
    let P := fun s => flightFrameInverse (Y s) (q s)
    let u := fun s => frameRep (m s).val
    (∀ s, |s| < D → FlightFrameLogAt B θ s D₀ (Y s) ∧
      FlightFrameAt b R (Y s) (q s) (U s) ∧ (∀ f ∈ p, DifferentiableAt ℝ (fun r => (f r).1) s ∧
        DifferentiableAt ℝ (fun r => (f r).2) s) ∧
      HasDerivAt m (w s) s) →
    ∀ {Z : Amp}, SmoothEnergy Z → ∀ g : Component → 𝓢(Space3, ℂ),
    (∀ᵐ k ∂volume, u 0 k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (g a) k)) →
    (∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖Z k a - faceFlatComplexFourier (g a) k‖)^2) ≤
      (M*(l⁻¹)^16)^2) →
    ∀ {y v : Space3}, 1/2 ≤ ‖v‖ → ‖v‖ ≤ 2 → FlightFrameSeries n S l y v (u t) →
    ∀ {a : ℂ}, ‖a‖ = 1 →
    let f := flightFrameSeed c (U 0) l (a • Z)
    (∀ s ∈ uIcc 0 t, ∃ G : amplitudeSpace,
      ‖Complex.I • w s - G‖ ≤ M*(l⁻¹)^10 ∧
      normAmp (flightFrameVelocity c l (P s) (deriv P s) a (m s) G -
        vectorField (F.gradient.linearization (F.flow z s)
          (flightFrameSeed c (U s) l (a • u s)))) ≤ M*(l⁻¹)^8) →
    Amplitude (toEnergy c ((U t).inverse (a • u t))) ∧
      normAmp (F.tangent z f t - toEnergy c ((U t).inverse (a • u t))) ≤ J*(l⁻¹)^8 := by
  obtain ⟨C,_,hInit⟩ := flight_frame_start c B.spans.1 hR hM 14
  obtain ⟨H,hH,hSeries⟩ := flight_frame_packet B.spans.1 n S hS
  obtain ⟨K,_,hFinal⟩ := flight_frame_truncate c B.spans.1 hR hH
  let L := max M (max C K)
  have hML : M ≤ L := le_max_left ..
  have hCL : C ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hKL : K ≤ L := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨J,hJ,hEvolve⟩ := flight_frame_evolve F (b := b) W hδ hτ hStrip hR (hM.trans hML) 8
  refine ⟨J,hJ,?_⟩
  intro θ hθ z hz hb hFlow D t l D₀ hD ht hl Y p U m w q P u hPath Z hZ g hu₀ hErr
    y v hv hv' hPacket a ha f hRate
  have hl₁ := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hi := inv_nonneg.mpr (zero_le_one.trans hl₁)
  have hZero : |(0:ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg _).trans_lt ht)
  have hT₀ := (hPath 0 hZero).2.1
  have hT := (hPath t ht).2.1
  have hDiff := flight_frame_derivative B F.base hLift hRadius hθ hD
    (Y := Y) (D := D₀) (fun s hs => (hPath s hs).1)
  obtain ⟨hm₀,_⟩ := flight_frame_rep (m 0)
  have hInit' := hInit hl₁ hT₀.1 hT₀.2.1 hZ hm₀ g hu₀ hErr ha
  obtain ⟨_,_,_,_,hMass,hPlus,hPlus',hMinus,hSmall⟩ := hSeries hl hv hv' hPacket
  obtain ⟨_,_,_,hu,hCut,_⟩ := hFinal hl₁ hT.1 hT.2.1 hPacket.1 hMass hPlus hPlus' hMinus hSmall ha
  have hf : SmoothEnergy f := ((flight_frame_plane c hl₁).1
    (mapValid (U 0).continuous.2 (amplitude_smul a (X_zero_iff.mp (hZ 0))))).1
  refine ⟨hu,hEvolve hz hb hFlow hf hD.le ht hl₁ Y (deriv P) q U m w ?_ a ha
    (hInit'.trans (mul_le_mul_of_nonneg_right hCL (pow_nonneg hi _))) ?_ hu
    (hCut.trans (mul_le_mul_of_nonneg_right hKL (pow_nonneg hi _)))⟩
  · intro s hs
    obtain ⟨_,hU,hp,hm⟩ := hPath s hs
    exact ⟨hU,flight_frame_product_rate (hDiff s hs) p hp,hm⟩
  intro s hs
  obtain ⟨G,hG,hG'⟩ := hRate s hs
  exact ⟨G,hG.trans (mul_le_mul_of_nonneg_right hML (pow_nonneg hi _)),
    hG'.trans (mul_le_mul_of_nonneg_right hML (pow_nonneg hi _))⟩

end QG.Scalar.Fields
