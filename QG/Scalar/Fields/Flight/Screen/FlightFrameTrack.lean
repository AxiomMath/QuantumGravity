import QG.Scalar.Fields.Flight.Screen.FlightFrameEvolve
import QG.Scalar.Fields.Flight.Screen.FlightFrameStart
import QG.Scalar.Fields.Flight.Screen.FlightFrameProductRate
import QG.Scalar.Fields.Flight.Screen.FlightFrameDerivative

/-! On the signed strip compare directly with the cutoff moving
inverse. This retains arbitrary powers for the recovery of the radial
equations, before using the two ordinary slots. -/

noncomputable section

open Filter Set MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

theorem flight_frame_track {c : Constants} (F : EinsteinFlow c)
    {x : Realized c} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    {d A δ : ℝ} (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d)
    (hτ : 0 < τ) (hStrip : 4*τ < F.time/δ) {R M : ℝ} (hR : 1 ≤ R) (hM : 1 ≤ M)
    (r : ℕ) :
    ∃ J ≥ (1:ℝ), ∀ {θ : Param}, θ ∈ B.V ∩ {θ : Param | 0 < θ.1} →
    let z := energyData c (B.z θ)
    SmoothEnergy z → xNorm 6 z ≤ δ → (∀ s, |s| ≤ τ → xNorm 6 (F.flow z s) ≤ δ) →
    ∀ {D t l D₀ : ℝ}, D < τ → |t| < D → 1 ≤ l →
    ∀ (Y : ℝ → FrameOp) (p : List (ℝ → Factor)) (U : ℝ → Tangent)
      (m w : ℝ → amplitudeSpace),
    let q := fun s => p.map (fun f => f s)
    let P := fun s => flightFrameInverse (Y s) (q s)
    let u := fun s => frameRep (m s).val
    (∀ s, |s| < D → FlightFrameLogAt B θ s D₀ (Y s) ∧
      FlightFrameAt b R (Y s) (q s) (U s) ∧ (∀ f ∈ p, DifferentiableAt ℝ (fun v => (f v).1) s ∧
        DifferentiableAt ℝ (fun v => (f v).2) s) ∧ HasDerivAt m (w s) s) →
    ∀ {Z : Amp}, SmoothEnergy Z → ∀ g : Component → 𝓢(Space3, ℂ),
    (∀ᵐ k ∂volume, u 0 k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (g a) k)) →
    (∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖Z k a - faceFlatComplexFourier (g a) k‖)^2) ≤
      (M*(l⁻¹)^(r+8))^2) →
    (∀ s ∈ uIcc 0 t, ∃ G : amplitudeSpace,
      ‖Complex.I • w s - G‖ ≤ M*(l⁻¹)^(r+2) ∧
      normAmp (flightFrameVelocity c l (P s) (deriv P s) 1 (m s) G -
        vectorField (F.gradient.linearization (F.flow z s)
          (flightFrameSeed c (U s) l (u s)))) ≤ M*(l⁻¹)^r) →
    let f := flightFrameSeed c (U 0) l Z
    let v := F.tangent z f t
    Amplitude v ∧ normAmp (v - flightFrameRestore c l (P t (m t))) ≤ J*(l⁻¹)^r := by
  obtain ⟨C,_,hInit⟩ := flight_frame_start c B.spans.1 hR hM (r+6)
  let L := max M C
  have hML : M ≤ L := le_max_left ..
  have hCL : C ≤ L := le_max_right ..
  obtain ⟨J,hJ,hEvolve⟩ := flight_frame_evolve F (b := b) W hδ hτ hStrip hR (hM.trans hML) r
  refine ⟨J,hJ,?_⟩
  intro θ hθ z hz hb hFlow D t l D₀ hD ht hl Y p U m w q P u hPath Z hZ g hu₀ hErr hRate f v
  have hi := inv_nonneg.mpr (zero_le_one.trans hl)
  have hZero : |(0:ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg _).trans_lt ht)
  have hT₀ := (hPath 0 hZero).2.1
  have hT := (hPath t ht).2.1
  have hDiff := flight_frame_derivative B F.base hLift hRadius hθ hD
    (Y := Y) (D := D₀) (fun s hs => (hPath s hs).1)
  obtain ⟨hm₀,_⟩ := flight_frame_rep (m 0)
  have hInit' := hInit hl hT₀.1 hT₀.2.1 hZ hm₀ g hu₀ hErr (a := 1) norm_one
  simp only [one_smul] at hInit'
  have hf : SmoothEnergy f := ((flight_frame_plane c hl).1
    (Geometry.DifferenceProof.mapValid (U 0).continuous.2 (X_zero_iff.mp (hZ 0)))).1
  have htT : |t| ≤ F.time/δ := by linarith only [ht,hD,hτ,hStrip]
  have hv := ((W.interval hδ hz hb).equation f hf t htT).1
  have hAmp := X_zero_iff.mp ((flight_frame_restore c hl).1 (P t (m t)) 0)
  refine ⟨X_zero_iff.mp (hv 0),hEvolve hz hb hFlow hf hD.le ht hl Y (deriv P) q U m w ?_
    1 norm_one ?_ ?_ hAmp ?_⟩
  · intro s hs
    obtain ⟨_,hU,hp,hm⟩ := hPath s hs
    exact ⟨hU,flight_frame_product_rate (hDiff s hs) p hp,hm⟩
  · simpa only [one_smul] using hInit'.trans (mul_le_mul_of_nonneg_right hCL (pow_nonneg hi _))
  · intro s hs
    obtain ⟨G,hG,hG'⟩ := hRate s hs
    simp only [one_smul]
    exact ⟨G,hG.trans (mul_le_mul_of_nonneg_right hML (pow_nonneg hi _)),
      hG'.trans (mul_le_mul_of_nonneg_right hML (pow_nonneg hi _))⟩
  · obtain ⟨ha,he⟩ := (hT.inverse (zero_le_one.trans hR)).2 1 (m t)
    simp only [one_smul] at ha he ⊢
    have hSame : flightFrameSeed c (U t) l (u t) =ᵐ[volume] flightFrameRestore c l (P t (m t)) := by
      have hRep : frameRep (P t (m t)).val =ᵐ[volume] (U t).inverse (u t) := by
        change frameRep (flightFrameInverse (Y t) (q t) (m t)).val =ᵐ[volume] _
        rw [← he]
        exact frameRep_ampLp ha
      filter_upwards [hRep] with k hk
      by_cases h : k ∈ {x : Space3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ l^4}
      · simp only [flightFrameSeed,flightFrameRestore,toEnergy,weightedAmp,indicator_of_mem h,hk]
      · simp only [flightFrameSeed,flightFrameRestore,toEnergy,weightedAmp,indicator_of_notMem h]
    rw [Geometry.DifferenceProof.normCongr (hSame.sub EventuallyEq.rfl),sub_self]
    have hL := zero_le_one.trans (hM.trans hML)
    rw [normAmp_zero]
    exact mul_nonneg hL (pow_nonneg hi (r+6))

end QG.Scalar.Fields
