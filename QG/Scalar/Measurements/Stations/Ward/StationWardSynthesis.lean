import QG.Scalar.Measurements.Stations.Ward.StationWardBounds
import QG.Scalar.Measurements.Stations.Ward.StationWardInverse
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Rays.StationCauchyRestriction

/-! Physical synthesis on the compact equatorial tests of a marked cone. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Laboratory Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

/-- A single realization on all compact cuts has both energy weights,
the original Ward readings and the canonical skew form. -/
theorem StationRankBox.wardSynthesis (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    {N : ℝ} (hN : 1 ≤ N) (tests : C.WardTests N)
    {cap : ℝ} (A : StationProbeBox B cap) (hH : FlightWardOn (B.D θ) hχ θ τ H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    ∃ u : StationCutList b S P → Amp,
      (∀ z, StationCauchyTest true z →
        Amplitude (u z) ∧ Amplitude (toEnergy c (u z)) ∧ Amplitude (toAmp c (u z)) ∧
        normAmp (toEnergy c (u z)) ≤ ((1+2*b)*N*Real.sqrt (5*K)) * Real.sqrt K * ‖z‖ ∧
        ∀ f, Annular f → ∀ X, C.CutRead f X → X.form z = -2 * (pairAmp f (u z)).im) ∧
      ∀ z, StationCauchyTest true z → ∀ v, StationCauchyTest true v →
        -2 * (pairAmp (u z) (u v)).im = z.form v := by
  let M := ((1+2*b)*N*Real.sqrt (5*K))
  have hb := C.P.radius_pos
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨u,energy,skew⟩ := stationWardSources hH (A.strip θ hθ) (B.strict.2 θ hθ)
    (B.certified θ (B.covers hθ)) (A.control θ hθ) (A.family θ hθ).toStationEquatorFamily
    C.cone.length C.endpoint C.density hM (R.wardPrice hθ C hK bound hN tests)
  obtain ⟨G,read,form⟩ := R.wardCharts hθ C hK bound S P ho
  refine ⟨u ∘ G,?_,?_⟩
  · intro z hz
    obtain ⟨hG,size,identity⟩ := read z hz
    obtain ⟨hu,he,price,pair⟩ := energy _ hG
    have eq (f : Amp) (hf : Annular f) (X : StationCutList b S P) (hx : C.CutRead f X) :
        X.form z = -2 * (pairAmp f (u (G z))).im := by
      rw [identity f X hx,pair f hf]
    refine ⟨hu,he,?_,(price.trans (mul_le_mul_of_nonneg_left size hM)).trans_eq
      (mul_assoc M (Real.sqrt K) ‖z‖).symm,eq⟩
    apply stationWardInverse c hu (M := 2*b*N*‖z‖) (by positivity)
    intro f hf
    obtain ⟨_,Y,hy⟩ := C.cutReads f hf
    have sizeX := (R.wardBounds hθ C hK bound hN tests S P ho hf).1 _ (hy S P)
    calc
      _ ≤ |(Y.cut S P).form z| := by
        rw [eq f hf _ (hy S P), abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact le_mul_of_one_le_left (abs_nonneg _) one_le_two
      _ ≤ 2*b * (N*normAmp (toEnergy c f)) * ‖z‖ :=
        (stationWardForm hb _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left sizeX (by positivity)) (norm_nonneg _))
      _ = _ := by ring
  · intro z hz v hv
    obtain ⟨hG,_⟩ := read z hz
    obtain ⟨hF,_⟩ := read v hv
    simp only [Function.comp_apply,neg_mul,form z hz v hv,skew _ hG _ hF]

/-- On a smaller cone it suffices to identify the position and momentum
of one actual response. The constants precede the angular truncation. -/
theorem StationRankBox.wardWeights (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    {N : ℝ} (hN : 1 ≤ N) (tests : C.WardTests N)
    {cap : ℝ} (A : StationProbeBox B cap) (hH : FlightWardOn (B.D θ) hχ θ τ H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {d : ℝ} {read : Amp → StationCutList d S P → Prop}
    (matchCut : ∀ f, Annular f → ∃ q r : StationCutSlot S P → ℝ → ℝ,
      (∀ i, StationCutRegular b (q i) (r i)) ∧
      C.CutRead f (stationCauchyCut b true q r) ∧ read f (stationCauchyCut d true q r)) :
    let M := max N (((1+2*b)*N*Real.sqrt (5*K)) * Real.sqrt K)
    StationCauchy c true b M read ∧
      StationCauchyWeights c true b (M * max (1+b) (Real.sqrt 5)) read := by
  intro M
  have hM : 1 ≤ M := hN.trans (le_max_left ..)
  obtain ⟨u,hu,skew⟩ := R.wardSynthesis hθ C hK bound hN tests A hH S P ho
  choose! q r reg outer inner using matchCut
  refine stationCauchyOfRestriction c C.P.radius_pos hM q r ?_ u ?_ skew
  · intro f hf
    have size := (R.wardBounds hθ C hK bound hN tests S P ho hf).1 _ (outer f hf)
    exact ⟨reg f hf,size.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.sqrt_nonneg _)),inner f hf⟩
  · intro z hz
    obtain ⟨h,hE,hA,size,pair⟩ := hu z hz
    exact ⟨h,hE,hA,size.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),
      fun f hf => pair f hf _ (outer f hf)⟩

end QG.Scalar.Measurements.Stations
