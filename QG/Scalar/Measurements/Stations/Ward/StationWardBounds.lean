import QG.Scalar.Measurements.Stations.Ward.StationWardCharts
import QG.Scalar.Measurements.Stations.Ward.StationWardTest
import QG.Scalar.Measurements.Stations.Ward.StationWardForm
import QG.Scalar.Measurements.Stations.Ward.StationWardSources
import QG.Scalar.Measurements.Stations.Rays.StationCauchyNorm

/-! Pass the two physical estimates on compact tests to the entire affine density. -/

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

/-- Two estimates on the physical annular readings. The test is compact
inside the ball. The second bound uses its dual norm against all regular
data, allowing arbitrary rim values. Each estimate can use its own move. -/
def StationRankCone.WardTests {u v : QuotientPoint → ℝ} (C : StationRankCone D B θ u v H)
    (N : ℝ) : Prop :=
  ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
    (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
    ∀ f, Annular f → ∀ z : StationCutList b S P, StationCauchyTest true z →
    (∃ X, C.CutRead (toEnergy c f) X ∧ |X.form z| ≤ N * normAmp f * ‖z‖) ∧
    ∀ L ≥ (0:ℝ), (∀ y : StationCutInside C.P.radius_pos true S P,
      |y.val.form z| ≤ L * ‖y‖) →
      ∃ X, C.CutRead f X ∧ |X.form z| ≤ N * normAmp (toEnergy c f) * L

/-- All choices of the incident field give the same value against a
compact test. The direct estimate extends to the completed cut, and
the other estimate extends up to a zero rim. -/
theorem StationRankBox.wardBounds (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    {N : ℝ} (hN : 1 ≤ N) (tests : C.WardTests N)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {f : Amp} (hf : Annular f) :
    (∀ X : StationCutList b S P, C.CutRead f X → ‖X‖ ≤ N * normAmp (toEnergy c f)) ∧
    ∀ X : StationCutList b S P, C.CutRead (toEnergy c f) X →
      ∀ Z : StationCutList b S P, Z ∈ stationCutProduct C.P.radius_pos true S P →
        (∀ i, stationCutRim b (Z i) = 0) → |X.form Z| ≤ N * normAmp f * ‖Z‖ := by
  obtain ⟨G,read,_⟩ := R.wardCharts hθ C hK bound S P ho
  have same (z : StationCutList b S P) (hz : StationCauchyTest true z)
      {g : Amp} {X Y : StationCutList b S P} (hx : C.CutRead g X) (hy : C.CutRead g Y) :
      X.form z = Y.form z := by
    obtain ⟨_,_,value⟩ := read z hz
    exact (value g X hx).trans (value g Y hy).symm
  constructor
  · intro X hx
    have hX : X ∈ stationCutProduct C.P.radius_pos true S P := by
      obtain ⟨_,_,_,_,_,_,_,_,_,Y,rfl,_⟩ := hx
      exact R.cut_mem hθ C S P ho Y
    refine stationCauchyNorm C.P.radius_pos true ⟨X,hX⟩
      (mul_nonneg (zero_le_one.trans hN) (Real.sqrt_nonneg _)) ?_
    intro z hz L hL hl
    obtain ⟨Y,hy,h⟩ := (tests S P ho f hf z hz).2 L hL hl
    exact (congrArg abs (same z hz hx hy)).trans_le h
  · intro X hx Z hZ hrim
    refine stationWardCompact C.P.radius_pos true hZ hrim ?_
    intro z hz
    obtain ⟨Y,hy,h⟩ := (tests S P ho f hf z hz).1
    exact (congrArg abs (same z hz hx hy)).trans_le h

/-- The physical bounds also control smooth affine profiles approaching
the rim. The price is independent of their support and of the list. -/
theorem StationRankBox.wardPrice (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    {N : ℝ} (hN : 1 ≤ N) (tests : C.WardTests N) :
    StationWardPrice c C.cone.length C.U ((1+2*b)*N*Real.sqrt (5*K)) := by
  intro G s hG hs f hf h
  obtain ⟨S,P,ho,Z,hZ,rim,normZ,pair⟩ := R.wardTest hθ C hK bound G s hG hs
  obtain ⟨direct,dual⟩ := R.wardBounds hθ C hK bound hN tests S P ho hf
  obtain ⟨_,Y,hy⟩ := C.cutReads f hf
  obtain ⟨_,W,hw⟩ := C.cutReads _ (stationAnnularEnergy c hf)
  have hb := C.P.radius_pos
  have hN₀ := zero_le_one.trans hN
  have pay {g : Amp} (X : StationCutList b S P) (hx : C.CutRead g X)
      (a : ℝ) (ha : 0 ≤ a)
      (hX : |X.form Z| ≤ (1+2*b) * (N*a) * ‖Z‖) :
      |⟪facePosition C.cone.length h,C.U g⟫_ℝ| ≤
        (1+2*b)*N*Real.sqrt (5*K) * ‖faceEnergy h‖ * a := by
    calc
      _ ≤ |X.form Z| := by
        rw [pair g X hx,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact le_mul_of_one_le_left (abs_nonneg _) one_le_two
      _ ≤ (1+2*b) * (N*a) * (Real.sqrt (5*K) * ‖faceEnergy h‖) :=
        hX.trans (mul_le_mul_of_nonneg_left normZ (by positivity))
      _ = _ := by ring
  constructor
  · apply pay _ (hy S P) _ (Real.sqrt_nonneg _)
    exact (stationWardForm hb (Y.cut S P) Z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (direct _ (hy S P)) (norm_nonneg _)
        (by positivity)) (norm_nonneg _))
  · apply pay _ (hw S P) _ (Real.sqrt_nonneg _)
    have ha : 0 ≤ normAmp f := Real.sqrt_nonneg _
    exact (dual _ (hw S P) Z hZ rim).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (mul_nonneg hN₀ ha) (le_add_of_nonneg_right (by positivity)))
      (norm_nonneg _))

end QG.Scalar.Measurements.Stations
