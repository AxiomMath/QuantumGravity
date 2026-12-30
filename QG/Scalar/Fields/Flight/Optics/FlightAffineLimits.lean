import QG.Scalar.Fields.Flight.Optics.FlightDualGraph
import QG.Scalar.Fields.Flight.Optics.FlightFlatGraph
import QG.Scalar.Fields.Flight.Optics.FlightLowOrders

/-! It suffices to compare the two physical probe functionals on smooth,
compact lists of finitely many modes. The lower estimate is taken through
the same limits as the upper estimate, with arbitrary annular tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private smoothList_sub from QG.Scalar.Measurements.NullFaces.Flux.PatchProfile
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

/-- Compare the dual norm of the actual affine probe with a reference norm d. -/
def FlightProbeBounds {B : ℝ} (C : ℝ) (T : Amp → FaceAffineL2 B)
    (a : FaceAffineL2 B) (d : ℝ) : Prop :=
  (∀ z, Annular z → |⟪a,T z⟫_ℝ| ≤ C * d * normAmp z) ∧
  ∀ M ≥ (0:ℝ), (∀ z, Annular z → |⟪a,T z⟫_ℝ| ≤ M * normAmp z) → d ≤ C * M

/-- The ordinary and weighted tests need only be supplied on individual
finite smooth lists. Both limits refer to one amplitude on the original
affine interval, including the two exceptional scalar degrees. -/
theorem flight_affine_limits (c : Constants) (I : Band) {B C : ℝ}
    (hb : 0 < B) (hC : 0 ≤ C) (T : Amp → FaceAffineL2 B)
    (hTest : ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 B)),
      Function.support G ⊆ ↑s →
      let a := facePosition hb (faceEnergyDomain_smooth (positive := true) hb hG)
      let g := stationFlatSum c I s G
      FlightProbeBounds C T a (normAmp g) ∧
        FlightProbeBounds C (T ∘ toEnergy c) a (normAmp (toEnergy c g)))
    {F : Profile} (hF : energyDomain true B F) :
    let a := facePosition hb hF
    FlightProbeBounds C T a (halfNorm F) ∧
      FlightProbeBounds C (T ∘ toEnergy c) a
        (Real.sqrt (c.hbar/2 * (energyForm false B F).toReal)) := by
  intro a
  have hF₀ := (flight_low_orders hb hF).1
  obtain ⟨f,hf,hv,hn,he,hLimit⟩ := flight_flat_graph c I hb hF₀
  obtain ⟨G,s,hG,hs,hE⟩ := stationFlat_core_approx hb hF₀
  obtain ⟨h₀,h₁⟩ := hLimit G s hG hs hE
  let y n := stationFlatSum c I (s n) (G n)
  let P n := facePosition hb (faceEnergyDomain_smooth (positive := false) hb (hG n))
  have hP : Tendsto P atTop (𝓝 a) := facePosition_tendsto hb hF₀ _ hE
  have hPair n := hTest (G n) (s n) (hG n) (hs n)
  have hCore n := stationFlat_core c I hb (hG n) (hs n)
  have hu n : ‖ampLp (y n)‖ = normAmp (y n) := ampLp_norm (hCore n).1
  have hw n : ‖ampLp (toEnergy c (y n))‖ = normAmp (toEnergy c (y n)) :=
    ampLp_norm (hCore n).2.1
  have hDiff (m n : ℕ) :
      FlightProbeBounds C T (P m - P n) (dist (ampLp (y m)) (ampLp (y n))) ∧
      FlightProbeBounds C (T ∘ toEnergy c) (P m - P n)
        (dist (ampLp (toEnergy c (y m))) (ampLp (toEnergy c (y n)))) := by
    have hg := smoothList_sub (hG m) (hG n)
    have hs' : Function.support (G m-G n) ⊆ ↑(s m ∪ s n) := by
      rw [Finset.coe_union]
      exact (Function.support_sub _ _).trans (union_subset_union (hs m) (hs n))
    have h := hTest _ _ hg hs'
    have hPos : facePosition hb (faceEnergyDomain_smooth (positive := true) hb hg) =
        P m - P n := MemLp.toLp_sub
      (facePosition_memLp hb (faceEnergyDomain_smooth (positive := false) hb (hG m)))
      (facePosition_memLp hb (faceEnergyDomain_smooth (positive := false) hb (hG n)))
    obtain ⟨_,_,hn',he'⟩ := stationFlat_core c I hb hg hs'
    obtain ⟨hDist,hEnergy⟩ := stationFlat_core_dist c I hb (hG m) (hs m) (hG n) (hs n)
    have hEq := (sq_eq_sq₀ (show 0 ≤ normAmp (toEnergy c
      (stationFlatSum c I (s m ∪ s n) (G m-G n))) from Real.sqrt_nonneg _) dist_nonneg).mp
        (he'.trans hEnergy.symm)
    dsimp only at h
    rw [hPos,hn',← hDist,hEq] at h
    exact h
  have hHalf : ‖ampLp f‖ = halfNorm F := (ampLp_norm hf).trans hn
  have hWeight : ‖ampLp (toEnergy c f)‖ =
      Real.sqrt (c.hbar/2 * (energyForm false B F).toReal) := by
    rw [ampLp_norm hv,← he,Real.sqrt_sq (show 0 ≤ normAmp (toEnergy c f) from Real.sqrt_nonneg _)]
  rw [← hHalf,← hWeight]
  constructor
  · exact flight_dual_graph hC hP h₀ T
      (fun n => (hu n).symm ▸ (hPair n).1.1) (fun m n => (hDiff m n).1.1)
      (fun n => (hu n).symm ▸ (hPair n).1.2)
  · exact flight_dual_graph hC hP h₁ (T ∘ toEnergy c)
      (fun n => (hw n).symm ▸ (hPair n).2.1) (fun m n => (hDiff m n).2.1)
      (fun n => (hw n).symm ▸ (hPair n).2.2)

end QG.Scalar.Fields
