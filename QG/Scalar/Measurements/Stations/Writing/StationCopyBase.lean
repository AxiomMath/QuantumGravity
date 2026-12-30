import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneSpare
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneMatch

/-! Orthogonal copies of the complex one-particle screen. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private stationPlane_basis_countable from QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneMatch

set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem stationCopy_embedding (b : WhiteBasis) (H : Hilbert) :
    Nonempty (H.E →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen) := by
  let _ : CompleteSpace QG.Scalar.Laboratory.dialScreen :=
    (show IsClosed (QG.Scalar.Laboratory.dialScreen : Set RealFrameAmbient) from Fields.screen_closed).completeSpace_coe
  obtain ⟨η, B, _⟩ := exists_hilbertBasis ℂ H.E
  let _ : Countable η := stationPlane_basis_countable B
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat η
  have hValid (n : ℕ) : Amplitude (QG.Boson.frame b n) := ((frame_real b).1 n).1
  let e (n : ℕ) := dialScreenPoint (QG.Boson.frame b n) (hValid n)
  have hWhite : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun m n => by
    change ⟪ampLp (QG.Boson.frame b m), ampLp (QG.Boson.frame b n)⟫_ℂ = _
    exact (ampLp_inner (hValid m) (hValid n)).trans ((frame_real b).2.1 m n)
  exact ⟨(hWhite.comp k hk).orthogonalFamily.linearIsometry.comp B.repr.toLinearIsometry⟩

private theorem stationCopy_coordinates {G F ι : Type} [Fintype ι]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (M : PiLp 2 (fun _ : ι => G) →ₗᵢ[ℂ] F) :
    ∃ E : ι → (G →ₗᵢ[ℂ] F), ∀ i j, i ≠ j → ∀ u v, ⟪E i u, E j v⟫_ℂ = 0 := by
  let inc (i : ι) : G →ₗᵢ[ℂ] PiLp 2 (fun _ : ι => G) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
        (LinearMap.single ℂ (fun _ : ι => G) i)
      norm_map' := PiLp.norm_single 2 (fun _ : ι => G) i }
  refine ⟨fun i => M.comp (inc i), fun i j hij u v => ?_⟩
  change ⟪M (inc i u), M (inc j v)⟫_ℂ = 0
  refine (LinearIsometry.inner_map_map (𝕜 := ℂ) M (inc i u) (inc j v)).trans ?_
  change (∑ l : ι, ⟪PiLp.single 2 (β := fun _ : ι => G) i u l,
    PiLp.single 2 (β := fun _ : ι => G) j v l⟫_ℂ) = 0
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : l = i
  · subst l
    simp only [PiLp.single_apply, ite_eq_right hij, inner_zero_right]
  · simp only [PiLp.single_apply, ite_eq_right h, inner_zero_left]

/-- The physical screen contains mutually orthogonal isometric copies of
itself, one for each member of a finite index type. -/
theorem stationCopyBase (b : WhiteBasis) (ι : Type) [Fintype ι] :
    ∃ E : ι → (QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen),
      ∀ i j, i ≠ j → ∀ u v, ⟪E i u, E j v⟫_ℂ = 0 := by
  let _ : CompleteSpace QG.Scalar.Laboratory.dialScreen :=
    (show IsClosed (QG.Scalar.Laboratory.dialScreen : Set RealFrameAmbient) from Fields.screen_closed).completeSpace_coe
  let _ : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let _ : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let _ : TopologicalSpace.SeparableSpace QG.Scalar.Laboratory.dialScreen :=
    Topology.IsEmbedding.subtypeVal.separableSpace
  let P : Hilbert := { E := PiLp 2 (fun _ : ι => QG.Scalar.Laboratory.dialScreen), separable := inferInstance }
  have hM : Nonempty (PiLp 2 (fun _ : ι => QG.Scalar.Laboratory.dialScreen) →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen) :=
    stationCopy_embedding b P
  obtain ⟨M⟩ := hM
  exact stationCopy_coordinates M

end QG.Scalar.Measurements.Stations
