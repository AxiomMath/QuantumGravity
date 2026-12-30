import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactProjection

/-! The native species blocks preserve the exact scalar central orbit.
This converts its scalar projection error to the full amplitude norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule active r units)

open private basis_scalar basis_tensor pairAmp_zero_inside from QG.Scalar.Geometry.Radial.Mesh.RadialMeshSpecies
open private native_project_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

private theorem regularEnergy_species_mesh_scalar {ι κ : Type} [Fintype ι] [Fintype κ]
    {u : ι → Amp} {v : κ → Amp}
    (U : RadialMeshCoordinates u) (V : RadialMeshCoordinates v)
    (hu : ∀ q k (i : Axis × Axis), u q k (.inl i) = 0) (hv : ∀ q k, v q k sc = 0)
    {z : Amp} (hz : ∀ k (i : Axis × Axis), z k (.inl i) = 0) :
    let C := radialMeshSpeciesCoordinates U V hu hv
    ∀ k i, meshProject C.modes (radialMeshGram C.coordinate) z k (.inl i) = 0 := by
  intro C k a
  let M := radialMeshGram C.coordinate
  have hBasis (i : Fin U.modes.d ⊕ Fin V.modes.d) :
      C.modes.b (finSumFinEquiv i) = Sum.elim U.modes.b V.modes.b i := by
    simp [C, radialMeshSpeciesCoordinates]
  have hOff (i : Fin V.modes.d) (j : Fin U.modes.d) :
      M (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = 0 := by
    simp [M, C, radialMeshGram, radialMeshSpeciesCoordinates, Fintype.sum_sum_type]
  have hTensor (i : Fin V.modes.d) :
      (M.mulVec (fun j => pairAmp (C.modes.b j) z)) (finSumFinEquiv (.inr i)) = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases j with j | j
    · rw [hOff, zero_mul]
    · rw [hBasis, Sum.elim_inr, pairAmp_zero_inside (basis_tensor V hv j) hz, mul_zero]
  change meshProject C.modes M z k (.inl a) = 0
  simp only [meshProject, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases j with j | j
  · rw [hBasis, Sum.elim_inl, basis_scalar U hu, mul_zero]
  · rw [hTensor, zero_mul]

/-- On scalar inputs the full installed native mesh error is exactly the
scalar Lebesgue L² error. The tensor coordinates of both inputs to the
difference vanish almost everywhere by the literal block Gram law. -/
theorem regularEnergyPrepared_native_meshError_scalar (s : Schedule) (j : ℕ)
    {z : Amp} (hz : Amplitude z) (hs : ScalarOnly z) :
    normAmp (nativeRadialPhysicalProject s j z - z) =
      lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume := by
  have hScalar : scalar z =ᵐ[volume] z := by
    filter_upwards [hs] with k hk
    funext i
    rcases i with ⟨i, j⟩ | ⟨⟩
    · exact (hk i j).symm
    · rfl
  have hProject : nativeRadialPhysicalProject s j (scalar z) = nativeRadialPhysicalProject s j z := by
    unfold nativeRadialPhysicalProject meshProject
    simp_rw [realFrame_pair_congr EventuallyEq.rfl hScalar]
  have hBlock (k : Space3) (i : Axis × Axis) :
      nativeRadialPhysicalProject s j z k (.inl i) = 0 := by
    rw [← hProject]
    exact regularEnergy_species_mesh_scalar (nativeRadialMeshScalarCoordinates s j)
      (radialMeshCoordinatesOfContinuous (nativeRadialMeshTTMode (s := s) (j := j))
        nativeRadialMeshTTMode_amplitude nativeRadialMeshTTMode_continuous)
      (fun q k i => by simp [RadialMeshWindows.mode, radialMeshWindowMode, sc])
      nativeRadialMeshTTMode_scalar (fun _ _ => rfl) k i
  let f := nativeRadialPhysicalProject s j z - z
  have hDiff : scalar f =ᵐ[volume] f := by
    filter_upwards [hs] with k hk
    funext i
    rcases i with ⟨i, l⟩ | ⟨⟩
    · change 0 = nativeRadialPhysicalProject s j z k (.inl (i,l)) - z k (.inl (i,l))
      rw [hBlock, show z k (.inl (i,l)) = 0 from hk i l, sub_zero]
    · rfl
  calc
    normAmp f = normAmp (scalar f) := (normAmp_congr hDiff).symm
    _ = _ := normAmp_scalar_eq_lpNorm (amplitude_sub (native_project_amplitude s j z) hz)

/-- The full native mesh approximates the translated central orbit at
the published scalar rate, uniformly over a compact date set and
every active scale ratio. The estimate uses the exact scalar block
on the central orbit. -/
theorem regularEnergyPrepared_native_centre_meshError
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Continuation g J) {I : Set ℝ} (hI : IsCompact I) (s : Schedule)
    {p : ℕ} (hp : p ≤ 27) :
    ∃ C ≥ (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ I, ∀ R, active R j →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        normAmp (nativeRadialPhysicalProject s j z - z) ≤ C / s.band j ^ p := by
  obtain ⟨C, hC, j₀, hError⟩ := continuation_compact_native_projection A hI s hp
  refine ⟨C, hC, j₀, fun j hj t ht R hR a ha => ?_⟩
  intro z
  have hL : 0 < R / r j := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio R j hR).1
  have hz : Amplitude z :=
    amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hs : ScalarOnly z := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (A.lift t).1] with k hk
    intro i j
    simp [z, native, DS.translate, dilate, toAmp, weightedAmp, hk i j]
  rw [regularEnergyPrepared_native_meshError_scalar s j hz hs]
  exact hError j hj t ht R hR a ha

end QG.Scalar.Fields
