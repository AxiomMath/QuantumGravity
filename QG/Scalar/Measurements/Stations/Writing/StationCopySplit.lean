import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent

/-! The Fock split associated to an isometric copy of the one-particle screen. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Records
open QG.Scalar.Laboratory.Enlargement (screenExp)

set_option autoImplicit false
set_option maxHeartbeats 600000

open QG.Scalar.Laboratory (areaEnclosureScreenHilbert faceFock_coherent_total)
open QG.Scalar.Laboratory.Enlargement (screenExp_inner)
open private faceCoherentHilbert faceCoherentVector faceCoherent_total faceSwap_pairTotal
  from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private screenExp_congr from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent

private theorem stationCopy_total {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) : Total (screenExp F) := by
  apply (totalSpan _).mpr
  refine ((totalSpan _).mp (faceFock_coherent_total F)).mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  let x := dialScreenPoint a ha
  exact ⟨x, (screenExp_congr F x ha (frameRep_ampLp ha).symm).symm⟩

theorem stationCopySplit {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    (E : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen) :
    ∃ (K : Hilbert) (J : Split H K H)
      (p : (LinearMap.range E.toLinearMap)ᗮ → K.E),
      Total p ∧ ∀ u v, J.pair (screenExp F u) (p v) =
        screenExp F (E u + (v : QG.Scalar.Laboratory.dialScreen)) := by
  let M := LinearMap.range E.toLinearMap
  let _ : CompleteSpace QG.Scalar.Laboratory.dialScreen := areaEnclosureScreenHilbert.complete
  let hComplete : CompleteSpace M := E.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  let projection : M.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ QG.Scalar.Laboratory.dialScreen _ _ _ M hComplete
  have hSplit (a : QG.Scalar.Laboratory.dialScreen) : ∃ (u : QG.Scalar.Laboratory.dialScreen) (v : Mᗮ), E u + (v : QG.Scalar.Laboratory.dialScreen) = a := by
    obtain ⟨y, hy, hz⟩ := @Submodule.HasOrthogonalProjection.exists_orthogonal
      ℂ QG.Scalar.Laboratory.dialScreen _ _ _ M projection a
    obtain ⟨u, hu⟩ := (LinearMap.mem_range (f := E.toLinearMap)).mp hy
    refine ⟨u, ⟨a - y, hz⟩, ?_⟩
    change E u + (a - y) = a
    rw [show E u = y from hu, add_comm, sub_add_cancel]
  let e (v : Mᗮ) := screenExp F (v : QG.Scalar.Laboratory.dialScreen)
  let K := faceCoherentHilbert e
  let p (v : Mᗮ) : K.E := faceCoherentVector e v
  have hp : Total p := faceCoherent_total e
  obtain ⟨Y, ⟨D⟩⟩ := hasSplit H K
  have hExp := stationCopy_total F
  let left (z : QG.Scalar.Laboratory.dialScreen × Mᗮ) := D.pair (screenExp F z.1) (p z.2)
  let right (z : QG.Scalar.Laboratory.dialScreen × Mᗮ) := screenExp F (E z.1 + (z.2 : QG.Scalar.Laboratory.dialScreen))
  have hLeft : Total left := faceSwap_pairTotal D hExp hp
  have hRight : Total right := by
    apply (totalSpan _).mpr
    refine ((totalSpan _).mp hExp).mono (Submodule.span_mono ?_)
    rintro _ ⟨a,rfl⟩
    obtain ⟨u, v, huv⟩ := hSplit a
    exact ⟨(u,v), congrArg (screenExp F) huv⟩
  have hGram : Matrix.gram ℂ right = Matrix.gram ℂ left := by
    ext a b
    simp only [Matrix.gram_apply, left, right, D.inner]
    change ⟪screenExp F (E a.1 + (a.2 : QG.Scalar.Laboratory.dialScreen)),
        screenExp F (E b.1 + (b.2 : QG.Scalar.Laboratory.dialScreen))⟫_ℂ =
      ⟪screenExp F a.1, screenExp F b.1⟫_ℂ *
        ⟪screenExp F (a.2 : QG.Scalar.Laboratory.dialScreen), screenExp F (b.2 : QG.Scalar.Laboratory.dialScreen)⟫_ℂ
    have h₁ : ⟪E a.1, (b.2 : QG.Scalar.Laboratory.dialScreen)⟫_ℂ = 0 :=
      (M.mem_orthogonal _).mp b.2.property (E a.1) ⟨a.1, rfl⟩
    have h₂ : ⟪(a.2 : QG.Scalar.Laboratory.dialScreen), E b.1⟫_ℂ = 0 :=
      (M.mem_orthogonal' _).mp a.2.property (E b.1) ⟨b.1, rfl⟩
    have hAdd : ⟪E a.1 + (a.2 : QG.Scalar.Laboratory.dialScreen), E b.1 + (b.2 : QG.Scalar.Laboratory.dialScreen)⟫_ℂ =
        ⟪a.1, b.1⟫_ℂ + ⟪(a.2 : QG.Scalar.Laboratory.dialScreen), (b.2 : QG.Scalar.Laboratory.dialScreen)⟫_ℂ := by
      simp only [inner_add_left, inner_add_right, E.inner_map_map, h₁, h₂, add_zero, zero_add]
    calc
      _ = Complex.exp ⟪E a.1 + (a.2 : QG.Scalar.Laboratory.dialScreen), E b.1 + (b.2 : QG.Scalar.Laboratory.dialScreen)⟫_ℂ :=
        screenExp_inner F _ _
      _ = Complex.exp (⟪a.1, b.1⟫_ℂ + ⟪(a.2 : QG.Scalar.Laboratory.dialScreen), (b.2 : QG.Scalar.Laboratory.dialScreen)⟫_ℂ) :=
        congrArg Complex.exp hAdd
      _ = _ := (Complex.exp_add _ _).trans
        (congrArg₂ (· * ·) (screenExp_inner F a.1 b.1).symm
          (screenExp_inner F (a.2 : QG.Scalar.Laboratory.dialScreen) (b.2 : QG.Scalar.Laboratory.dialScreen)).symm)
  obtain ⟨U, hU⟩ := totalEquiv hRight hLeft hGram
  exact ⟨K, transportSplit D U, p, hp, fun u v => (U.symm_apply_eq.mpr (hU (u,v)).symm)⟩

end QG.Scalar.Measurements.Stations
