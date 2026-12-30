import QG.Scalar.Measurements.Stations.Writing.StationCopySplit

/-! Vacuum and Weyl operators on a specified coherent Fock split. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open QG.Scalar.Laboratory.Enlargement (screenExp screenWeyl)

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {H K : Hilbert} {ħ : ℝ}

open private stationCopy_total from QG.Scalar.Measurements.Stations.Writing.StationCopySplit
open QG.Scalar.Laboratory.Enlargement (screenCoherentWeyl screenCoherentWeyl_apply_exp)
open private faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private screenExp_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent

theorem stationCopyWeyl (F : Fock H ħ)
    (E : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen) (J : Split H K H)
    (p : (LinearMap.range E.toLinearMap)ᗮ → K.E)
    (hp : Total p) (hPair : ∀ u v, J.pair (screenExp F u) (p v) =
      screenExp F (E u + (v : QG.Scalar.Laboratory.dialScreen))) :
    J.pair F.o (p 0) = F.o ∧
      ∀ u, J.left.pull (unitaryOp (screenWeyl F u)) = unitaryOp (screenWeyl F (E u)) := by
  refine ⟨?_, ?_⟩
  · simpa only [screenExp_zero, map_zero, Submodule.coe_zero, add_zero] using hPair 0 0
  · intro u
    apply onTotal (faceSwap_pairTotal J (stationCopy_total F) hp)
    rintro ⟨a,v⟩
    change J.left.pull (unitaryOp (screenWeyl F u)) (J.pair (screenExp F a) (p v)) = _
    rw [J.first]
    let B := pairWith J (p v)
    change B (screenWeyl F u (screenExp F a)) = screenWeyl F (E u) (J.pair (screenExp F a) (p v))
    have hOrth : ⟪E u, (v : QG.Scalar.Laboratory.dialScreen)⟫_ℂ = 0 :=
      ((LinearMap.range E.toLinearMap).mem_orthogonal _).mp v.property (E u) ⟨u, rfl⟩
    have hInner : ⟪E u, E a + (v : QG.Scalar.Laboratory.dialScreen)⟫_ℂ = ⟪u, a⟫_ℂ := by
      calc
        _ = ⟪E u, E a⟫_ℂ + ⟪E u, (v : QG.Scalar.Laboratory.dialScreen)⟫_ℂ := inner_add_right _ _ _
        _ = ⟪u, a⟫_ℂ + 0 := congrArg₂ (· + ·) (E.inner_map_map u a) hOrth
        _ = _ := add_zero _
    have hAdd : E (u + a) + (v : QG.Scalar.Laboratory.dialScreen) = E u + (E a + (v : QG.Scalar.Laboratory.dialScreen)) :=
      (congrArg (fun x : QG.Scalar.Laboratory.dialScreen => x + (v : QG.Scalar.Laboratory.dialScreen)) (map_add E u a)).trans
        (add_assoc _ _ _)
    let α := Complex.exp (-⟪u, a⟫_ℂ)
    have hCoherent : B (screenCoherentWeyl F u (screenExp F a)) =
        screenCoherentWeyl F (E u) (J.pair (screenExp F a) (p v)) := by
      calc
        _ = α • B (screenExp F (u + a)) :=
          (congrArg B (screenCoherentWeyl_apply_exp F u a)).trans (B.map_smul _ _)
        _ = α • screenExp F (E (u + a) + (v : QG.Scalar.Laboratory.dialScreen)) :=
          congrArg (fun z : H.E => α • z) (hPair (u + a) v)
        _ = Complex.exp (-⟪E u, E a + (v : QG.Scalar.Laboratory.dialScreen)⟫_ℂ) •
            screenExp F (E u + (E a + (v : QG.Scalar.Laboratory.dialScreen))) :=
          congrArg₂ (fun (r : ℂ) (z : H.E) => r • z)
            (congrArg (fun z : ℂ => Complex.exp (-z)) hInner.symm) (congrArg (screenExp F) hAdd)
        _ = screenCoherentWeyl F (E u) (screenExp F (E a + (v : QG.Scalar.Laboratory.dialScreen))) :=
          (screenCoherentWeyl_apply_exp F _ _).symm
        _ = _ := congrArg (screenCoherentWeyl F (E u)) (hPair a v).symm
    let c : ℂ := (Real.exp (‖u‖ ^ 2 / 2) : ℝ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hScale : (Real.exp (‖E u‖ ^ 2 / 2) : ℂ) = c :=
      congrArg (fun r : ℝ => (Real.exp (r ^ 2 / 2) : ℂ)) (E.norm_map u)
    apply smul_right_injective H.E hc
    calc
      _ = B (c • screenWeyl F u (screenExp F a)) := (B.map_smul _ _).symm
      _ = (Real.exp (‖E u‖ ^ 2 / 2) : ℂ) •
          screenWeyl F (E u) (J.pair (screenExp F a) (p v)) := hCoherent
      _ = _ := congrArg (fun r : ℂ => r • screenWeyl F (E u) (J.pair (screenExp F a) (p v))) hScale

end QG.Scalar.Measurements.Stations
