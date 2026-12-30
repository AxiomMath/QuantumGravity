import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenPair
import QG.Scalar.Integration.Splitting.RegisteredSplittingHaar

/-! The free-energy-window spectator factor survives the original physical
Haar average and the sign-even and mate-odd projections. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Scattering.RadialRegistration QG.Scalar.Microscopic.BandFockProduct
open private inRegion_act join_motion from QG.Scalar.Integration.LocalTests.RegisteredBandMotion
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {V : Set Space3} {hV : MeasurableSet V} {D : ℝ}

/-- All the tests in the pairing contract transport with the joins. The
scalar is conjugated precisely for the mate motion. -/
private theorem newtonHiddenPair_moved {T : Op completedHilbert}
    (h : NewtonHiddenPair c hV D T)
    (hIso : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) p, R p ∈ V ↔ p ∈ V)
    (M : RadialMotion) {u v w z : (base c).H.E}
    (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
    (hw : InRegion (base c) Vᶜ w) (hz : InRegion (base c) V z) {k l : ℕ}
    (hku : (base c).F.number.P {(k : ℝ)} u = u)
    (hlw : (base c).F.number.P {(l : ℝ)} w = w)
    (hEv : (base c).F.energy.P (Iic D) v = v)
    (hEz : (base c).F.energy.P (Iic D) z = z)
    (hEuv : (base c).F.energy.P (Iic D) (join hV hu hv) = join hV hu hv)
    (hEwz : (base c).F.energy.P (Iic D) (join hV hw hz) = join hV hw hz) :
    ⟪M.act (base c) (join hV hu hv), T (M.act (base c) (join hV hw hz))⟫_ℂ =
      M.scalar ⟪u, w⟫_ℂ * ⟪M.act (base c) v, T (M.act (base c) z)⟫_ℂ := by
  let x := base c
  let m := M.act x
  let E := x.F.energy.P (Iic D)
  let N := x.F.number
  have inside {a : x.H.E} (ha : InRegion x V a) : InRegion x V (m a) :=
    inRegion_act hV hIso M ha
  have outside {a : x.H.E} (ha : InRegion x Vᶜ a) : InRegion x Vᶜ (m a) :=
    inRegion_act hV.compl (fun R p => (hIso R p).not) M ha
  have energy {a : x.H.E} (ha : E a = a) : E (m a) = m a :=
    (M.energy_commute (x := x) measurableSet_Iic a).trans (congrArg m ha)
  have number {a : x.H.E} {n : ℕ} (ha : N.P {(n : ℝ)} a = a) :
      N.P {(n : ℝ)} (m a) = m a :=
    (M.number_commute (x := x) (measurableSet_singleton _) a).trans (congrArg m ha)
  have j₁ := join_motion hV M hu hv (outside hu) (inside hv)
  have j₂ := join_motion hV M hw hz (outside hw) (inside hz)
  have hE₁ := energy hEuv
  have hE₂ := energy hEwz
  change E (M.act x (join hV hu hv)) = M.act x (join hV hu hv) at hE₁
  change E (M.act x (join hV hw hz)) = M.act x (join hV hw hz) at hE₂
  rw [j₁] at hE₁
  rw [j₂] at hE₂
  rw [j₁, j₂]
  calc
    _ = ⟪m u, m w⟫_ℂ * ⟪m v, T (m z)⟫_ℂ :=
      h (outside hu) (inside hv) (outside hw) (inside hz)
        (number hku) (number hlw) (energy hEv) (energy hEz) hE₁ hE₂
    _ = _ := by rw [M.inner_act x u w]

private theorem newtonHiddenPair_conjugate {T U : Op completedHilbert}
    (h : NewtonHiddenPair c hV D T)
    (hIso : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) p, R p ∈ V ↔ p ∈ V)
    (M : RadialMotion)
    (hU : ∀ a b : (base c).H.E, ⟪a, U b⟫_ℂ =
      M.scalar ⟪M.act (base c) a, T (M.act (base c) b)⟫_ℂ) :
    NewtonHiddenPair c hV D U := by
  intro u v w z hu hv hw hz k l hku hlw hEv hEz hEuv hEwz
  have scalar_sq (a : ℂ) : M.scalar (M.scalar a) = a := by
    cases M <;> simp [RadialMotion.scalar]
  rw [hU, hU, newtonHiddenPair_moved h hIso M hu hv hw hz hku hlw hEv hEz hEuv hEwz,
    map_mul, scalar_sq]

private theorem newtonHiddenPair_linear {T U L : Op completedHilbert}
    (hT : NewtonHiddenPair c hV D T) (hU : NewtonHiddenPair c hV D U) (a b : ℂ)
    (hL : ∀ x y : (base c).H.E, ⟪x, L y⟫_ℂ = a * ⟪x, T y⟫_ℂ + b * ⟪x, U y⟫_ℂ) :
    NewtonHiddenPair c hV D L := by
  intro u v w z hu hv hw hz k l hku hlw hEv hEz hEuv hEwz
  rw [hL, hL, hT hu hv hw hz hku hlw hEv hEz hEuv hEwz,
    hU hu hv hw hz hku hlw hEv hEz hEuv hEwz]
  ring

private theorem newtonHiddenPair_rotation {T : Op completedHilbert}
    (h : NewtonHiddenPair c hV D T)
    (hIso : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) p, R p ∈ V ↔ p ∈ V) :
    NewtonHiddenPair c hV D
      (wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation completedSectors)
        (wickVertexDyadic_physicalRotation_continuous completedSectors)
        (wickVertexDyadic_physicalRotation_inv_continuous completedSectors) T) := by
  let S := completedSectors
  let R := wickVertexDyadic_physicalRotation S
  let A := wickVertexDyadic_rotationAverage R (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) T
  have matrix (a b : completedHilbert.E) :
      ⟪a, A b⟫_ℂ = ∫ g : Rotation, ⟪(R g).symm a, T ((R g).symm b)⟫_ℂ ∂rotationHaar := by
    change ⟪a, ∫ g, wickVertexDyadic_rotationOrbit R T b g ∂rotationHaar⟫_ℂ = _
    have hi := (((innerSL ℂ a).restrictScalars ℝ).integral_comp_comm
      (wickVertexDyadic_rotation_integrable R (wickVertexDyadic_physicalRotation_continuous S)
        (wickVertexDyadic_physicalRotation_inv_continuous S) T b)).symm
    change ⟪a, (∫ g, wickVertexDyadic_rotationOrbit R T b g ∂rotationHaar)⟫_ℂ = _ at hi
    rw [hi]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      change ⟪a, R g (T ((R g).symm b))⟫_ℂ = _
      have he := (R g).inner_map_map ((R g).symm a) (T ((R g).symm b))
      rw [(R g).apply_symm_apply] at he
      exact he
  change NewtonHiddenPair c hV D A
  intro u v w z hu hv hw hz k l hku hlw hEv hEz hEuv hEwz
  change completedHilbert.E at u v w z
  let J₁ : completedHilbert.E := join hV hu hv
  let J₂ : completedHilbert.E := join hV hw hz
  change ⟪J₁, A J₂⟫_ℂ = ⟪u, w⟫_ℂ * ⟪v, A z⟫_ℂ
  rw [matrix J₁ J₂, matrix v z, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  let M := RadialMotion.rotate (wickVertexDyadic_restFrame g⁻¹)
    (wickVertexDyadic_restFrame_fixes_time g⁻¹ 1)
  have he (a : completedHilbert.E) : (R g).symm a = M.act (base c) a :=
    wickVertexDyadic_physicalRotation_symm S g a
  dsimp only
  rw [he J₁, he J₂, he v, he z]
  exact newtonHiddenPair_moved h hIso M hu hv hw hz hku hlw hEv hEz hEuv hEwz

/-- The same spectator factor holds after the prescribed physical
rotation average, the scalar sign projection and the mate projection. -/
theorem NewtonHiddenPair.symmetry {T : Op completedHilbert} (h : NewtonHiddenPair c hV D T)
    (hIso : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) p, R p ∈ V ↔ p ∈ V) :
    NewtonHiddenPair c hV D (wickVertexDyadic_physicalSymmetry completedSectors T) := by
  let S := completedSectors
  let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hA : NewtonHiddenPair c hV D A := newtonHiddenPair_rotation h hIso
  have hSign : NewtonHiddenPair c hV D (wickVertexDyadic_signConjugate S A) := by
    apply newtonHiddenPair_conjugate hA hIso .sign
    intro a b
    change completedHilbert.E at a b
    change ⟪a, S.sign (A (S.sign b))⟫_ℂ = ⟪S.sign a, A (S.sign b)⟫_ℂ
    rw [← S.sign.inner_map_map (S.sign a) (A (S.sign b)), S.sign_sq]
  have hB : NewtonHiddenPair c hV D B := by
    apply newtonHiddenPair_linear hA hSign (2⁻¹ : ℂ) (2⁻¹ : ℂ)
    intro a b
    change completedHilbert.E at a b
    change ⟪a, (2⁻¹ : ℂ) • (A b + wickVertexDyadic_signConjugate S A b)⟫_ℂ =
      (2⁻¹ : ℂ) * ⟪a, A b⟫_ℂ + (2⁻¹ : ℂ) * ⟪a, wickVertexDyadic_signConjugate S A b⟫_ℂ
    rw [inner_smul_right, inner_add_right, mul_add]
  have hMate : NewtonHiddenPair c hV D (wickVertexDyadic_mateConjugate S B) := by
    apply newtonHiddenPair_conjugate hB hIso .mate
    intro a b
    change completedHilbert.E at a b
    change ⟪a, S.mate (B (S.mate b))⟫_ℂ = star ⟪S.mate a, B (S.mate b)⟫_ℂ
    have he := S.anti (S.mate a) (B (S.mate b))
    rw [S.mate_sq a] at he
    exact he
  change NewtonHiddenPair c hV D ((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B))
  apply newtonHiddenPair_linear hB hMate (2⁻¹ : ℂ) (-(2⁻¹ : ℂ))
  intro a b
  change completedHilbert.E at a b
  change ⟪a, (2⁻¹ : ℂ) • (B b - wickVertexDyadic_mateConjugate S B b)⟫_ℂ =
    (2⁻¹ : ℂ) * ⟪a, B b⟫_ℂ + (-(2⁻¹ : ℂ)) * ⟪a, wickVertexDyadic_mateConjugate S B b⟫_ℂ
  rw [inner_smul_right, inner_sub_right]
  ring

end QG.Scalar.Fields
