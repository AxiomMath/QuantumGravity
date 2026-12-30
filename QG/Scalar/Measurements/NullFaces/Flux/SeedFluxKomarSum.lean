import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarRead
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularParseval

/-! Scalar Parseval for the Komar rim pairing of the two signed Green moves. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint ModeIndex angular movePoints readScalar readTensor)
open QG.Canonical.Null (Bondi completeIn polarGauge)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false

private theorem seedFluxKomar_scalar_hasSum (f g : Space3 → ℝ)
    (hf : ∀ n : Angle, ContinuousAt f n.val) (hg : ∀ n : Angle, ContinuousAt g n.val) :
    HasSum (fun j : ModeIndex =>
      if j.type = .scalar then readScalar modes j f * readScalar modes j g else 0)
      (∫ n : Angle, f n.val * g n.val ∂solid) := by
  let T : Space3 → Mat3 := fun _ => 0
  have hT (i j : Axis) : Continuous (fun n : Angle => T n.val i j) := continuous_const
  have hFiber (n : Angle) : FocusingTensorFiber n (T n.val) := by
    simp [T, FocusingTensorFiber, Matrix.IsSymm]
  have hSum := stationFluxAngularRead_hasSum f g T T
    (continuous_iff_continuousAt.mpr fun n => (hf n).comp continuous_subtype_val.continuousAt)
    (continuous_iff_continuousAt.mpr fun n => (hg n).comp continuous_subtype_val.continuousAt)
    hT hT hFiber hFiber
  simp only [T, dot3, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hSum
  refine hSum.congr_fun fun j => ?_
  by_cases hj : j.type = .scalar <;> simp [stationFluxAngularRead, hj, readTensor, dot3]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The scalar rim series of the two signed Green moves sums to the
solid-angle pairing with the two Komar readbacks, divided by γ. -/
theorem SeedDiamondRawInputs.signedGreen_komarRim_hasSum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju → Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      completeIn D Jv → Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
      let u := movePoints D.g D.field (Au-Ru) ξ
      let v := movePoints D.g D.field (Av-Rv) η
      polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
      Bondi D u.1 → Bondi D v.1 →
      let a : QuotientPoint := (0,D.rim)
      let X := P.polarLieCoordinate ξ
      let Y := P.polarLieCoordinate η
      let α (n : Space3) := (X (a,n)).1.1
      let β (n : Space3) := (X (a,n)).1.2
      let α₁ (j : ModeIndex) := seedPolarLieAlpha modes j X a
      let β₁ (j : ModeIndex) := seedPolarLieBeta modes j X a
      let α₂ (j : ModeIndex) := seedPolarLieAlpha modes j Y a
      let β₂ (j : ModeIndex) := seedPolarLieBeta modes j Y a
      HasSum (fun j : ModeIndex =>
        if j.type = .scalar then seedFluxRimWeight D (angular j) * (β₁ j * α₂ j - α₁ j * β₂ j)
        else 0)
        ((∫ n : Angle, α n.val * seedFluxKomarReadA D v n.val +
          β n.val * seedFluxKomarReadB D v Y n.val ∂solid) / c.gamma) := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hJv hRv hAv ξ η u v hGaugeU hGaugeV hBondiU hBondiV
    a X Y α β α₁ β₁ α₂ β₂
  have ha : a ∈ D.patch :=
    (P.signedGreen_rimGauge hχ hz hJu hRu hAu hGaugeU hBondiU).self_of_nhds.1
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1
    (fun n => hGaugeU.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1) n
  have hCut (n : Space3) : ContinuousAt (fun y : Space3 => (a,y)) n :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hα (n : Angle) : ContinuousAt α n.val :=
    (hX n).fst.fst.continuousAt.comp (hCut n.val)
  have hβ (n : Angle) : ContinuousAt β n.val :=
    (hX n).fst.snd.continuousAt.comp (hCut n.val)
  obtain ⟨hCont, hRead⟩ := P.signedGreen_komarRead hχ hz hJv hRv hAv hGaugeV hBondiV
  have hA (n : Angle) : ContinuousAt (seedFluxKomarReadA D v) n.val := (hCont n).1
  have hB (n : Angle) : ContinuousAt (seedFluxKomarReadB D v Y) n.val := (hCont n).2
  have hPair := (seedFluxKomar_scalar_hasSum α (seedFluxKomarReadA D v) hα hA).add
    (seedFluxKomar_scalar_hasSum β (seedFluxKomarReadB D v Y) hβ hB)
  have hαA : Integrable (fun n : Angle => α n.val * seedFluxKomarReadA D v n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n => (hα n).mul (hA n)
  have hβB : Integrable (fun n : Angle => β n.val * seedFluxKomarReadB D v Y n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n => (hβ n).mul (hB n)
  rw [← integral_add hαA hβB] at hPair
  refine (hPair.div_const c.gamma).congr_fun fun j => ?_
  by_cases hj : j.type = .scalar
  · simp only [hj, ite_true]
    symm
    change (α₁ j * readScalar modes j (seedFluxKomarReadA D v) +
      β₁ j * readScalar modes j (seedFluxKomarReadB D v Y)) / c.gamma =
      seedFluxRimWeight D (angular j) * (β₁ j * α₂ j - α₁ j * β₂ j)
    obtain ⟨hAj,hBj⟩ := hRead modes j
    change readScalar modes j (seedFluxKomarReadA D v) =
      -(c.gamma * seedFluxRimWeight D (angular j)) * β₂ j at hAj
    change readScalar modes j (seedFluxKomarReadB D v Y) =
      (c.gamma * seedFluxRimWeight D (angular j)) * α₂ j at hBj
    rw [hAj,hBj]
    field_simp [(QG.Geometry.gamma_pos c).ne']
    ring
  · simp [hj]

end QG.Scalar.Laboratory
