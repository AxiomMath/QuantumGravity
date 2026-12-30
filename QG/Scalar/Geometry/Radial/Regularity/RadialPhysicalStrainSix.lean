import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedStrainProduct
import QG.Scalar.Geometry.Radial.Mesh.RadialScreenWeakWords

/-! Physical weak derivatives and uniform order-six prices of the
actual projected nonconstant shift strain. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- Each of the physical L² weak derivatives through order six of the
projected nonconstant shift-strain row costs a common constant times
the order-six energy norm of the selected direction. The constant is
uniform in the selected date, output derivative and tensor entry. -/
theorem tangent_screened_strain_physical_orderSix (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (a : Axis),
      let F : Metric3 := fun x => Matrix.of fun i j =>
        partialD ((A.a r.t).1.1 * r.tangentShiftStrain i j) a x
      ∃ hF : ∀ i j, MemLp (fun x => F x i j) 2 volume,
        ∃ U : Axis → Axis → (l : List Axis) → l.length ≤ 6 → PhysicalL2,
          (∀ i j, U i j [] (by decide) = spatialTT.starProjection (spatialTensorL2 F hF) (i,j)) ∧
          (∀ i j l hl, ‖U i j l hl‖ ≤ B * r.weight) ∧
          ∀ i j k l (hl : (k :: l).length ≤ 6) (g : Test),
            ⟪scalarL2 g, U i j (k :: l) hl⟫_ℝ =
              -⟪scalarL2 (testD k g), U i j l (Nat.le_of_succ_le hl)⟫_ℝ := by
  obtain ⟨B, hB, hSpectrum⟩ := tangent_screened_strain_spectrum_priced (A := A) (K := K) hK hC
  refine ⟨B, hB, fun r a => ?_⟩
  obtain ⟨d, Y, hd, hd₁, hD, hCon, hY, hStrain, hPrice⟩ := hSpectrum r
  choose H hS using hStrain
  obtain ⟨hF, hScreen, hProj⟩ :=
    nonconstant_tangent_strain_physical_projection r hd hd₁ hD hCon hY a H (fun i j => (hS i j).1)
  have hEach (i j : Axis) :=
    radial_screen_physical_weakWords (hPrice (tt i j) a).1
  choose hWord hEach using hEach
  let U (i j : Axis) (l : List Axis) (hl : l.length ≤ 6) :=
    realInverseAngular ((hWord i j l hl).toLp _)
  refine ⟨hF, U, fun i j => ?_, fun i j l hl => ?_, fun i j k l hl g => ?_⟩
  · rw [hProj i j]
    rfl
  · exact ((hEach i j).1 l hl).trans (hPrice (tt i j) a).2
  · exact (hEach i j).2 k l hl g

end QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
