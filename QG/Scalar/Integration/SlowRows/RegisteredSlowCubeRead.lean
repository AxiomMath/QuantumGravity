import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeProfile
import QG.Scalar.Integration.SlowRows.RegisteredSlowShapeRead

/-! Readback of the physical creation coefficient in its owning cubes. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Fields Fields.OccupiedSandwich Boson
open private wickVertexRing_norm from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand
open private wickVertexCubeFamily_cell_subset
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation

set_option autoImplicit false

private theorem slow_templateMomenta_scale {N : ℕ}
    (ρ : Fin 3 → ℝ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (x : Fin 9 → ℝ) :
    (fun j => ρ j • slowTemplateMomenta i x j) =
      wickVertexMomenta (wickVertexCubeChart (fun j => ρ j * (1 / (N : ℝ))) (fun j => (i j).val) x) := by
  funext j
  fin_cases j <;> ext l <;>
    simp [slowTemplateMomenta, wickVertexMomenta, wickVertexCubeChart, PiLp.smul_apply, smul_eq_mul, mul_assoc]

private theorem slow_frame_ofReal_re (P : WickVertexFramePatch) (b : Option Bool)
    (v : Space3) (a : Component) :
    ((wickVertexCubePatchFibre P b v a).re : ℂ) = wickVertexCubePatchFibre P b v a := by
  cases b <;> cases a <;> simp [wickVertexCubePatchFibre]

/-- The symbol on the owning cells is the original physical coefficient
contracted against their rescaled template frame. -/
theorem slow_cube_read {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    {k : ℕ} (hk : cut.first ≤ k) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (a : Spins 3) (q : WickVertexMomenta)
    (hi : Function.Injective (wickVertexMomenta q))
    (h : ∀ j, wickVertexMomenta q j ∈
      wickVertexHalfOpenCube ((2 : ℝ)^d j * (1 / (N : ℝ))) (i j).val) :
    slowCubeSymbol C c cut k d i b a
      (wickVertexCubeUnitCoordinates (fun j => (2 : ℝ)^d j * (1 / (N : ℝ))) (fun j => (i j).val) q) =
        cubicLabCreationRaw c cut k (wickVertexMomenta q) a *
          ∏ j, wickVertexCubePatchFibre (C.patch (i j)) (b j)
            (((2 : ℝ)^d j)⁻¹ • wickVertexMomenta q j) (a j) := by
  let ρ : Fin 3 → ℝ := fun j => (2 : ℝ)^d j
  let w : Fin 3 → ℝ := fun j => ρ j * (1 / (N : ℝ))
  let x := wickVertexCubeUnitCoordinates w (fun j => (i j).val) q
  let p := slowTemplateMomenta i x
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hρ (j : Fin 3) : 0 < ρ j := by dsimp [ρ]; positivity
  have hw (j : Fin 3) : 0 < w j := mul_pos (hρ j) (one_div_pos.mpr hN)
  have hChart : (fun j => ρ j • p j) = wickVertexMomenta q := by
    rw [slow_templateMomenta_scale ρ i x]
    exact congrArg wickVertexMomenta (wickVertexCubeChart_inverse hw (fun j => (i j).val) q)
  have hp (j : Fin 3) : 1 ≤ ‖p j‖ := by
    have hRing := (wickVertexRing_norm (hρ j).le
      (wickVertexCubeFamily_cell_subset C.positive (d j) (i j) (h j))).1
    rw [← hChart] at hRing
    change ρ j ≤ ‖ρ j • p j‖ at hRing
    rw [norm_smul, Real.norm_of_nonneg (hρ j).le] at hRing
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hRing) (hρ j)
  have hShape := slow_shape_read c cut hk a ρ hρ p hp (hChart.symm ▸ hi)
  rw [hChart] at hShape
  change slowShapeFactor ρ • (wickVertexShellFrameMultiplier C i b a x •
    slowShape c cut a (slowShapeParameters (r k) ρ) p) = _
  rw [smul_comm (slowShapeFactor ρ), ← hShape]
  dsimp only [x, w, ρ]
  rw [wickVertexShellFrameMultiplier_physical]
  simp only [Complex.real_smul, Complex.ofReal_prod, slow_frame_ofReal_re]
  exact mul_comm _ _

end QG.Scalar.Integration.RegisteredSplitting
