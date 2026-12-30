import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeJets
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeMass
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeVolume
import QG.Scalar.Integration.SlowRows.RegisteredSlowShellCoefficient

/-! The physical widths pay the shape factor of the laboratory
coefficient. All nine summable cosine factors survive the rescaling. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Fields Boson
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private slow_cube_ring_bounds from QG.Scalar.Integration.SlowRows.RegisteredSlowCubeAnnulus

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_scaled_decay {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 < s) (ρ : Fin 3 → ℝ) (hρ : ∀ j, 0 < ρ j) (h : ∀ j, ρ j ≤ 4 / s)
    (F : (Fin 9 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ F) {A : ℝ} (hA : 0 ≤ A)
    (hD : ∀ j ≤ 18, ∀ x, (∀ l, x l ∈ Icc (0 : ℝ) 1) → ‖iteratedFDeriv ℝ j F x‖ ≤ A) :
    let G := slowShapeFactor ρ • F
    let w := wickVertexCubeWidths (fun j => ρ j * (1 / (N : ℝ)))
    (Continuous G ∧ Summable fun n => ‖relativeEntry_wickShellCubeCoeff G n‖) ∧
    ∀ n, ‖relativeEntry_wickShell_normalizedCoeff w G n‖ ≤
      ((24 : ℝ)^9 * A * 768) / s^4 * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  intro G w
  let W (n : Fin 9 → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hW (n : Fin 9 → ℕ) : 0 ≤ W n := Finset.prod_nonneg fun _ _ => by
    unfold relativeEntry_wickShellCosineWeight
    positivity
  have hS : 0 ≤ slowShapeFactor ρ :=
    div_nonneg (Finset.sum_nonneg fun j _ => (hρ j).le) (Real.sqrt_nonneg _)
  have hG : ContDiff ℝ ∞ G := hf.const_smul (slowShapeFactor ρ)
  have hDG (j : ℕ) (hj : j ≤ 2 * 9) (x : Fin 9 → ℝ) (hx : ∀ l, x l ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ j G x‖ ≤ slowShapeFactor ρ * A := by
    unfold G
    rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg hS]
    exact mul_le_mul_of_nonneg_left (hD j hj x hx) hS
  have hDecay := relativeEntry_wickShell_smoothCubeDecay hG (mul_nonneg hS hA) hDG
  refine ⟨⟨hG.continuous, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDecay
    ((relativeEntry_wickShellCosineProduct_summable 9).mul_left _)⟩, fun n => ?_⟩
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw (j : Fin 9) : 0 < w j := mul_pos (hρ _) (one_div_pos.mpr hN')
  let V := ∏ j, Real.sqrt (w j)
  have hV : 0 ≤ V := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  calc
    _ ≤ ‖relativeEntry_wickShellCubeCoeff G n‖ * V :=
      relativeEntry_wickShell_normalizedCoeff_bound w hw G n
    _ ≤ (24 : ℝ)^9 * (slowShapeFactor ρ * A) * W n * V :=
      mul_le_mul_of_nonneg_right (hDecay n) hV
    _ = (24 : ℝ)^9 * A * (slowShapeFactor ρ * V) * W n := by ring
    _ ≤ (24 : ℝ)^9 * A * (768 / s^4) * W n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (slow_cube_volume hN hs ρ hρ h) (by positivity)) (hW n)
    _ = _ := by unfold W; ring

/-- A single constant controls all admitting cells and all shell indices.
The unnormalized expansion also converges absolutely on each cell. -/
theorem slow_shell_decay {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {k : ℕ}, 2 ≤ r k → ∀ (I : Finset (WickVertexShellCell N)),
      (∀ v ∈ I, ∃ x ∈ v.region, x ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k)) →
      (∀ t : WickVertexShellIndex I, Continuous (slowShellSymbol C c cut k t) ∧
        Summable fun n => ‖relativeEntry_wickShellCubeCoeff (slowShellSymbol C c cut k t) n‖) ∧
      (∀ t : WickVertexShellIndex I, Summable fun n => ‖slowShellCoefficient C c cut k t n‖) ∧
      (∑ t : WickVertexShellIndex I, ∑' n, ‖slowShellCoefficient C c cut k t n‖) ≤
        D * (1 + Real.log (r k))^3 / (r k)^4 := by
  obtain ⟨A, hA, hJets⟩ := slow_cube_jets C c cut
  obtain ⟨D, hD, hMass⟩ := slow_cube_mass C (by positivity : 0 ≤ (24 : ℝ)^9 * A * 768)
  refine ⟨D, hD, ?_⟩
  intro k hk I hI
  have hEach (t : WickVertexShellIndex I) :
      (Continuous (slowShellSymbol C c cut k t) ∧
        Summable fun n => ‖relativeEntry_wickShellCubeCoeff (slowShellSymbol C c cut k t) n‖) ∧
      ∀ n, ‖slowShellCoefficient C c cut k t n‖ ≤ ((24 : ℝ)^9 * A * 768) / (r k)^4 *
        ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    let ρ : Fin 3 → ℝ := fun j => (2 : ℝ)^(t.1 j).val.1
    have hρ (j : Fin 3) : 0 < ρ j := by unfold ρ; positivity
    have h (j : Fin 3) : ρ j ≤ 4 / r k :=
      (slow_cube_ring_bounds C.positive hk _ (hI _ (t.1 j).property)).2
    have hw := slow_shape_parameters (radialDyad_pos k) ρ hρ h
    obtain ⟨hF, hDer⟩ := hJets (fun j => (t.1 j).val.2) t.2.1 t.2.2 _ hw
    exact slow_scaled_decay C.positive (radialDyad_pos k) ρ hρ h _ hF hA hDer
  exact ⟨fun t => (hEach t).1, hMass hk I hI _ (fun t => (hEach t).2)⟩

end QG.Scalar.Integration.RegisteredSplitting
