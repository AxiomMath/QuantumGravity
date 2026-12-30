import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeBounds
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellAssembly

/-! The normalized cosine coefficient mass on the finite physical cover. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Fields
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

/-- The absolute cosine mass is summable on each cell triple. Summing over
the cover costs at most three logarithmic powers, one for each cell index. -/
theorem slow_cube_mass {N : ℕ} (C : WickVertexCubeFamily N) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {k : ℕ}, 2 ≤ r k → ∀ (I : Finset (WickVertexShellCell N)),
      (∀ v ∈ I, ∃ x ∈ v.region, x ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k)) →
      ∀ z : WickVertexShellIndex I → (Fin 9 → ℕ) → ℂ,
        (∀ t n, ‖z t n‖ ≤ A / (r k)^4 * ∏ j, relativeEntry_wickShellCosineWeight (n j)) →
        (∀ t, Summable fun n => ‖z t n‖) ∧
          (∑ t, ∑' n, ‖z t n‖) ≤ D * (1 + Real.log (r k))^3 / (r k)^4 := by
  let w (n : Fin 9 → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  let P := ∑' n, w n
  let K : ℝ := 200 * Fintype.card {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}
  let Z : ℝ := (Fintype.card (Fin 3 → Option Bool) : ℝ) * Fintype.card (Fin 3 → Component)
  have hP : 0 ≤ P := tsum_nonneg fun n => Finset.prod_nonneg fun j _ => by
    unfold relativeEntry_wickShellCosineWeight
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨K^3 * Z * A * P, by positivity, ?_⟩
  intro k hk I hI z hz
  let b := 1 + Real.log (r k)
  let m := A / (r k)^4
  have hr := radialDyad_pos k
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hMajor : Summable (fun n => m * w n) :=
    (relativeEntry_wickShellCosineProduct_summable 9).mul_left m
  have hSummable (t : WickVertexShellIndex I) : Summable (fun n => ‖z t n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hz t) hMajor
  have hMass (t : WickVertexShellIndex I) : (∑' n, ‖z t n‖) ≤ m * P :=
    ((hSummable t).tsum_le_tsum (hz t) hMajor).trans_eq tsum_mul_left
  have hCover : (I.card : ℝ) ≤ K * b :=
    (slow_cube_cover_card C hk I hI).trans_eq (by dsimp only [K, b]; ring)
  have hIndex : (Fintype.card (WickVertexShellIndex I) : ℝ) = (I.card : ℝ)^3 * Z := by
    unfold WickVertexShellIndex Z
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_mul, Nat.cast_pow]
  refine ⟨hSummable, ?_⟩
  calc
    _ ≤ ∑ _ : WickVertexShellIndex I, m * P := Finset.sum_le_sum (fun t _ => hMass t)
    _ = ((I.card : ℝ)^3 * Z) * (m * P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hIndex]
    _ ≤ ((K * b)^3 * Z) * (m * P) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hCover 3) hZ)
        (mul_nonneg hm hP)
    _ = _ := by
      change _ = (K^3 * Z * A * P) * b^3 / (r k)^4
      dsimp only [m]
      ring

end QG.Scalar.Integration.RegisteredSplitting
