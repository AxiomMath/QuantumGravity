import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity

/-! Recovering a weighted Fourier norm from the unweighted norms of all
ordered spatial derivatives through the corresponding order. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

@[simp] theorem spatialWord_snoc {n : ℕ} (a : Fin n → Axis) (j : Axis) (y : Amp) :
    spatialWord (Fin.snoc a j) y = spatialWord a (spatialAxis j y) := by
  induction n with
  | zero => simp only [Fin.snoc_zero, spatialWord]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, ← Fin.cons_snoc_eq_snoc_cons, spatialWord_cons, spatialWord_cons,
      ih (Fin.tail a)]

theorem xNorm_zero_eq_normAmp (y : Amp) : xNorm 0 y = normAmp y := by
  have he : xWeight 0 y = y := by
    funext k
    simp [xWeight, weightedAmp]
  rw [xNorm, he]

/-- A common unweighted bound through order `m` controls the `m`-th
weighted norm, including the undifferentiated component. -/
theorem xNorm_bound_of_spatialWord (m : ℕ) {y : Amp} {M : ℝ}
    (h : ∀ n ≤ m, ∀ a : Fin n → Axis, X 0 (spatialWord a y) ∧ normAmp (spatialWord a y) ≤ M) :
    X m y ∧ xNorm m y ≤ 4 ^ m * M := by
  induction m generalizing y with
  | zero => simpa only [spatialWord_zero, xNorm_zero_eq_normAmp, pow_zero, one_mul] using h 0 le_rfl Fin.elim0
  | succ m ih =>
    obtain ⟨hx, hb⟩ := ih (fun n hn a => h n (hn.trans (Nat.le_succ _)) a)
    have hv (j : Axis) : X m (spatialAxis j y) ∧ xNorm m (spatialAxis j y) ≤ 4 ^ m * M := by
      apply ih
      intro n hn a
      simpa only [spatialWord_snoc] using h (n + 1) (Nat.succ_le_succ hn) (Fin.snoc a j)
    obtain ⟨hx', hb'⟩ := higher_X_of_spatial m hx (fun j => (hv j).1)
    refine ⟨hx', hb'.trans ?_⟩
    calc
      _ ≤ 4 ^ m * M + ∑ _ : Axis, 4 ^ m * M :=
        add_le_add hb (Finset.sum_le_sum fun j _ => (hv j).2)
      _ = _ := by
        simp [Axis, pow_succ]
        ring

end QG.Scalar.Geometry.Dirichlet
