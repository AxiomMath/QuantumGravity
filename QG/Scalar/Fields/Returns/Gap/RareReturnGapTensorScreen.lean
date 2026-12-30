import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
import QG.Boson.TensorTests.Screen

/-! Project the outgoing legs of the pure-tensor splitting row. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private plane kronecker momentumSquare tensorCoeff sum_plane_mul_plane
  from QG.Boson.TensorTests.Screen

private theorem tensorScreen_plane_abs (k : Space3) (hk : k ≠ 0) (i j : Axis) :
    |plane k i j| ≤ 1 := by
  have h : (plane k i j)^2 ≤ plane k i i := by
    rw [← sum_plane_mul_plane hk i i]
    simpa only [pow_two] using
      (Finset.single_le_sum (s := Finset.univ) (f := fun d : Axis => (plane k i d)^2)
        (fun d _ => sq_nonneg (plane k i d)) (Finset.mem_univ j))
  have hdiag : plane k i i ≤ 1 := by
    change kronecker i i - k i * (k i / momentumSquare k) ≤ 1
    have hnonneg : 0 ≤ k i * (k i / momentumSquare k) := by
      rw [← mul_div_assoc, ← pow_two]
      exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa only [kronecker, ite_true] using (sub_le_self 1 hnonneg)
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, one_pow]; exact h.trans hdiag)

private theorem tensorScreen_coord_bound (i j : Axis) (a : Component) (k : Space3) :
    ‖screenCoordinate (tt i j) k a‖ ≤ 2 := by
  rcases a with ⟨x,y⟩ | a
  · by_cases hk : k = 0
    · simp [tt, screenCoordinate, hk]
    rw [show screenCoordinate (tt i j) k (.inl (x,y)) = (tensorCoeff k i j x y : ℂ) by
      simp [tt, screenCoordinate, hk], Complex.norm_real, Real.norm_eq_abs]
    have h (a b d e : Axis) : |plane k a b * plane k d e| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (tensorScreen_plane_abs k hk a b)).trans
        (tensorScreen_plane_abs k hk d e)
    unfold tensorCoeff
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), div_le_iff₀ (by norm_num)]
    have h₁ := abs_add_le (plane k i x * plane k j y) (plane k j x * plane k i y)
    have h₂ := abs_sub (plane k i x * plane k j y + plane k j x * plane k i y)
      (plane k i j * plane k x y)
    linarith only [h₁, h₂, h i x j y, h j x i y, h i j x y]
  · simp [tt, screenCoordinate]

/-- The two outgoing screens are at their physical momenta. The
incident tensor coordinate is summed against the input wave. -/
def rareReturn_tensorTensorScreened (c : Constants) (i j : Axis) (a b : Component)
    (z : SplitPlane) : ℂ :=
  ∑ α : Axis × Axis, ∑ β : Axis × Axis,
    rareReturn_tensorTensorVertex c ![tt α.1 α.2, tt β.1 β.2, tt i j] z *
      (screenCoordinate (tt α.1 α.2) z.1 a * screenCoordinate (tt β.1 β.2) z.2 b)

theorem rareReturn_tensorTensorScreened_measurable (c : Constants) (i j : Axis) (a b : Component) :
    Measurable (rareReturn_tensorTensorScreened c i j a b) :=
  Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ =>
    (rareReturn_tensorTensorVertex_measurable c ![tt α.1 α.2, tt β.1 β.2, tt i j]).mul
      (((measurable_screenCoordinate (tt α.1 α.2) a).comp measurable_fst).mul
        ((measurable_screenCoordinate (tt β.1 β.2) b).comp measurable_snd))

private theorem tensorScreen_finset_sum {ι : Type*} (k : Space3) (s : Finset ι) (F : ι → Fibre)
    (h : ∀ i ∈ s, Screen k (F i)) : Screen k (∑ i ∈ s, F i) :=
  Finset.sum_induction F (Screen k) (fun _ _ => screen_add) (screen_zero k) h

theorem rareReturn_tensorTensorScreened_left (c : Constants) (i j : Axis) (b : Component)
    (z : SplitPlane) : Screen z.1 (fun a => rareReturn_tensorTensorScreened c i j a b z) := by
  let F (α β : Axis × Axis) : Fibre :=
    (rareReturn_tensorTensorVertex c ![tt α.1 α.2, tt β.1 β.2, tt i j] z *
      screenCoordinate (tt β.1 β.2) z.2 b) • screenCoordinate (tt α.1 α.2) z.1
  have h := tensorScreen_finset_sum z.1 Finset.univ (fun α => ∑ β, F α β) fun α _ =>
    tensorScreen_finset_sum _ Finset.univ (F α) fun β _ =>
      screen_smul _ (screenCoordinate_screen _ _)
  convert h using 1
  funext a
  simp only [rareReturn_tensorTensorScreened, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem rareReturn_tensorTensorScreened_right (c : Constants) (i j : Axis) (a : Component)
    (z : SplitPlane) : Screen z.2 (fun b => rareReturn_tensorTensorScreened c i j a b z) := by
  let F (α β : Axis × Axis) : Fibre :=
    (rareReturn_tensorTensorVertex c ![tt α.1 α.2, tt β.1 β.2, tt i j] z *
      screenCoordinate (tt α.1 α.2) z.1 a) • screenCoordinate (tt β.1 β.2) z.2
  have h := tensorScreen_finset_sum z.2 Finset.univ (fun α => ∑ β, F α β) fun α _ =>
    tensorScreen_finset_sum _ Finset.univ (F α) fun β _ =>
      screen_smul _ (screenCoordinate_screen _ _)
  convert h using 1
  funext b
  simp only [rareReturn_tensorTensorScreened, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem rareReturn_tensorTensorScreened_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) (D : RareGapCut) (n : ℕ) (i j : Axis)
      (a b : Component) (z : SplitPlane), rareReturn_gapShell cut D n z ≠ 0 →
      ‖rareReturn_tensorTensorScreened c i j a b z‖ ≤ C * rareReturn_splitGreatestLeg z /
        Real.sqrt (rareReturn_splitLeastLeg z) := by
  obtain ⟨K, hK, h⟩ := rareReturn_tensorTensorVertex_bound c
  refine ⟨324*K, by positivity, ?_⟩
  intro cut D n i j a b z hz
  let M := K * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z)
  have hM : 0 ≤ M := by
    dsimp [M, rareReturn_splitGreatestLeg]
    positivity
  have hterm (α β : Axis × Axis) :
      ‖rareReturn_tensorTensorVertex c ![tt α.1 α.2, tt β.1 β.2, tt i j] z *
        (screenCoordinate (tt α.1 α.2) z.1 a * screenCoordinate (tt β.1 β.2) z.2 b)‖ ≤ 4*M := by
    simp only [norm_mul]
    have hscreen := mul_le_mul (tensorScreen_coord_bound α.1 α.2 a z.1)
      (tensorScreen_coord_bound β.1 β.2 b z.2) (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
    exact (mul_le_mul (h cut D n _ z hz) hscreen (by positivity) hM).trans_eq (by ring)
  let F (α β : Axis × Axis) :=
    rareReturn_tensorTensorVertex c ![tt α.1 α.2, tt β.1 β.2, tt i j] z *
      (screenCoordinate (tt α.1 α.2) z.1 a * screenCoordinate (tt β.1 β.2) z.2 b)
  calc
    ‖rareReturn_tensorTensorScreened c i j a b z‖ = ‖∑ α, ∑ β, F α β‖ := rfl
    _ ≤ ∑ α, ‖∑ β, F α β‖ := norm_sum_le _ _
    _ ≤ ∑ _α : Axis × Axis, ∑ _β : Axis × Axis, 4*M :=
      Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hterm α β)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Axis, Fintype.card_fin, nsmul_eq_mul]
      dsimp [M]
      ring

end QG.Scalar.Fields
