import QG.Recognition.Readings

/-! From convergence of a common square presentation to uniform convergence on the operator unit ball. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {l : Filter ι}

theorem diagonalGap {T : V →L[ℂ] V} (ht : ‖T‖ ≤ 1) (x y : V) :
    ‖⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have h (v : V) : ‖T v‖ ≤ ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
  have he : ⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ = ⟪x, T (x - y)⟫_ℂ + ⟪x - y, T y⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  rw [he, add_mul, mul_comm ‖y‖]
  exact norm_add_le_of_le
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))

def squareGap (ρ σ : Density V) (n : ℕ) :=
  (‖ρ.vec n‖ + ‖σ.vec n‖) * ‖ρ.vec n - σ.vec n‖

theorem predualGap (ρ σ : Density V) (hs : Summable (squareGap ρ σ)) :
    predual ρ σ ≤ ∑' n, squareGap ρ σ n := by
  refine csSup_le (Set.nonempty_of_mem (zeroReading ρ σ)) ?_
  rintro _ ⟨T, _, ht, rfl⟩
  exact ((readSum ρ T).sub (readSum σ T)).norm_le_of_bounded hs.hasSum
    fun n => diagonalGap ht (ρ.vec n) (σ.vec n)

theorem squareLimit {ρ : ι → Density V} {σ : Density V}
    (hv : ∀ n, Tendsto (fun i => (ρ i).vec n) l (𝓝 (σ.vec n)))
    (hb : ∀ᶠ i in l, ∀ n, ‖(ρ i).vec n‖ ≤ 2 * ‖σ.vec n‖) :
    Tendsto (fun i => predual (ρ i) σ) l (𝓝 0) := by
  have hd : ∀ᶠ i in l, ∀ n, ‖squareGap (ρ i) σ n‖ ≤ 9 * ‖σ.vec n‖ ^ 2 := by
    filter_upwards [hb] with i hi n
    unfold squareGap
    rw [Real.norm_of_nonneg (by positivity)]
    have he : ‖(ρ i).vec n‖ + ‖σ.vec n‖ ≤ 3 * ‖σ.vec n‖ := by linarith [hi n]
    exact (mul_le_mul he ((norm_sub_le _ _).trans he) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hs := σ.trace_one.summable.mul_left 9
  have hl (n : ℕ) : Tendsto (fun i => squareGap (ρ i) σ n) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, squareGap] using
      ((hv n).norm.add_const ‖σ.vec n‖).mul ((hv n).sub_const (σ.vec n)).norm
  apply squeeze_zero' (Eventually.of_forall fun i => predualPos (ρ i) σ)
    (hd.mono fun i hi => predualGap _ _ (Summable.of_norm_bounded hs hi))
  simpa using tendsto_tsum_of_dominated_convergence hs hl hd

end QG.Recognition
