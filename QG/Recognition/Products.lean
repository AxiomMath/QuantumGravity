import QG.Recognition.Letters

/-! Finite products on compact date sets, including the empty word and
square-summable amplifications with an idle. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {ι R : Type} {l : Filter ι}

theorem idleSquare (v : Idle H R) : HasSum (fun j => ‖v j‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) v

theorem seriesStrong {Y : Type} {x : Y → H.E} (hx : Summable (fun j => ‖x j‖ ^ 2))
    {U : ι → Op H} {M : ℝ} (hu : ∀ i, ‖U i‖ ≤ M)
    (h : ∀ v, Tendsto (fun i => U i v) l (𝓝 0)) :
    Tendsto (fun i => ∑' j, ‖U i (x j)‖ ^ 2) l (𝓝 0) := by
  have he (i : ι) (j : Y) : ‖‖U i (x j)‖ ^ 2‖ ≤ M ^ 2 * ‖x j‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((U i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))) _
  have hh (j : Y) : Tendsto (fun i => ‖U i (x j)‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    simpa using ((h (x j)).norm.pow 2)
  simpa using tendsto_tsum_of_dominated_convergence (hx.mul_left (M ^ 2))
    (g := fun _ => 0) (f := fun i j => ‖U i (x j)‖ ^ 2) hh (Eventually.of_forall he)

theorem idleStrong {T : Type} [TopologicalSpace T] {s : Set T} (hs : IsCompact s)
    {U : ι → T → Op H} {M : ℝ} (hu : ∀ i t, ‖U i t‖ ≤ M)
    (h : ∀ v, TendstoUniformlyOn (fun i t => U i t v) (fun _ => 0) l s)
    (v : Idle H R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ s,
      (∑' j, ENNReal.ofReal (‖U i t (v j)‖ ^ 2)) < ENNReal.ofReal (ε ^ 2) := by
  have hsum := (idleSquare v).summable
  have hl : TendstoUniformlyOn (fun i t => ∑' j, ‖U i t (v j)‖ ^ 2) (fun _ => 0) l s := by
    apply compactUniform hs continuousOn_const
    intro t ht
    exact seriesStrong (H := H) (x := fun j => v j) (l := l ×ˢ 𝓝[s] t) hsum
      (U := fun p : ι × T => U p.1 p.2) (fun p => hu p.1 p.2)
      fun y => moving (h y) continuousOn_const ht
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (ε ^ 2) (by positivity)] with i hi t ht
  have hs' : Summable (fun j => ‖U i t (v j)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hsum.mul_left (M ^ 2))
    intro j
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((U i t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hu i t) (norm_nonneg _))) _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs',
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have he := hi t ht
  rw [dist_zero_left, Real.norm_eq_abs] at he
  exact (le_abs_self _).trans_lt he

variable {n : ℕ} {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H} {T : Set (Fin n → ℝ)}

theorem productLimit (hc : ColumnLimits A.net C.D.S J)
    (w : List (BoundedLetter n)) (hT : IsCompact T) (v : C.H.E) :
    TendstoUniformlyOn (fun i t => carry (J i) (boundedWord (A.osc i).dyn w t) v)
      (fun t => boundedWord C.D w t v) A.grid.tail T := by
  induction w with
  | nil =>
    simp only [boundedWord, List.map_nil, List.prod_nil, carryApply, one_apply_eq_self,
      LinearIsometryEquiv.apply_symm_apply]
    exact constantUniform tendsto_const_nhds
  | cons a w ih =>
    obtain ⟨M, _, hm⟩ := letterBound hbar a
    apply compactUniform hT (wordContinuous C (a :: w) v).continuousOn
    intro t ht
    have hs := moving ih (wordContinuous C w v).continuousOn ht
    have ha (x : C.H.E) := moving ((letterLimits hc hT a).1 x)
      (letterContinuous C a x).1.continuousOn ht
    have he := movingInput (c := M) (V := C.H.E)
      (A := fun p : A.grid.Index × (Fin n → ℝ) => carry (J p.1) (a.eval (A.osc p.1).dyn p.2))
      (fun p => (carryBound (J p.1) (a.eval (A.osc p.1).dyn p.2)).trans (hm _ (A.osc p.1).dyn p.2)) ha hs
    exact he.congr fun p => (carryMul (J p.1) (a.eval (A.osc p.1).dyn p.2)
      (boundedWord (A.osc p.1).dyn w p.2) v).symm

theorem allProducts (hc : ColumnLimits A.net C.D.S J) : Products A C (asIso J) := by
  intro n w T hT
  have h (v : C.H.E) : TendstoUniformlyOn
      (fun i t => wordError A C (asIso J) w i t v) (fun _ => 0) A.grid.tail T := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (productLimit hc w hT v) ε hε] with i hi t ht
    have he := hi t ht
    rw [dist_comm, dist_eq_norm] at he
    rw [dist_zero_left]
    exact he
  refine ⟨h, ?_⟩
  intro R _ v ε hε
  obtain ⟨M, _, hm⟩ := wordBound hbar w
  apply idleStrong hT (M := M + M) _ h v hε
  exact fun i t => norm_sub_le_of_le ((includeBound _ _).trans (hm _ (A.osc i).dyn t)) (hm _ C.D t)

end QG.Recognition
