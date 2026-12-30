import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInstallation

/-! Ordinary energy bounds on the old-to-late partial isometry and on
both directions of the completed occupied map. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH ContinuousLinearMap
open QG.Scalar.Binding.BindingCompletionGraph

namespace QG.Scalar.Binding.MovingHeadGraph

open MovingShiftGraph (HeadBand kineticBand oldWeight)
open private mass_pos summable_inverseFourth_max from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le index_le_r energy_fixes_superset from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

variable {c : Constants} {x : Realized c} (D : MovingCompletion.Data x.H)

private theorem scales (j : ℕ) :
    r j ≤ oldWeight j ∧ oldWeight j ≤ (r j) ^ 2 := by
  constructor
  · calc
      r j = (r j) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ oldWeight j := Real.rpow_le_rpow_of_exponent_le (r_one_le j) (by norm_num)
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (r_one_le j) (by norm_num)

private theorem inverse_weight {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => (1 + a * r j) ^ (-4 : ℝ)) := by
  have hs := (summable_inverseFourth_max ha).comp_injective
    (i := fun j : ℕ => (j, 0)) (fun _ _ h => congrArg Prod.fst h)
  apply hs.of_nonneg_of_le (fun j => Real.rpow_nonneg (by have := r_one_le j; positivity) _)
  intro j
  change (1 + a * r j) ^ (-4 : ℝ) ≤ (1 + a * (max j 0 : ℕ)) ^ (-4 : ℝ)
  rw [max_eq_left (Nat.zero_le j)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left (index_le_r j) ha.le) 1) (by norm_num)

private theorem growth_bound {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (j : ℕ) :
    1 + b * (r j) ^ 2 ≤ (1 + b / a ^ 2) * (1 + a * r j) ^ (2 : ℝ) := by
  have hr : 0 ≤ r j := zero_le_one.trans (r_one_le j)
  have hOne : 1 ≤ (1 + a * r j) ^ 2 := by
    have h : 1 ≤ 1 + a * r j := le_add_of_nonneg_right (mul_nonneg ha.le hr)
    exact one_le_pow₀ h
  have hSq : (a * r j) ^ 2 ≤ (1 + a * r j) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hr) (by linarith) _
  rw [Real.rpow_two, add_mul, one_mul]
  rw [mul_pow] at hSq
  have h := mul_le_mul_of_nonneg_left hSq (div_nonneg hb (sq_nonneg a))
  have he : b / a ^ 2 * (a ^ 2 * r j ^ 2) = b * r j ^ 2 := by
    field_simp [ha.ne']
  rw [he] at h
  exact add_le_add hOne h

/-- The fixed old and late ordinary PVM bands control the head and its
adjoint on the maximal power domains, uniformly over each full block. -/
theorem head_graph
    (old : HeadBand x (fun j v => D.old.level 0 j v) oldWeight)
    (late : HeadBand x (fun j v => D.late.level 0 j v) r) :
    OperatorGraphControl x.F.energy D.head ∧ OperatorGraphControl x.F.energy D.head.adjoint := by
  let a := c.mass * min old.lower late.lower
  let b := c.mass * max old.upper late.upper
  have hm : 0 < c.mass := mass_pos
  have ha : 0 < a := mul_pos hm (lt_min old.lower_pos late.lower_pos)
  have hb : 0 < b := mul_pos hm (old.lower_pos.trans_le (old.lower_le_upper.trans (le_max_left _ _)))
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (old.lower_le_upper.trans (le_max_left _ _))) hm.le
  let l (j : ℕ) := a * r j
  let u (j : ℕ) := b * (r j) ^ 2
  have hl (j : ℕ) : 0 ≤ l j := mul_nonneg ha.le (zero_le_one.trans (r_one_le j))
  have hlu (j : ℕ) : l j ≤ u j := by
    have hr : 0 ≤ r j := zero_le_one.trans (r_one_le j)
    exact (mul_le_mul_of_nonneg_right hab hr).trans
      (mul_le_mul_of_nonneg_left ((scales j).1.trans (scales j).2) hb.le)
  have widen {lo hi : ℝ} (hlo : a ≤ c.mass * lo) (hhi : c.mass * hi ≤ b)
      (hlo' : 0 ≤ lo) (j : ℕ) (W : ℝ) (hW : r j ≤ W ∧ W ≤ (r j)^2) :
      kineticBand c lo hi W ⊆ Icc (l j) (u j) := by
    have hr : 0 ≤ r j := zero_le_one.trans (r_one_le j)
    intro e he
    exact ⟨((mul_le_mul_of_nonneg_right hlo hr).trans
      (mul_le_mul_of_nonneg_left hW.1 (mul_nonneg hm.le hlo'))).trans he.1,
      he.2.trans ((mul_le_mul_of_nonneg_right hhi (hr.trans hW.1)).trans
        (mul_le_mul_of_nonneg_left hW.2 hb.le))⟩
  have oldWide (j : ℕ) : kineticBand c old.lower old.upper (oldWeight j) ⊆ Icc (l j) (u j) :=
    widen (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le) old.lower_pos.le j _ (scales j)
  have lateWide (j : ℕ) : kineticBand c late.lower late.upper (r j) ⊆ Icc (l j) (u j) :=
    widen (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le) late.lower_pos.le j _
      ⟨le_rfl, (scales j).1.trans (scales j).2⟩
  apply paired_head_graph D.head D.image D.project (MovingCompletion.completion D).headFixed
    (D.old.level 0) (fun j => ⟨(D.old.projection 0 j).2, (D.old.projection 0 j).1⟩)
    D.oldSum l u hl hlu _ _ (show 0 < 1 + b / a ^ 2 by positivity)
    (growth_bound ha hb.le) (inverse_weight ha)
  · intro j
    apply ContinuousLinearMap.ext
    intro v
    exact energy_fixes_superset x measurableSet_Icc measurableSet_Icc
      (oldWide j) (old.fixes j v)
  · intro j
    rw [← D.onBlock]
    apply ContinuousLinearMap.ext
    intro v
    exact energy_fixes_superset x measurableSet_Icc measurableSet_Icc
      (lateWide j) (late.fixes j (D.head v))

open QG.Canonical

variable {b : Radius} {p : Body.Calibration b} {f : Factors x}
  {M : Body.Assignment f p} {Q : ℕ → Op x.H} {D}

/-- Graph control of the actual occupied factor under the exact physical
head bands. Positive-depth control follows from the installed vacancy
reads and the canonical weights. -/
theorem occupied_graph (A : MovingInstallation.Inputs (M := M) (Q := Q) D)
    (old : HeadBand x (fun j v => f.occupied.symm (Q j v)) oldWeight)
    (late : HeadBand x (fun j v => Q j v) r) :
    GraphControl x.F.energy f.occupied ∧ GraphControl x.F.energy f.occupied.symm := by
  have hOld : HeadBand x (fun j v => D.old.level 0 j v) oldWeight :=
    ⟨old.lower, old.upper, old.lower_pos, old.lower_le_upper, fun j v => by
      rw [MovingInstallation.old_head D A.installed A.lateHead]
      exact old.fixes j (f.occupied v)⟩
  have hLate : HeadBand x (fun j v => D.late.level 0 j v) r := A.lateHead ▸ late
  obtain ⟨hv, hva⟩ := head_graph D hOld hLate
  obtain ⟨h₁, h₂⟩ := MovingShiftGraph.moving_graph (MovingInstallation.moving A) old late
  rw [← A.installed]
  exact completion_graph (MovingCompletion.completion D) hv hva h₁ h₂

end QG.Scalar.Binding.MovingHeadGraph
