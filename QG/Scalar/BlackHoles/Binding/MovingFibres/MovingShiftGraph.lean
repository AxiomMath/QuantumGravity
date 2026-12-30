import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! Ordinary kinetic graphs of the two moving shifts. The canonical vacancy
reads govern every positive-depth copy, while the old and late head bands
are specified on their actual physical vectors. -/

noncomputable section

open ContinuousLinearMap Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open QG.Scalar.Binding.PhysicalBindingShiftGraph (TwoSidedOrdinaryGraph vacancy_fixes_energy)
open private mass_pos graph_of_bands linear_band_ratio summable_inverseSquare inverseSquare_le
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

namespace QG.Scalar.Binding.MovingShiftGraph

/-- A dimensionless kinetic band converted to the Fock energy units. -/
def kineticBand (c : Constants) (lo hi scale : ℝ) : Set ℝ :=
  Icc ((c.mass * lo) * scale) ((c.mass * hi) * scale)

/-- The exact ordinary spectral support of one family of physical heads.
The same constants work for every dyad and every input vector. -/
structure HeadBand {c : Constants} (x : Realized c) (V : ℕ → x.H.E → x.H.E)
    (weight : ℕ → ℝ) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  fixes : ∀ j v, x.F.energy.P (kineticBand c lower upper (weight j)) (V j v) = V j v

private theorem r_one_le (j : ℕ) : 1 ≤ r j := by
  unfold r
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private theorem r_step (j : ℕ) : r (j + 1) = 2 * r j := by
  rw [r, pow_succ, mul_comm, ← r]

private theorem index_le_r (j : ℕ) : (j : ℝ) ≤ r j := by
  induction j with
  | zero => norm_num [r]
  | succ j hj =>
    rw [Nat.cast_succ, r_step]
    linarith [r_one_le j]

/-- The old pullback and its copies are weighted by the (5/3) power
of the canonical dyadic clock. -/
def oldWeight (j : ℕ) : ℝ := (r j) ^ (5 / 3 : ℝ)

private theorem index_le_oldWeight (j : ℕ) : (j : ℝ) ≤ oldWeight j := by
  calc
    _ ≤ r j := index_le_r j
    _ = (r j) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ oldWeight j := Real.rpow_le_rpow_of_exponent_le (r_one_le j) (by norm_num : (1 : ℝ) ≤ 5 / 3)

private theorem energy_fixes_superset {c : Constants} (x : Realized c)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    {v : x.H.E} (hv : x.F.energy.P S v = v) : x.F.energy.P T v = v := by
  calc
    _ = x.F.energy.P T (x.F.energy.P S v) := congrArg (x.F.energy.P T) hv.symm
    _ = x.F.energy.P S v := by
      change (x.F.energy.P T * x.F.energy.P S) v = x.F.energy.P S v
      rw [← x.F.energy.inter T S hT hS, inter_eq_right.mpr hST]
    _ = v := hv

private theorem graph_of_chain_and_copies {c : Constants} {x : Realized c}
    {S : Iso x.H x.H} (C : Chain x ℕ S) (weight : ℕ → ℝ)
    (index_le : ∀ j : ℕ, (j : ℝ) ≤ weight j)
    (H : HeadBand x (fun j v => C.level 0 j v) weight)
    (strip : ℕ → ℕ)
    (V : ∀ j _k : ℕ, Vacancy x (stripWindow (strip j)))
    (hWave : ∀ j k v, (V j k).reads (C.level (k + 1) j v))
    {lo hi : ℝ} (hlo : 0 < lo)
    (hStrip : ∀ j, lo * weight j ≤ strip j ∧ (strip j : ℝ) + 1 ≤ hi * weight j) :
    TwoSidedOrdinaryGraph S := by
  let a := c.mass * min H.lower lo
  let b := c.mass * max H.upper hi
  have hm : 0 < c.mass := mass_pos
  have ha : 0 < a := mul_pos hm (lt_min H.lower_pos hlo)
  have hb : 0 < b := mul_pos hm (H.lower_pos.trans_le (H.lower_le_upper.trans (le_max_left _ _)))
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (H.lower_le_upper.trans (le_max_left _ _))) hm.le
  have hweight (j : ℕ) : 0 ≤ weight j := (Nat.cast_nonneg j).trans (index_le j)
  apply graph_of_bands C (fun j => a * weight j) (fun j => b * weight j)
  · intro j
    exact mul_nonneg ha.le (hweight j)
  · intro j
    exact mul_le_mul_of_nonneg_right hab (hweight j)
  · intro j k v
    cases k with
    | zero =>
      apply energy_fixes_superset x measurableSet_Icc measurableSet_Icc _ (H.fixes j v)
      intro d hd
      refine ⟨?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le) (hweight j)).trans hd.1
      · exact hd.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le) (hweight j))
    | succ k =>
      refine vacancy_fixes_energy (V j k) measurableSet_Icc ?_ (hWave j k v)
      intro d hd
      refine ⟨?_, ?_⟩
      · change (c.mass * min H.lower lo) * weight j ≤ c.mass * d
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hm.le
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hweight j)).trans
          ((hStrip j).1.trans hd.1)
      · change c.mass * d ≤ (c.mass * max H.upper hi) * weight j
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hm.le
        exact hd.2.le.trans ((hStrip j).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hweight j)))
  · exact show 0 < 1 + b / a by positivity
  · intro j
    exact linear_band_ratio ha hb.le (hweight j)
  · exact (summable_inverseSquare.mul_left ((min 1 a) ^ (-2 : ℝ))).of_nonneg_of_le
      (fun j => Real.rpow_nonneg (by have := hweight j; positivity) _)
      (fun j => inverseSquare_le ha (index_le j))

variable {c : Constants} {x : Realized c} {f : Factors x}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {Q : ℕ → Op x.H} {O : QG.Canonical.LateRanges.OldImage M Q} (D : Moving O)

/-- The old head band is on the occupied pullback of the full late
projection. No band assumption is needed for the positive-depth copies. -/
theorem old_graph (head : HeadBand x (fun j v => f.occupied.symm (Q j v)) oldWeight) :
    TwoSidedOrdinaryGraph D.Iold := by
  obtain ⟨lo, hi, hlo, _, hweights⟩ := D.weights
  let H : HeadBand x (fun j v => D.oldChain.level 0 j v) oldWeight :=
    { lower := head.lower
      upper := head.upper
      lower_pos := head.lower_pos
      lower_le_upper := head.lower_le_upper
      fixes := fun j v => by
        rw [D.oldHead j]
        exact head.fixes j (f.occupied v) }
  exact graph_of_chain_and_copies D.oldChain oldWeight index_le_oldWeight H D.oldStrip
    (fun j k => D.patch (.oldCopy j k)) D.oldWave hlo (fun j => ⟨(hweights j).1, (hweights j).2.1⟩)

/-- The late head band is on the full actual projection (Q_j).
The positive-depth copies use the unit-width canonical late strip. -/
theorem late_graph (head : HeadBand x (fun j v => Q j v) r) :
    TwoSidedOrdinaryGraph D.Ilate := by
  obtain ⟨lo, hi, hlo, _, hweights⟩ := D.weights
  let H : HeadBand x (fun j v => D.lateChain.level 0 j v) r :=
    { lower := head.lower
      upper := head.upper
      lower_pos := head.lower_pos
      lower_le_upper := head.lower_le_upper
      fixes := fun j v => by
        rw [D.lateHead]
        exact head.fixes j v }
  exact graph_of_chain_and_copies D.lateChain r index_le_r H D.lateStrip
    (fun j k => D.patch (.lateCopy j k)) D.lateWave hlo (fun j => (hweights j).2.2)

theorem moving_graph
    (oldHead : HeadBand x (fun j v => f.occupied.symm (Q j v)) oldWeight)
    (lateHead : HeadBand x (fun j v => Q j v) r) :
    TwoSidedOrdinaryGraph D.Iold ∧ TwoSidedOrdinaryGraph D.Ilate :=
  ⟨old_graph D oldHead, late_graph D lateHead⟩

end QG.Scalar.Binding.MovingShiftGraph
