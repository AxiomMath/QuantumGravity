import QG.ScalarModel.BlackHoles.LaunchPair

/-! The fixed scalar charge on the bare wave and the moving all-species cut. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology Classical

namespace QG.Canonical.BareCut
open ScalarModel ScalarModel.BH

def date (late : Bool) (R : ℝ) := (if late then 120 else 100)*R^3

def fixed (c : Constants) (edge : ℝ) (n : ℕ) (k : Shell n) (s : Spins n) :=
  sectorCharge c 1 edge true n k s

def moving (c : Constants) (mass : ℝ) {n : ℕ} (k : Shell n) :=
  ∑ j, if mass^(1/4:ℝ) < frequency c (k j) then frequency c (k j) else 0

def good (c : Constants) (edge R mass lower upper : ℝ) (n : ℕ)
    (k : Shell n) (s : Spins n) : Prop :=
  lower*R ≤ fixed c edge n k s ∧ fixed c edge n k s ≤ upper*R ∧
    ∀ j, let h := frequency c (k j)
         if s j = sc ∧ edge < h then
           lower*fixed c edge n k s ≤ h ∧ mass^(1/4:ℝ) < h
         else h ≤ edge ∧ h ≤ mass^(1/4:ℝ)

theorem moving_eq_fixed {c : Constants} {edge R mass lower upper : ℝ} {n : ℕ}
    {k : Shell n} {s : Spins n} (h : good c edge R mass lower upper n k s) :
    moving c mass k = fixed c edge n k s := by
  unfold moving fixed sectorCharge
  apply Finset.sum_congr rfl
  intro j _
  have hj := h.2.2 j
  by_cases high : s j = sc ∧ edge < frequency c (k j)
  · rw [ite_eq_left high] at hj
    rw [ite_eq_left hj.2]
    simp only [ite_true, ite_eq_left high]
  · rw [ite_eq_right high] at hj
    rw [ite_eq_right (not_lt_of_ge hj.2)]
    simp only [ite_true, ite_eq_right high]

variable {c : Constants} (x : Realized c)

def law (v : x.H.E) (n : ℕ) (s : Spins n) : Measure (Shell n) :=
  volume.withDensity (fun k => ENNReal.ofReal (‖x.F.wave n (ordinary x v) k s‖^2))

def chance (v : x.H.E) (event : ∀ n, Shell n → Spins n → Prop) : ℝ≥0∞ :=
  ∑' n, ∑ s, law x v n s {k | event n k s}

def movingChance (v : x.H.E) (mass width : ℝ) : ℝ≥0∞ :=
  chance x v fun _ k _ => |moving c mass k-mass| ≤ width

def movingFailure (v : x.H.E) (mass width : ℝ) : ℝ≥0∞ :=
  chance x v fun _ k _ => width < |moving c mass k-mass|

private theorem measurable_moving (mass : ℝ) (n : ℕ) :
    Measurable (fun k : Shell n => moving c mass k) := by
  unfold moving frequency
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

theorem movingChance_formula (v : x.H.E) (mass width : ℝ) :
    movingChance x v mass width = ∑' n, ∫⁻ k : Shell n,
      if |moving c mass k-mass| ≤ width then
        ∑ s, ENNReal.ofReal (‖x.F.wave n (ordinary x v) k s‖^2) else 0 := by
  unfold movingChance chance
  apply tsum_congr
  intro n
  let E := {k : Shell n | |moving c mass k-mass| ≤ width}
  have hE : MeasurableSet E := measurableSet_le ((measurable_moving mass n).sub_const mass).abs measurable_const
  change (∑ s, law x v n s E) = _
  simp only [law, withDensity_apply _ hE]
  rw [← lintegral_finsetSum']
  · rw [← lintegral_indicator hE]
    rfl
  · intro s _
    exact ((((x.F.valid n (ordinary x v)).1 s).aemeasurable.norm.pow_const 2).ennreal_ofReal).restrict

theorem moving_partition (v : x.H.E) (mass width : ℝ) :
    movingChance x v mass width + movingFailure x v mass width = chance x v (fun _ _ _ => True) := by
  unfold movingChance movingFailure chance
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let E := {k : Shell n | |moving c mass k-mass| ≤ width}
  have hE : MeasurableSet E := measurableSet_le ((measurable_moving mass n).sub_const mass).abs measurable_const
  have complement : {k : Shell n | width < |moving c mass k-mass|} = Eᶜ := by
    ext k
    change width < |moving c mass k-mass| ↔ ¬ |moving c mass k-mass| ≤ width
    exact ⟨not_le_of_gt, lt_of_not_ge⟩
  rw [complement, measure_add_measure_compl hE]
  rfl

def fixedFailure (v : x.H.E) (edge mass width : ℝ) : ℝ≥0∞ :=
  chance x v fun n k s => width < |fixed c edge n k s-mass|

def exceptional (v : x.H.E) (edge R mass lower upper : ℝ) : ℝ≥0∞ :=
  chance x v fun n k s => ¬ good c edge R mass lower upper n k s

def fixedSquare (v : x.H.E) (edge mass : ℝ) : ℝ≥0∞ :=
  ∑' n, ∑ s, ∫⁻ k, ENNReal.ofReal ((fixed c edge n k s-mass)^2) ∂law x v n s

theorem movingFailure_le (v : x.H.E) (edge R mass width lower upper : ℝ) :
    movingFailure x v mass width ≤ fixedFailure x v edge mass width +
      exceptional x v edge R mass lower upper := by
  unfold movingFailure fixedFailure exceptional chance
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  apply le_trans (measure_mono (t := {k | width < |fixed c edge n k s-mass|} ∪
    {k | ¬ good c edge R mass lower upper n k s}) ?_) (measure_union_le _ _)
  intro k hk
  by_cases hg : good c edge R mass lower upper n k s
  · left
    change width < |moving c mass k-mass| at hk
    simpa only [Set.mem_ofPred_eq, ← moving_eq_fixed hg] using hk
  · exact Or.inr hg

theorem fixedFailure_mul_le (v : x.H.E) (edge mass width : ℝ) (hw : 0 ≤ width) :
    fixedFailure x v edge mass width * ENNReal.ofReal (width^2) ≤ fixedSquare x v edge mass := by
  unfold fixedFailure chance fixedSquare
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  rw [mul_comm]
  have hf : Measurable (fun k : Shell n => fixed c edge n k s) := by
    unfold fixed sectorCharge frequency
    apply Finset.measurable_sum
    intro j _
    apply Measurable.ite
    · by_cases hs : s j = sc
      · simp only [hs, true_and]
        exact measurableSet_lt measurable_const (by fun_prop)
      · simp [hs]
    · fun_prop
    · exact measurable_const
  have sub : {k : Shell n | width < |fixed c edge n k s-mass|} ⊆
      {k | ENNReal.ofReal (width^2) ≤ ENNReal.ofReal ((fixed c edge n k s-mass)^2)} := by
    intro k hk
    apply ENNReal.ofReal_le_ofReal
    have h := (Set.mem_ofPred_eq.mp hk).le
    rw [← sq_abs (fixed c edge n k s-mass)]
    exact pow_le_pow_left₀ hw h 2
  calc
    _ ≤ ENNReal.ofReal (width^2) * law x v n s
        {k | ENNReal.ofReal (width^2) ≤ ENNReal.ofReal ((fixed c edge n k s-mass)^2)} := by
      gcongr
    _ ≤ _ := mul_meas_ge_le_lintegral ((hf.sub_const mass).pow_const 2).ennreal_ofReal _

/-- The same actual vector supplies the fixed charge, exceptional wave mass
and true end-charge tests. The scale constants are fixed before taking limits. -/
structure AtMark (p : Charges x) (R mass lower upper ε q : ℝ) (v : x.H.E) : Prop where
  normalized : chance x v (fun _ _ _ => True) = 1
  fixedRms : rms p.hard (ordinary x v) mass (R^ε)
  fixedMoment : fixedSquare x v p.edge mass ≤ ENNReal.ofReal ((R^ε)^2)
  exceptionalBound : exceptional x v p.edge R mass lower upper ≤ ENNReal.ofReal (R^(-q))
  trueTail : x.C.charge.law v {a | R^ε < |a.1/c.mass-R| ∨ R^ε < ‖a.2‖/c.mass} ≤
    ENNReal.ofReal (R^(-q))
  trueGraph : ∃ y, Graph x.D.energy.operator v y

theorem AtMark.movingBound {p : Charges x} {R mass lower upper ε q : ℝ} {v : x.H.E}
    (h : AtMark x p R mass lower upper ε q v) (hR : 0 < R) :
    movingFailure x v mass (R^(1/32:ℝ)) ≤
      ENNReal.ofReal ((R^ε)^2) / ENNReal.ofReal ((R^(1/32:ℝ))^2) + ENNReal.ofReal (R^(-q)) := by
  have width : 0 < R^(1/32:ℝ) := Real.rpow_pos_of_pos hR _
  have nonzero : ENNReal.ofReal ((R^(1/32:ℝ))^2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos width)
  apply (movingFailure_le x v p.edge R mass _ lower upper).trans
  refine add_le_add ?_ h.exceptionalBound
  exact (ENNReal.le_div_iff_mul_le (Or.inl nonzero) (Or.inl ENNReal.ofReal_ne_top)).2
    ((fixedFailure_mul_le x v p.edge mass _ width.le).trans h.fixedMoment)

theorem AtMark.movingAccepted {p : Charges x} {R mass lower upper ε q : ℝ} {v : x.H.E}
    (h : AtMark x p R mass lower upper ε q v) (hR : 0 < R) :
    1 - (ENNReal.ofReal ((R^ε)^2) / ENNReal.ofReal ((R^(1/32:ℝ))^2) + ENNReal.ofReal (R^(-q))) ≤
      movingChance x v mass (R^(1/32:ℝ)) := by
  apply tsub_le_iff_right.mpr
  rw [← h.normalized, ← moving_partition x v mass (R^(1/32:ℝ))]
  exact add_le_add (le_refl _) (h.movingBound x hR)

end QG.Canonical.BareCut
