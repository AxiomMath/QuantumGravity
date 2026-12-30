import QG.Oscillator.Filters
import QG.Oscillator.MatrixUnits
import QG.Oscillator.Comparison

/-! Fixed shifts in occupation coordinates. The number of outputs in a
column depends on dimension and width, independently of a diagonal degree. -/
noncomputable section
open Filter
namespace QG.Oscillator
variable {n w k : ℕ} {i j m : Occupation n}

def lowBand (n r : ℕ) : Finset (Occupation n) :=
  (Finset.Iic (fun _ => r)).filter (fun m : Occupation n => level m ≤ r)

@[simp] theorem mem_lowBand {r : ℕ} : m ∈ lowBand n r ↔ level m ≤ r := by
  simp only [lowBand, Finset.mem_filter, Finset.mem_Iic]
  exact and_iff_right_of_imp fun hm t => (occupation_le_level m t).trans hm

/-- At most w added and at most w removed quanta. -/
def Shift (w : ℕ) (i j : Occupation n) : Prop :=
  ∃ a b, level a ≤ w ∧ level b ≤ w ∧ i + b = j + a

theorem Shift.refl (i : Occupation n) (w : ℕ) : Shift w i i :=
  ⟨0,0,by simp,by simp,rfl⟩

theorem Shift.symm (h : Shift w i j) : Shift w j i := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨b,a,hb,ha,he.symm⟩

theorem Shift.mono (h : Shift w i j) (hle : w ≤ k) : Shift k i j := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨a,b,ha.trans hle,hb.trans hle,he⟩

theorem Shift.band (hi : level i ≤ w) (hj : level j ≤ w) : Shift w i j :=
  ⟨i,j,hi,hj,add_comm _ _⟩

theorem Shift.trans (h : Shift w i j) (h' : Shift k j m) : Shift (w+k) i m := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨a',b',ha',hb',he'⟩ := h'
  refine ⟨a+a',b+b',by rw [level_add]; omega,by rw [level_add]; omega,?_⟩
  rw [← add_assoc, he, add_right_comm j, he']
  ac_rfl

theorem Shift.level_le (h : Shift w i j) : level i ≤ level j + w := by
  obtain ⟨a,b,ha,_,he⟩ := h
  have hl := congrArg level he
  rw [level_add,level_add] at hl
  omega

theorem Shift.coord_le (h : Shift w i j) (t : Fin n) : i t ≤ j t + w := by
  obtain ⟨a,b,ha,_,he⟩ := h
  have hx := congrFun he t
  simp only [Pi.add_apply] at hx
  have := occupation_le_level a t
  omega

theorem Shift.up (m : Occupation n) (t : Fin n) : Shift 1 (m+step t) m :=
  ⟨step t,0,by simpa using (level_add_step (0 : Occupation n) t).le,by simp,add_zero _⟩

theorem Shift.down (m : Occupation n) (t : Fin n) : Shift 1 (m-step t) m := by
  by_cases h : 0 < m t
  · simpa only [tsub_add_cancel_of_le (step_le h)] using (Shift.up (m-step t) t).symm
  · have he : m - step t = m := by
      funext u
      by_cases hut : u = t
      · subst u
        simp [Nat.eq_zero_of_not_pos h]
      simp [hut]
    rw [he]
    exact Shift.refl _ _

theorem shift_cover (j : Occupation n) (w : ℕ) :
    ∃ s : Finset (Occupation n), s.card ≤ (2*w+1)^n ∧ ∀ i, Shift w i j → i ∈ s := by
  let f (x : Fin n → Fin (2*w+1)) : Occupation n := fun t => j t + (x t).val - w
  refine ⟨Finset.univ.image f,Finset.card_image_le.trans ?_,fun i h => ?_⟩
  · simp
  · apply Finset.mem_image.mpr
    refine ⟨(fun t => ⟨i t + w - j t, by have := h.coord_le t; omega⟩),Finset.mem_univ _,?_⟩
    funext t
    dsimp only [f]
    have := h.symm.coord_le t
    omega

theorem shiftLevel_cofinite : Tendsto (shiftLevel (n := n)) cofinite atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    (tendsto_natCast_atTop_atTop.comp level_cofinite)

theorem shiftLevel_mono (h : level i ≤ level j) : shiftLevel i ≤ shiftLevel j :=
  add_le_add le_rfl (Nat.cast_le.mpr h)

theorem Shift.shiftLevel_le (h : Shift w i j) :
    shiftLevel i ≤ shiftLevel j + w := by
  have := (Nat.cast_le (α := ℝ)).mpr h.level_le
  rw [Nat.cast_add] at this
  unfold shiftLevel
  linarith

theorem Shift.shiftLevel_mul (h : Shift w i j) :
    shiftLevel i ≤ (1 + (w : ℝ)) * shiftLevel j := by
  apply h.shiftLevel_le.trans
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) (shiftLevel_one j))

theorem growth_mono {a b : ℝ} (hab : a ≤ b) (m : Occupation n) : growth a m ≤ growth b m :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))

theorem Shift.growth_le (h : Shift w i j) {a : ℝ} (ha : 0 ≤ a) :
    growth a i ≤ Real.exp (a * Real.sqrt w) * growth a j := by
  rw [growth,growth,← Real.exp_add,← mul_add,add_comm (Real.sqrt _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h.shiftLevel_le).trans
    (sqrt_add_bound (shiftLevel_pos j).le (Nat.cast_nonneg _))) ha)

theorem growth_absorb {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Occupation n, shiftLevel i ^ k * growth a i ≤ C * growth b i := by
  have hd : 0 < b-a := by linarith
  refine ⟨((2*k).factorial : ℝ) / (b-a)^(2*k),by positivity,fun i => ?_⟩
  have h := power_damp hd k (1 + level i)
  rw [damp,Nat.cast_add,Nat.cast_one,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h
  rw [show growth b i = growth (b-a) i * growth a i by rw [← growth_add,sub_add_cancel],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (growth_pos a i).le

/-- The one-step condition in Volume I, including the weight of the field entry. -/
def LogSteps (d : Occupation n → ℝ) (L : ℝ) : Prop :=
  ∀ m i, |Real.log (d (m + step i)) - Real.log (d m)| * Real.sqrt (1 + (m i : ℝ)) ≤ L

variable {d : Occupation n → ℝ} {L : ℝ}

theorem LogSteps.unit (h : LogSteps d L) (m : Occupation n) (t : Fin n) :
    |Real.log (d (m + step t)) - Real.log (d m)| ≤ L :=
  (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (Nat.cast_nonneg _)))).trans (h m t)

theorem LogSteps.add (h : LogSteps d L) (m k : Occupation n) :
    |Real.log (d (m+k)) - Real.log (d m)| ≤ level k * L := by
  induction k using occupation_induction with
  | zero => simp
  | succ k t ih =>
    rw [← add_assoc,level_add_step,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*L)]
    exact (abs_sub_le _ _ _).trans (add_le_add (h.unit _ _) ih)

theorem Shift.ratio (h : Shift w i j) (hd : ∀ m, 1 ≤ d m) (hl : LogSteps d L) (hL : 0 ≤ L) :
    d i ≤ Real.exp (2 * w * L) * d j := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have hi := hl.add i b
  rw [he, abs_sub_comm] at hi
  have hj := hl.add j a
  have hu := (abs_sub_le _ _ _).trans (add_le_add hi hj)
  have hlog : Real.log (d i) - Real.log (d j) ≤ 2 * w * L := by
    apply (le_abs_self _).trans
    refine hu.trans ?_
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ha) hL,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb) hL]
  have hx := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hlog)
  rwa [Real.exp_log (zero_lt_one.trans_le (hd _)),Real.exp_add,
    Real.exp_log (zero_lt_one.trans_le (hd _))] at hx

end QG.Oscillator
