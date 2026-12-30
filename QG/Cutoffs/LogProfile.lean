import QG.Cutoffs.RadialProfile

/-! Telescoping logarithmic increments. A band of width w costs
O(√w), and its cost goes to zero for fixed w at high input weight. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs

def rootLevel (l : ℕ) : ℝ := Real.sqrt (1 + (l : ℝ))

theorem rootLevelOne (l) : 1 ≤ rootLevel l :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem rootLevelSq (l) : rootLevel l ^ 2 = 1 + (l : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem rootLevelMono : Monotone rootLevel := fun _ _ h =>
  Real.sqrt_le_sqrt (by gcongr)

private theorem rootLevelStep (l : ℕ) :
    1 ≤ 3 * (rootLevel (l+1) - rootLevel l) * rootLevel l := by
  have h : rootLevel (l+1) ^ 2 - rootLevel l ^ 2 = 1 := by
    rw [rootLevelSq,rootLevelSq]; push_cast; ring
  have hu : rootLevel (l+1) ≤ 2 * rootLevel l := by
    nlinarith [rootLevelOne l]
  nlinarith only [h, mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (rootLevelMono (Nat.le_succ l)))]

variable {L : ℝ} {f : ℕ → ℝ} {m l : ℕ}

theorem logTelescope (hL : 0 ≤ L) (h : ∀ i ≥ m, |f (i+1) - f i| * rootLevel i ≤ L)
    (hl : m ≤ l) :
    |f l - f m| ≤ 3 * L * (rootLevel l - rootLevel m) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have hs : |f (l+1) - f l| ≤ 3 * L * (rootLevel (l+1) - rootLevel l) := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (rootLevelOne l))
      apply (h _ hl).trans
      nlinarith only [mul_le_mul_of_nonneg_left (rootLevelStep l) hL]
    refine (abs_sub_le _ (f l) _).trans ?_
    linarith

structure LogProfile (d : ℕ → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  one : ∀ l, 1 ≤ d l
  base : Real.log (d 0) ≤ L
  increment : ∀ i, |Real.log (d (i+1)) - Real.log (d i)| * rootLevel i ≤ L

def logCost (L : ℝ) (w : ℕ) := 3 * L * Real.sqrt w

def logModulus (L : ℝ) (w R : ℕ) :=
  (3 * L * w * (1 + 3 * L)) / (1 + Real.log (max 1 (R : ℝ)))

theorem logModulusNonneg (hL : 0 ≤ L) (w R : ℕ) : 0 ≤ logModulus L w R := by
  have := Real.log_nonneg (le_max_left (1 : ℝ) (R : ℝ))
  unfold logModulus
  positivity

theorem logModulusLimit (L : ℝ) (w : ℕ) : Tendsto (logModulus L w) atTop (𝓝 0) := by
  have hn : Tendsto (fun R : ℕ => max 1 (R : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp hn)

namespace LogProfile
variable {d : ℕ → ℝ} (h : LogProfile d L)

include h

theorem difference (hl : m ≤ l) :
    |Real.log (d l) - Real.log (d m)| ≤ 3 * L * (rootLevel l - rootLevel m) :=
  logTelescope (f := fun i => Real.log (d i)) h.nonneg (fun i _ => h.increment i) hl

theorem upper (l : ℕ) : Real.log (d l) ≤ 3 * L * rootLevel l := by
  have ht := (le_abs_self _).trans (h.difference (Nat.zero_le l))
  rw [show rootLevel 0 = 1 by simp [rootLevel]] at ht
  linarith [h.base,h.nonneg]

theorem band {w : ℕ} (hl : l ≤ m+w) (hm : m ≤ l+w) :
    |Real.log (d l) - Real.log (d m)| ≤ logCost L w ∧
    ∀ R : ℕ, (R : ℝ) ≤ d m → |Real.log (d l) - Real.log (d m)| ≤ logModulus L w R := by
  have hL := h.nonneg
  have ht : |Real.log (d l) - Real.log (d m)| ≤ 3 * L * |rootLevel l - rootLevel m| := by
    rcases le_total m l with he | he
    · rw [abs_of_nonneg (sub_nonneg.mpr (rootLevelMono he))]
      exact h.difference he
    · rw [abs_sub_comm, abs_sub_comm (rootLevel l),
        abs_of_nonneg (sub_nonneg.mpr (rootLevelMono he))]
      exact h.difference he
  have hx : |rootLevel l - rootLevel m| * (rootLevel l + rootLevel m) ≤ w := by
    rw [← abs_of_nonneg (show 0 ≤ rootLevel l + rootLevel m by
      linarith [rootLevelOne l,rootLevelOne m]), ← abs_mul, mul_comm (_ - _), ← sq_sub_sq,
      rootLevelSq,rootLevelSq]
    have hl' : (l : ℝ) ≤ m + (w : ℝ) := by exact_mod_cast hl
    have hm' : (m : ℝ) ≤ l + (w : ℝ) := by exact_mod_cast hm
    rw [abs_le]
    constructor <;> linarith
  constructor
  · apply ht.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 3 * L)
    rw [Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg _),sq]
    apply le_trans _ hx
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [rootLevelOne l,rootLevelOne m]
  · intro R hR
    have h₀ := le_max_left (1 : ℝ) (R : ℝ)
    have hr := Real.log_nonneg h₀
    have hr' := (Real.log_le_log (zero_lt_one.trans_le h₀) (max_le (h.one m) hR)).trans
      (h.upper m)
    unfold logModulus
    rw [le_div_iff₀ (by positivity)]
    have hsum : 1 + Real.log (max 1 (R : ℝ)) ≤
        (rootLevel l + rootLevel m) * (1 + 3 * L) := by
      nlinarith [rootLevelOne m,rootLevelOne l,mul_nonneg hL (zero_le_one.trans (rootLevelOne l))]
    apply (mul_le_mul ht hsum (by positivity) (by positivity)).trans
    calc
      _ = 3 * L * (|rootLevel l - rootLevel m| * (rootLevel l + rootLevel m)) *
            (1 + 3 * L) := by ring
      _ ≤ _ := by gcongr

end LogProfile
end QG.Cutoffs
