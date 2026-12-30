import QG.Scalar.Integration.Splitting.RegisteredSplittingProfile
import QG.Scalar.Scattering.Products.PoleRotation

/-! Use the actual calibrated radial stages for both splitting colours.
The minimum admissible stage can be fixed before continuation. No
exponent is dropped between the first live shell and the iterated
energy and colour limits. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Canonical.RadialDelay

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {N : ℕ} {c : Constants}

/-- The stage bound only concerns shells selected in `sp:I:qu:rotations`. This is enough
for an arbitrary shear floor, including pre-trial dyads. -/
def StageBound (c : Constants) (W : Windows) (j₀ : ℕ) : Prop :=
  ∀ k ≥ (lateShear c).cut.first, j₀ ≤ W.stage (2^k) →
    (W.stage (2^k) : ℝ) ≤ 1 + Real.log (1+(2:ℝ)^k)

theorem stageBound_of_global {W : Windows} {j₀ : ℕ} (hj : 3 < j₀)
    (h : ∀ t, 3 < W.stage t → (W.stage t : ℝ) ≤ 1 + Real.log (1+t)) :
    StageBound c W j₀ :=
  fun _ _ hk => h _ (hj.trans_le hk)

theorem stageBound_of_trial {W : Windows} {first : ℕ}
    (h : ∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r))
    {j₀ : ℕ} (h₀ : W.stage (2^first) < j₀) : StageBound c W j₀ := by
  intro k _ hk
  apply h
  exact le_of_not_gt fun hlt => (not_le.mpr h₀) (hk.trans (W.increasing hlt.le))

/-- Choose this bound from the pole floor and the previous stage
requirements. It imposes no condition on future radii. -/
theorem exists_minimum (floor : ℕ) :
    ∃ j : ℕ, 3 < j ∧ ∀ j₀ ≥ j, ∀ W : Windows, StageBound c W j₀ →
    ∃ d ≥ floor, ∀ k, d ≤ k ↔ (lateShear c).cut.first ≤ k ∧ j₀ ≤ W.stage (2^k) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 + Real.log (1+(2:ℝ)^floor))
  refine ⟨max 4 j, (by omega), ?_⟩
  intro j₀ hj₀ W hs
  have ht : Tendsto (fun k : ℕ => W.stage (2^k)) atTop atTop :=
    W.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have he := ((eventually_ge_atTop (lateShear c).cut.first).and
    (ht.eventually_ge_atTop j₀)).exists
  let d := Nat.find he
  obtain ⟨hd₁, hd₂⟩ := Nat.find_spec he
  refine ⟨d, ?_, fun k => ⟨fun h => ⟨hd₁.trans h,
    hd₂.trans (W.increasing (pow_le_pow_right₀ (by norm_num) h))⟩,
    fun h => Nat.find_min' he h⟩⟩
  by_contra! h
  have hlog := Real.log_le_log (by positivity : 0 < 1+(2:ℝ)^d)
    (add_le_add_right (pow_le_pow_right₀ (by norm_num) h.le) 1)
  have hj' : (j : ℝ) ≤ W.stage (2^d) :=
    Nat.cast_le.mpr (((le_max_right 4 j).trans hj₀).trans hd₂)
  have hsd := hs d hd₁ hd₂
  linarith only [hlog, hj, hj', hsd]

/-- The full chronological window, with the occupation profile fixed
before the operator and the prescribed physical transfer widths. -/
structure Scheduled (W : Windows) (j₀ : ℕ) (w : SplittingWindows N c) : Prop where
  start : ∀ k, w.d ≤ k ↔ (lateShear c).cut.first ≤ k ∧ j₀ ≤ W.stage (2^k)
  index : ∀ n, w.J n = W.stage (2^(w.d+n))
  cap : ∀ n, w.cap n = 2 * occupation ((2:ℝ)^(w.d+n)) (w.J n)
  value : ∀ n a, w.F n a =
    insertion c (a / (occupation ((2:ℝ)^(w.d+n)) (w.J n) : ℝ))
  energy : w.C₁ = 2*c.hbar + 1
  square : w.C₂ = 2*c.hbar^2 + 1

theorem windows (C : WickVertexCubeFamily N) {W : Windows} {j₀ d : ℕ}
    (hj : 3 < j₀) (hs : StageBound c W j₀)
    (hd : ∀ k, d ≤ k ↔ (lateShear c).cut.first ≤ k ∧ j₀ ≤ W.stage (2^k)) :
    ∃ w : SplittingWindows N c, w.d = d ∧ Scheduled W j₀ w := by
  let r (n : ℕ) := (2:ℝ)^(d+n)
  let J (n : ℕ) := (W.stage (r n) : ℝ)
  have hJ (n : ℕ) : 3 ≤ J n ∧ J n ≤ 1 + Real.log (1+r n) := by
    obtain ⟨ha, hb⟩ := (hd _).mp (Nat.le_add_right d n)
    refine ⟨?_, hs _ ha hb⟩
    change (3 : ℝ) ≤ (W.stage (r n) : ℝ)
    exact_mod_cast (show 3 ≤ W.stage (r n) from hj.le.trans hb)
  have hL (n : ℕ) : 0 < wickVertexDyadicStageLength (J n) := by
    have hlog := Real.log_nonneg (show 1 ≤ J n by linarith [(hJ n).1])
    unfold wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.log (J n) by linarith)]
  have hmin := ((lateShear_spec c).2.1).trans ((hd d).mp le_rfl).1
  have hr (n : ℕ) : 2 ≤ r n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ d+n)
  let m (n : ℕ) := occupation (r n) (J n)
  have hm (n : ℕ) : 0 < m n := occupation_pos (hr n) (hJ n).1 (hJ n).2
  choose I hI hU using fun n => wickVertexShellCover C.positive
    (show 0 < r n by linarith [hr n]) (hL n)
  let w : SplittingWindows N c :=
    { d := d
      J := J
      stage := hJ
      I := I
      cap := fun n => 2 * m n
      F := fun n a => insertion c (a / (m n : ℝ))
      bounded := fun n a => (occupation_spec c (hm n) a).1
      cutoff := fun n a ha => (occupation_spec c (hm n) a).2.2 ha.le
      C₁ := 2*c.hbar + 1
      C₂ := 2*c.hbar^2 + 1
      energy := le_add_of_nonneg_right zero_le_one
      square := le_add_of_nonneg_right zero_le_one
      meets := hI
      covers := hU }
  exact ⟨w, rfl, hd, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩

end QG.Scalar.Integration.RegisteredSplitting
