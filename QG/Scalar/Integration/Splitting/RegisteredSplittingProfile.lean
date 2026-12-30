import QG.Boson.Shear
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFloors

/-! The same fixed step determines the gap ramp, the translated occupation insertion and
the positive radial partition for `sp:I:qu:rotations`. The shell profile has support in
(1/4,1), before choosing any starts. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields

set_option autoImplicit false

variable (c : Constants)

def ramp : WickShellRamp where
  μ := (lateShear c).cut.mu
  smooth := contDiff_infty.mpr fun n => ((lateShear c).cut.smooth n).2
  zero := (lateShear c).cut.step.2.1
  one := (lateShear c).cut.step.2.2

def profile (t : ℝ) : ℝ := (lateShear c).cut.rho (2 * t)

theorem profile_spec :
    ContDiff ℝ ∞ (profile c) ∧ tsupport (profile c) ⊆ Ioo (1/4 : ℝ) 1 ∧
    (∀ t, 0 ≤ profile c t) ∧
    (∀ t > (0 : ℝ), HasSum (fun j : ℤ => profile c (2^j * t)) 1) := by
  let A := (lateShear c).cut
  refine ⟨contDiff_infty.mpr fun n => (A.smooth n).1.comp
      (by fun_prop : ContDiff ℝ n (fun t : ℝ => 2 * t)), ?_, fun t => A.positive _, ?_⟩
  · have h : tsupport (profile c) ⊆ (fun t : ℝ => 2*t) ⁻¹' tsupport A.rho := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
      exact fun _ h => subset_tsupport _ h
    intro t ht
    obtain ⟨ha, hb⟩ := A.support (h ht)
    exact ⟨by linarith only [ha], by linarith only [hb]⟩
  · intro t ht
    have he (j : ℤ) : profile c (2^j * t) = A.rho (2^j * (2*t)) := by
      change A.rho _ = A.rho _
      congr 1
      ring
    simp_rw [he]
    exact A.partition _ (by positivity)

theorem profile_edges :
    (∀ t ≤ (1/4 : ℝ), profile c t = 0) ∧
    (∀ t ≥ (1 : ℝ), profile c t = 0) := by
  constructor
  · intro t ht
    by_contra hn
    exact (not_lt.mpr ht) ((profile_spec c).2.1 (subset_tsupport _ hn)).1
  · intro t ht
    by_contra hn
    exact (not_lt.mpr ht) ((profile_spec c).2.1 (subset_tsupport _ hn)).2

def insertion (t : ℝ) : ℝ := 1 - (ramp c).μ t

theorem insertion_spec :
    ContDiff ℝ ∞ (insertion c) ∧ Antitone (insertion c) ∧
    (∀ t ≤ (1:ℝ), insertion c t = 1) ∧ (∀ t ≥ (2:ℝ), insertion c t = 0) ∧
    ∀ t, insertion c t ∈ Icc (0:ℝ) 1 := by
  have h := (lateShear c).cut.step.1
  have hm : Antitone (insertion c) :=
    fun _ _ hle => sub_le_sub_left (h hle) _
  have h₁ (t : ℝ) (ht : t ≤ 1) : insertion c t = 1 := by
    rw [insertion, (ramp c).zero _ ht, sub_zero]
  have h₂ (t : ℝ) (ht : 2 ≤ t) : insertion c t = 0 := by
    rw [insertion, (ramp c).one _ ht, sub_self]
  refine ⟨contDiff_const.sub (ramp c).smooth, hm, h₁, h₂, fun t => ?_⟩
  exact ⟨(h₂ _ (le_max_right t 2)).ge.trans (hm (le_max_left _ _)),
    (hm (min_le_left _ _)).trans (h₁ _ (min_le_right t 1)).le⟩

def occupation (r j : ℝ) : ℕ := ⌊r^2 * j^(-1/8 : ℝ)⌋₊

theorem occupation_pos {r j : ℝ} (hr : 2 ≤ r) (hj : 3 ≤ j)
    (hs : j ≤ 1 + Real.log (1 + r)) : 0 < occupation r j := by
  have hj₁ : 1 ≤ j := by linarith
  have hj₀ := zero_lt_one.trans_le hj₁
  have h : j^(1/8 : ℝ) ≤ r^2 := by
    calc
      _ ≤ j^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hj₁ (by norm_num)
      _ = j := Real.rpow_one j
      _ ≤ r^2 := by nlinarith [Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith)]
  refine Nat.floor_pos.mpr ?_
  rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg hj₀.le, ← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr h

/-- The inserted value is one through the floor and zero at and above
twice the floor, with the same smooth function on every shell. -/
theorem occupation_spec {m : ℕ} (hm : 0 < m) (a : ℕ) :
    |insertion c (a / (m : ℝ))| ≤ 1 ∧
    (a ≤ m → insertion c (a / (m : ℝ)) = 1) ∧
    (2 * m ≤ a → insertion c (a / (m : ℝ)) = 0) := by
  have h₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨_, _, h₁, h₂, hr⟩ := insertion_spec c
  exact ⟨(abs_of_nonneg (hr _).1).trans_le (hr _).2,
    fun h => h₁ _ ((div_le_one h₀).mpr (by exact_mod_cast h)),
    fun h => h₂ _ ((le_div_iff₀ h₀).mpr (by exact_mod_cast h))⟩

end QG.Scalar.Integration.RegisteredSplitting
