import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightScale

/-! Polynomial prices and errors faster than every inverse power at a
fixed stage. The exponents may depend on the stage, but the bounds
are uniform on its entire tail. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab

set_option autoImplicit false

def PolynomialPrice (f : ℕ → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, |f j| ≤ (j : ℝ)^d

def RapidError (f : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, |f j| ≤ (j : ℝ)^(-(N : ℤ))

variable {f g : ℕ → ℝ}

theorem PolynomialPrice.bound (hf : PolynomialPrice f) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, f j ≤ (j : ℝ)^d := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, hd.mono fun _ h => (le_abs_self _).trans h⟩

theorem RapidError.bound (hf : RapidError f) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, f j ≤ (j : ℝ)^(-(N : ℤ)) :=
  (hf N).mono fun _ h => (le_abs_self _).trans h

theorem PolynomialPrice.const (C : ℝ) : PolynomialPrice (fun _ => C) := by
  exact ⟨1, by simpa only [pow_one] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |C|⟩

theorem PolynomialPrice.monomial (d : ℕ) : PolynomialPrice (fun j => (j : ℝ)^d) :=
  ⟨d, Eventually.of_forall fun j => (abs_of_nonneg (by positivity : 0 ≤ (j : ℝ)^d)).le⟩

theorem PolynomialPrice.mul (hf : PolynomialPrice f) (hg : PolynomialPrice g) :
    PolynomialPrice (fun j => f j * g j) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a+b, ?_⟩
  filter_upwards [ha,hb] with j h₁ h₂
  rw [abs_mul, pow_add]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)

theorem PolynomialPrice.pow (hf : PolynomialPrice f) (k : ℕ) :
    PolynomialPrice (fun j => (f j)^k) := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨d*k, ?_⟩
  filter_upwards [hd] with j h
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem PolynomialPrice.add (hf : PolynomialPrice f) (hg : PolynomialPrice g) :
    PolynomialPrice (fun j => f j + g j) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, ?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 2] with j h₁ h₂ hj
  have h : 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have h' : 1 ≤ (j : ℝ) := by linarith
  refine (abs_add_le _ _).trans ((add_le_add
    (h₁.trans (pow_le_pow_right₀ h' (le_max_left a b)))
    (h₂.trans (pow_le_pow_right₀ h' (le_max_right a b)))).trans ?_)
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem PolynomialPrice.logScale : PolynomialPrice (fun j => 1 + Real.log (physicalS j)) := by
  have h : PolynomialPrice (fun j => (j : ℝ)) := by
    simpa only [pow_one] using monomial 1
  simpa only [physicalS, Real.log_pow] using (const 1).add (h.mul (const (Real.log 2)))

theorem RapidError.invScale : RapidError (fun j => (physicalS j)⁻¹) := by
  intro N
  filter_upwards [eventually_rapid_scale N] with j h
  rwa [abs_of_nonneg (by unfold physicalS; positivity : 0 ≤ (physicalS j)⁻¹)]

theorem RapidError.mul_left (hf : RapidError f) (hg : PolynomialPrice g) :
    RapidError (fun j => g j * f j) := by
  obtain ⟨d, hd⟩ := hg
  intro N
  filter_upwards [hd, hf (d+N), eventually_ge_atTop 1] with j h₁ h₂ hj
  have hj' : 0 < (j : ℝ) := by positivity
  rw [abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← zpow_natCast, ← zpow_add₀ hj'.ne']
  congr 1
  omega

theorem RapidError.mul_right (hf : RapidError f) (hg : PolynomialPrice g) :
    RapidError (fun j => f j * g j) := by
  simpa only [mul_comm] using hf.mul_left hg

theorem RapidError.add (hf : RapidError f) (hg : RapidError g) :
    RapidError (fun j => f j + g j) := by
  intro N
  filter_upwards [hf (N+1), hg (N+1), eventually_ge_atTop 2] with j h₁ h₂ hj
  have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₀ : 0 < (j : ℝ) := by positivity
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hj' (zpow_pos hj₀ _).le).trans_eq ?_
  nth_rw 1 [← zpow_one (j : ℝ)]
  rw [← zpow_add₀ hj₀.ne']
  congr 1
  omega

theorem RapidError.sqrt (hf : RapidError f) : RapidError (fun j => Real.sqrt (f j)) := by
  intro N
  filter_upwards [hf (N*2), eventually_ge_atTop 1] with j h hj
  have hj' : 0 < (j : ℝ) := by positivity
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  refine ⟨(zpow_pos hj' _).le, ((le_abs_self _).trans h).trans_eq ?_⟩
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

theorem RapidError.sq (hf : RapidError f) : RapidError (fun j => (f j)^2) := by
  have hg : PolynomialPrice f := ⟨0, by simpa using hf 0⟩
  simpa only [pow_two] using hf.mul_right hg

end QG.Scalar.Measurements.Laboratory
