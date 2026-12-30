import QG.Scalar.Laboratory.Newton.Flow.NewtonLowTest
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! First variations at a fixed direction. The same low test is used
in the Taylor term, both Grams, both copies and the mass profile. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Cost of testing a localized row on a direction supported in |k| < u. -/
def newtonLowPrice (u : ℝ) (y v : Amp) : ℝ :=
  (1 + normAmp (weightAmp newtonInverseFrequency y)) * Real.sqrt u * normAmp v

theorem newton_low_price_nonneg (u : ℝ) (y v : Amp) :
    0 ≤ newtonLowPrice u y v :=
  mul_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- The strong derivative exists and has the stated bound at the
particular test. This keeps directional bounds through the chain rule. -/
def NewtonLowSlope (x v : E) (f : E → ℝ) (B : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ |fderiv ℝ f x v| ≤ B

namespace NewtonLowSlope

variable {x v : E} {f g : E → ℝ} {A B : ℝ}

theorem mono (hf : NewtonLowSlope x v f A) (h : A ≤ B) :
    NewtonLowSlope x v f B :=
  ⟨hf.1, hf.2.trans h⟩

theorem add (hf : NewtonLowSlope x v f A) (hg : NewtonLowSlope x v g B) :
    NewtonLowSlope x v (fun z => f z + g z) (A + B) := by
  have hd := hf.1.hasFDerivAt.fun_add hg.1.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, add_apply]
  exact (abs_add_le _ _).trans (add_le_add hf.2 hg.2)

theorem sub (hf : NewtonLowSlope x v f A) (hg : NewtonLowSlope x v g B) :
    NewtonLowSlope x v (fun z => f z - g z) (A + B) := by
  have hd := hf.1.hasFDerivAt.fun_sub hg.1.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, sub_apply]
  exact (abs_sub _ _).trans (add_le_add hf.2 hg.2)

theorem const_mul (hf : NewtonLowSlope x v f A) (a : ℝ) :
    NewtonLowSlope x v (fun z => a * f z) (|a| * A) := by
  have hd := hf.1.hasFDerivAt.const_mul a
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _)

theorem comp (hf : NewtonLowSlope x v f A) {p : ℝ → ℝ}
    (hp : DifferentiableAt ℝ p (f x)) (hB : |deriv p (f x)| ≤ B) :
    NewtonLowSlope x v (p ∘ f) (B * A) := by
  have hd := hp.hasDerivAt.comp_hasFDerivAt x hf.1.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul hB hf.2 (abs_nonneg _) ((abs_nonneg _).trans hB)

theorem mul (hf : NewtonLowSlope x v f A) (hg : NewtonLowSlope x v g B)
    {C D : ℝ} (hC : |f x| ≤ C) (hD : |g x| ≤ D) :
    NewtonLowSlope x v (fun z => f z * g z) (C * B + D * A) := by
  have hd := hf.1.hasFDerivAt.fun_mul hg.1.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hC hg.2 (abs_nonneg _) ((abs_nonneg _).trans hC))
    (mul_le_mul hD hf.2 (abs_nonneg _) ((abs_nonneg _).trans hD))

end NewtonLowSlope

end QG.Scalar.Laboratory
