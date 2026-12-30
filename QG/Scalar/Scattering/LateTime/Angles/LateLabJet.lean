import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Prod

/-! Pointwise first derivative prices in the moving rest chart. A map
of momenta needs a derivative bound. A scalar factor in the integral
needs the same bound on its value and on its derivative. -/

noncomputable section
open Filter ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : X} {B C : ℝ}

def LateMotion (f : X → Y) (x : X) (B : ℝ) : Prop :=
  ContDiffAt ℝ 1 f x ∧ ‖fderiv ℝ f x‖ ≤ B

def LateLabJet (f : X → ℂ) (x : X) (B : ℝ) : Prop :=
  ContDiffAt ℝ 1 f x ∧ ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B

theorem LateMotion.mono {f : X → Y} (h : LateMotion f x B) (h' : B ≤ C) :
    LateMotion f x C := ⟨h.1,h.2.trans h'⟩

theorem LateMotion.linear (L : X →L[ℝ] Y) (x : X) : LateMotion L x ‖L‖ :=
  ⟨L.contDiff.contDiffAt,by rw [L.hasFDerivAt.fderiv]⟩

theorem LateMotion.comp {f : Y → Z} {g : X → Y}
    (hg : LateMotion g x C) (hf : LateMotion f (g x) B) :
    LateMotion (fun z => f (g z)) x (B*C) := by
  refine ⟨hf.1.comp x hg.1,?_⟩
  change ‖fderiv ℝ (f ∘ g) x‖ ≤ _
  rw [fderiv_comp x (hf.1.differentiableAt one_ne_zero) (hg.1.differentiableAt one_ne_zero)]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul hf.2 hg.2 (norm_nonneg _) ((norm_nonneg _).trans hf.2))

theorem LateMotion.prod {f : X → Y} {g : X → Z} (hf : LateMotion f x B)
    (hg : LateMotion g x B) : LateMotion (fun y => (f y,g y)) x B := by
  refine ⟨hf.1.prodMk hg.1,?_⟩
  rw [(hf.1.differentiableAt one_ne_zero).fderiv_prodMk
    (hg.1.differentiableAt one_ne_zero),opNorm_prod,Prod.norm_def]
  exact max_le hf.2 hg.2

namespace LateLabJet

variable {f g : X → ℂ}

theorem mono (h : LateLabJet f x B) (h' : B ≤ C) : LateLabJet f x C :=
  ⟨h.1,h.2.1.trans h',h.2.2.trans h'⟩

theorem congr (h : LateLabJet f x B) (he : g =ᶠ[𝓝 x] f) : LateLabJet g x B :=
  ⟨h.1.congr_of_eventuallyEq he,by rw [he.eq_of_nhds]; exact h.2.1,
    by rw [he.fderiv_eq]; exact h.2.2⟩

theorem zero (h : f =ᶠ[𝓝 x] fun _ => 0) (hB : 0 ≤ B) : LateLabJet f x B := by
  refine congr (f := fun _ => 0) ⟨contDiffAt_const,?_,?_⟩ h
  · simpa only [norm_zero] using hB
  · simpa only [fderiv_const_apply,norm_zero] using hB

theorem comp {F : Y → ℂ} {u : X → Y} (hu : LateMotion u x C)
    (h : LateLabJet F (u x) B) (hC : 1 ≤ C) : LateLabJet (fun z => F (u z)) x (B*C) := by
  have h' : LateMotion F (u x) B := ⟨h.1,h.2.2⟩
  have H := hu.comp h'
  exact ⟨H.1,h.2.1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h.2.1) hC),H.2⟩

theorem mul (hf : LateLabJet f x B) (hg : LateLabJet g x C) :
    LateLabJet (fun y => f y * g y) x (2*B*C) := by
  have hB := (norm_nonneg _).trans hf.2.1
  have hC := (norm_nonneg _).trans hg.2.1
  refine ⟨hf.1.mul hg.1,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hf.2.1 hg.2.1 (norm_nonneg _) hB).trans (by nlinarith)
  rw [fderiv_fun_mul (hf.1.differentiableAt one_ne_zero)
    (hg.1.differentiableAt one_ne_zero),two_mul,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul hf.2.1 hg.2.2 (norm_nonneg _) hB)
    (by rw [mul_comm]; exact mul_le_mul hf.2.2 hg.2.1 (norm_nonneg _) hB)

theorem sum {ι : Type*} [Fintype ι] {F : ι → X → ℂ} (h : ∀ i, LateLabJet (F i) x B) :
    LateLabJet (fun y => ∑ i, F i y) x (Fintype.card ι * B) := by
  have hu : ∑ _ : ι, B = Fintype.card ι * B := by simp [nsmul_eq_mul]
  refine ⟨ContDiffAt.sum (fun i _ => (h i).1),?_,?_⟩
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (h i).2.1)).trans_eq hu)
  rw [fderiv_fun_sum (fun i _ => (h i).1.differentiableAt one_ne_zero)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (h i).2.2)).trans_eq hu)

end LateLabJet

end QG.Scalar.Scattering
