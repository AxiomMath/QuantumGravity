import QG.Approximation.GramKernels.WeylPair
import QG.Approximation.GramKernels.CoherentStage

/-! Real test-space pairings in the Gaussian overlap, the active plane, and the actual shaped resolution. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

open QG.Oscillator

variable {ι : Type} {H : Hilbert} {A : Snapshot H} {G : FormPair}
    {x y : H.E} {z : ι → Label} {a b : Label}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m : ℕ} {h : ℝ}

def qForm (h : ℝ) (f : Slice →ₗ[ℝ] E) : FormPair :=
  LinearMap.mk₂ ℝ (fun z w : Label => -(temp h : ℂ) *
    (↑(⟪f z.1,f w.1⟫_ℝ + ⟪f z.2,f w.2⟫_ℝ) +
      Complex.I * ↑(⟪f z.1,f w.2⟫_ℝ - ⟪f z.2,f w.1⟫_ℝ)))
    (fun _ _ _ => by simp only [Prod.fst_add,Prod.snd_add,map_add,inner_add_left]; push_cast; ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_left,Complex.real_smul]
      push_cast
      ring)
    (fun _ _ _ => by simp only [Prod.fst_add,Prod.snd_add,map_add,inner_add_right]; push_cast; ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,Complex.real_smul]
      push_cast
      ring)

theorem qForm_eq (h : ℝ) (f : Slice →ₗ[ℝ] E) (a b : Label) :
    qForm h f a b = -(temp h : ℂ) *
    (↑(⟪f a.1,f b.1⟫_ℝ + ⟪f a.2,f b.2⟫_ℝ) +
      Complex.I * ↑(⟪f a.1,f b.2⟫_ℝ - ⟪f a.2,f b.1⟫_ℝ)) := rfl

theorem qForm_twist (h : ℝ) (f : Slice →ₗ[ℝ] E) (a b : Label) :
    twist (qForm h f) a b = phase h (⟪f a.1,f b.2⟫_ℝ - ⟪f a.2,f b.1⟫_ℝ) := by
  rw [twist,qForm_eq,qForm_eq,phase_temp,
    real_inner_comm (f a.1) (f b.1),real_inner_comm (f a.2) (f b.2),
    real_inner_comm (f a.1) (f b.2),real_inner_comm (f a.2) (f b.1)]
  push_cast
  congr 1
  ring

theorem qForm_diag (h : ℝ) (f : Slice →ₗ[ℝ] E) (a : Label) :
    qForm h f a a = -(temp h : ℂ) * ↑(‖f a.1‖^2 + ‖f a.2‖^2) := by
  rw [qForm_eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (f a.2) (f a.1),sub_self,Complex.ofReal_zero,mul_zero,add_zero]

def fullForm (h : ℝ) := qForm h inL2.toLinearMap

def activeForm (h : ℝ) (V : ActivePlane) := qForm h (inL2.comp V.project).toLinearMap

def projector (B : Resolution n m) : Slice →ₗ[ℝ] Coord (n+m) :=
  ⟨⟨B.project,project_add B⟩,project_smul B⟩

def siteForm (h : ℝ) (B : Resolution n m) := qForm h (projector B)

theorem fullForm_eq (h : ℝ) (z w : Label) :
    fullForm h z w = -(temp h : ℂ) *
      (↑(flat z.1 w.1 + flat z.2 w.2) + Complex.I * ↑(sigma z w)) := by
  simp only [sigma,flat_eq_inner]
  rfl

theorem activeForm_eq (h : ℝ) (V : ActivePlane) (z w : Label) :
    activeForm h V z w = fullForm h (V.pr z) (V.pr w) := rfl

end QG.Approximation
