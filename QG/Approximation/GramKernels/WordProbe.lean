import QG.Approximation.GramKernels.Snapshot

/-! A finite script of displacements and fields. The scalar data are linear and ordered quadratic coefficients of the Weyl exponential. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

abbrev Script (ι : Type) := List (Bool × ι)

abbrev Scores (ι : Type) := (ι → ℂ) × (ι → ι → ℂ)

namespace Script

variable {ι : Type} {w : Script ι} {i : ι} {u v : Scores ι}

def pulse (z : ι → Label) : Bool × ι → Pulse
  | (false,i) => .move (z i)
  | (true,i) => .field (z i)

def play (w : Script ι) (z : ι → Label) := w.map (pulse z)

def turn (u : Scores ι) (i : ι) (t : ℝ) : Scores ι :=
  (fun j => u.1 j + 2 * t * u.2 i j, u.2)

def scale (u : Scores ι) (i : ι) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * u.1 i + (t : ℂ)^2 * u.2 i i)

def insert (i : ι) (f : Scores ι → ℂ) (u : Scores ι) (t : ℝ) :=
  scale u i t * f (turn u i t)

/-- A field is the infinitesimal generator, so it uses 1/i times the derivative. -/
def test : Script ι → Scores ι → ℂ
  | [], _ => 1
  | (false,i) :: w, u => insert i (test w) u 1
  | (true,i) :: w, u => -Complex.I * deriv (insert i (test w) u) 0

@[simp] theorem turn_zero (u : Scores ι) (i) : turn u i 0 = u := by
  simp [turn]

@[simp] theorem insert_zero (i : ι) (f : Scores ι → ℂ) (u : Scores ι) :
    insert i f u 0 = f u := by simp [insert,scale]

theorem turn_add (u v : Scores ι) (i) (t) : turn (u+v) i t = turn u i t + turn v i t := by
  refine Prod.ext ?_ rfl
  funext a
  simp [turn]
  ring

theorem scale_add (u v : Scores ι) (i) (t) : scale (u+v) i t = scale u i t * scale v i t := by
  simp only [scale,Prod.fst_add,Prod.snd_add,Pi.add_apply,← Complex.exp_add]
  congr 1
  ring

theorem test_zero (w : Script ι) : test w 0 = if ∀ a ∈ w, a.1 = false then 1 else 0 := by
  classical
  induction w with
  | nil => simp [test]
  | cons a w ih =>
    obtain ⟨b,i⟩ := a
    have h : insert i (test w) 0 = fun _ => test w 0 := by
      funext t
      simp only [insert,scale,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,mul_zero,add_zero,
        Complex.exp_zero,one_mul]
      congr 1
      exact Prod.ext (funext fun j => by simp [turn]) rfl
    cases b
    · simp [test,h,ih]
    simp [test,h]

end Script
end QG.Approximation
