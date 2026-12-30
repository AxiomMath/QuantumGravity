import QG.Boson.Primitive
import QG.Boson.WhiteActions

/-! The scalar sign cancels in pairs. Spatial phases cancel on the
conservation plane. The resulting equalities are intrinsic to the form. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Boson
open ScalarModel

private theorem sign_tensor (v : Amp) (k : Space3) :
    waveTensor (signAmp v) k = waveTensor v k := by
  funext x
  ext i j
  simp [waveTensor, signAmp, tt, sc]

theorem sign_kernel (c : Constants) (v : Amp) (k : Shell 3) :
    cubicKernel c (signAmp v) k = cubicKernel c v k := by
  simp [cubicKernel, sign_tensor, signAmp, tt, sc]

theorem primitive_sign (c : Constants) (cut : ShearCut) (v : Amp) :
    primitive c cut (white c.hbar (signAmp v)) = primitive c cut (white c.hbar v) := by
  have he : white c.hbar (signAmp v) = signAmp (white c.hbar v) := by
    funext k i
    by_cases hi : i = sc <;> simp [white, signAmp, hi]
  simp only [primitive, he, cutDensity, sign_kernel]

private theorem space_plane (x : Space3) (a b d : Component) (K : Shell 3 → ℂ)
    (f g h : Amp) (p : Space3 × Space3) :
    spinTriple a b d K (spaceAmp x f) (spaceAmp x g) (spaceAmp x h) p =
    spinTriple a b d K f g h p := by
  let Z (k : Space3) := Complex.exp (-Complex.I * (⟪x,k⟫_ℝ : ℂ))
  have he : Z p.1 * Z p.2 * Z (-p.1-p.2) = 1 := by
    simp only [Z, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← inner_add_right]
    simp [show p.1 + p.2 + (-p.1-p.2) = 0 by abel]
  calc
    _ = (Z p.1 * Z p.2 * Z (-p.1-p.2)) * spinTriple a b d K f g h p := by
      simp only [Z, spinTriple, spaceAmp]
      ring
    _ = _ := by rw [he, one_mul]

namespace Shear
variable {c : Constants} (a : Shear c)

def Invariant (O : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) : Prop :=
  ∀ d u, a.A (O d) (O u) (O u) = a.A d u u

private theorem diagonal_invariant (O : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace)
    (h : ∀ u, a.A (O u) (O u) (O u) = a.A u u u) : a.Invariant O := by
  intro d u
  apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
  let F := fun v => a.A v v v
  have h₁ := (congrArg F (map_add O d u)).symm.trans (h (d+u))
  have h₂ := (congrArg F (map_sub O d u)).symm.trans (h (d-u))
  exact (a.even (O d) (O u)).symm.trans ((congrArg₂ (· - ·)
    (congrArg₂ (· + ·) h₁ h₂) (congrArg (2 * ·) (h d))).trans (a.even d u))

theorem sign_invariant : a.Invariant signFrame := by
  apply a.diagonal_invariant
  intro u
  exact (a.diag_of_ae (white_congr c.hbar (signFrame_rep u))).symm.trans
    ((primitive_sign c a.cut (frameRep u)).trans (a.diagonal u))

theorem space_invariant (x : Space3) : a.Invariant (spaceFrame x) := by
  intro d u
  refine (a.eval _ _ _).trans (Eq.trans ?_ (a.eval _ _ _).symm)
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  apply (spinTriple_congr_ae _ _ _ _ (spaceFrame_rep x d) (spaceFrame_rep x u)
    (spaceFrame_rep x u)).trans
  exact ae_of_all _ (space_plane x _ _ _ _ _ _ _)

end Shear
end QG.Boson
