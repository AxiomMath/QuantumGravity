import QG.Boson.Primitive

/-! Exact trace subtraction and the deterministic shift cocycle. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Boson
open ScalarModel

section Algebra
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : RealTrilinear E)

private def quadratic (d : E) := (3 : ℝ) • A d
private def drift (d : E) := (3 : ℝ) • A d d

private theorem quadratic_apply (d u v : E) :
    quadratic A d u v = 3 * A d u v := rfl

private theorem quadratic_add (d e u v : E) :
    quadratic A (d+e) u v = quadratic A d u v + quadratic A e u v := by
  simp only [quadratic_apply, map_add, add_apply, mul_add]

private theorem quadratic_symm (h₂ : ∀ u v w, A u v w = A u w v) (d u v : E) :
    quadratic A d u v = quadratic A d v u := by rw [quadratic_apply, quadratic_apply, h₂ d u v]

private theorem quadratic_hs (d : E) (b : ℕ → E)
    (h : Summable (fun ij : ℕ × ℕ => A d (b ij.1) (b ij.2) ^ 2)) :
    Summable (fun ij : ℕ × ℕ => quadratic A d (b ij.1) (b ij.2) ^ 2) := by
  simp only [quadratic_apply, mul_pow]
  exact h.mul_left _

private theorem shifted_coeff (h₁ : ∀ u v w, A u v w = A v u w)
    (h₂ : ∀ u v w, A u v w = A u w v) (d e u : E) :
    quadratic A (d+e) u u + drift A (d+e) u + A (d+e) (d+e) (d+e) =
      (quadratic A d u u + (drift A d + (2 : ℝ) • quadratic A d e) u +
        (A d d d + drift A d e + quadratic A d e e)) +
      (quadratic A e u u + drift A e u + A e e e) := by
  simp only [quadratic_apply, drift, add_apply, smul_apply, smul_eq_mul, map_add]
  rw [h₂ d d e, h₁ e d d, h₁ e d e, h₁ e d u, h₂ e e d, h₁ e d e]
  ring

end Algebra

namespace Shear
variable {c : Constants} (a : Shear c)

def form (d : realFrameSpace) : WickForm where
  B := quadratic a.A d
  L := drift a.A d
  r := a.A d d d
  symm := quadratic_symm a.A a.swap₂ d
  hs b := quadratic_hs a.A d b (a.hs b d).1

theorem form_B (d u v : realFrameSpace) : (a.form d).B u v = 3 * a.A d u v := rfl
theorem form_L (d u : realFrameSpace) : (a.form d).L u = 3 * a.A d d u := rfl
theorem form_r (d : realFrameSpace) : (a.form d).r = a.A d d d := rfl

set_option maxHeartbeats 750000 in
theorem poly_add (b : WhiteBasis) (d e : realFrameSpace) (n : ℕ) (x : Fin n → ℝ) :
    (a.form (d+e)).poly b n x =
      ((a.form d).translated e).poly b n x + (a.form e).poly b n x := by
  simp only [WickForm.poly_eq, WickForm.translated]
  have hc := shifted_coeff a.A a.swap₁ a.swap₂ d e (assemble b x)
  have hb (i : Fin n) : (a.form (d+e)).B (b i.val) (b i.val) =
      (a.form d).B (b i.val) (b i.val) + (a.form e).B (b i.val) (b i.val) :=
    quadratic_add a.A d e _ _
  simp_rw [hb, Finset.sum_add_distrib]
  rw [show (a.form (d+e)).B (assemble b x) (assemble b x) +
      (a.form (d+e)).L (assemble b x) + (a.form (d+e)).r =
    ((a.form d).B (assemble b x) (assemble b x) +
      ((a.form d).L + (2 : ℝ) • (a.form d).B e) (assemble b x) +
      ((a.form d).r + (a.form d).L e + (a.form d).B e e)) +
    ((a.form e).B (assemble b x) (assemble b x) +
      (a.form e).L (assemble b x) + (a.form e).r) from hc]
  ring

set_option maxHeartbeats 500000 in
private theorem polynomial_increment (d u : realFrameSpace) :
    a.A (u+d) (u+d) (u+d) - a.A u u u = (a.form d).B u u + (a.form d).L u + (a.form d).r := by
  have h (x y z w : ℝ) : x + y + z + w - x = y + z + w := by ring
  exact (congrArg (· - a.A u u u) (a.expand u d)).trans (h _ _ _ _)

set_option maxHeartbeats 600000 in
theorem wickDifference_eq (b : WhiteBasis) (z : Label) {n : ℕ} (x : Fin n → ℝ) :
    wickDifference c a.cut (frame b) z x = (a.form (shift (amplitude c.hbar z))).poly b n x := by
  let d := shift (amplitude c.hbar z)
  have hd := white_shift_rep c.quantum z
  have hu := white_congr c.hbar (frameRep_assemble b x)
  rw [WickForm.poly_eq]
  unfold wickDifference
  dsimp only
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl ?_)
  · exact (congrArg₂ (· - ·) (a.diag_add hu hd) (a.diag_of_ae hu)).trans
      (a.polynomial_increment d (assemble b x))
  intro i _
  exact (congrArg (· / 2) (a.centered hd (u := b i.val) EventuallyEq.rfl)).trans
    (show 6 * a.A d (b i.val) (b i.val) / 2 = (a.form d).B (b i.val) (b i.val) by
      rw [a.form_B]; ring)

end Shear
end QG.Boson
