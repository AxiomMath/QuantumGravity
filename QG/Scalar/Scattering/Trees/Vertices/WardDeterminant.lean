import QG.Scalar.Scattering.Trees.Vertices.WardDifferentialFrame
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! First-order determinant and volume laws over the differential ring. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering.WardFrame
open QG.ScalarModel

variable {R : Type} [CommRing R]

theorem det_one_add_of_smul_squarezero (e : R) (he : e * e = 0) (M : Tensor R) :
    (1 + e • M).det = 1 + M.trace * e := by
  rw [Matrix.det_one_add_smul, pow_two, he, mul_zero, add_zero]

theorem det_perturbation (e : R) (he : e * e = 0) (g h Δ : Tensor R) (hgh : g * h = 1) :
    (g + e • Δ).det = g.det + g.det * (h * Δ).trace * e := by
  have h : g + e • Δ = g * (1 + e • (h * Δ)) := by
    simp [mul_add, ← mul_assoc, hgh]
  rw [h, Matrix.det_mul, det_one_add_of_smul_squarezero e he]
  ring

private def derivativeLift (D : WardFrame R) (i : Index) : R →+* TrivSqZeroExt R R where
  toFun x := ⟨x, D.diff i x⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [D.diff_one]
  map_add' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    exact map_add (D.diff i) x y
  map_mul' x y := by
    ext
    · rfl
    · change D.diff i (x * y) = x * D.diff i y + D.diff i x * y
      rw [D.product]
      ring

theorem diff_det (D : WardFrame R) (i : Index) (g h : Tensor R) (hgh : g * h = 1) :
    D.diff i g.det = g.det * (h * D.dMat i g).trace := by
  let L := derivativeLift D i
  let I : R →+* TrivSqZeroExt R R := (TrivSqZeroExt.inlAlgHom R R R).toRingHom
  let e : TrivSqZeroExt R R := TrivSqZeroExt.inr (1 : R)
  have he : e * e = 0 := by ext <;> simp [e]
  have hg : g.map L = g.map I + e • (D.dMat i g).map I := by
    apply Matrix.ext
    intro a b
    apply TrivSqZeroExt.ext <;> simp [I, e] <;> rfl
  have hh : g.map I * h.map I = 1 := by
    rw [← Matrix.map_mul, hgh]
    exact Matrix.map_one I (map_zero I) (map_one I)
  have hdet : ((g.map L).det).snd = (g.det * (h * D.dMat i g).trace) := by
    rw [hg, det_perturbation e he _ _ _ hh, ← Matrix.map_mul]
    have hd : (g.map I).det = I g.det := (I.map_det g).symm
    have ht : ((h * D.dMat i g).map I).trace = I (h * D.dMat i g).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
    rw [hd, ht]
    simp [I, e]
  have hd : (g.map L).det = L g.det := (L.map_det g).symm
  rw [hd] at hdet
  exact hdet

theorem diff_volume (D : WardFrame R) (i : Index) (half V : R) (hhalf : half + half = 1)
    (hV : IsUnit V) (g h : Tensor R) (gh : g * h = 1) (hg : h * g = 1)
    (hvol : V * V = -g.det) {Γ : Index → Tensor R} (hc : D.Compatible g Γ) :
    D.diff i V = (Γ i).trace * V := by
  have hdiff := congrArg (D.diff i) hvol
  simp only [D.product, map_neg, D.diff_det i g h gh] at hdiff
  rw [show - (g.det * (h * D.dMat i g).trace) = V * V * (h * D.dMat i g).trace by
    rw [hvol, neg_mul]] at hdiff
  have htr : (h * D.dMat i g).trace = (Γ i).trace + (Γ i).trace := by
    rw [hc i, mul_add, ← mul_assoc, Matrix.trace_add, Matrix.trace_mul_comm (h * (Γ i)ᵀ) g,
      ← mul_assoc, gh, one_mul, ← mul_assoc, hg, one_mul, Matrix.trace_transpose]
  rw [htr] at hdiff
  apply hV.mul_left_cancel
  calc
    V * D.diff i V = half * (D.diff i V * V + V * D.diff i V) := by
      calc
        _ = (half + half) * (V * D.diff i V) := by rw [hhalf, one_mul]
        _ = _ := by ring
    _ = V * ((Γ i).trace * V) := by
      rw [hdiff]
      calc
        _ = (half + half) * (V * ((Γ i).trace * V)) := by ring
        _ = _ := by rw [hhalf, one_mul]

end QG.Scalar.Scattering.WardFrame
