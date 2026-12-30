import QG.Scalar.Scattering.Trees.Expansion.FastTreeWhite
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! The contraction of the white shear on the three screened plane fibres. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests
open private screenCoordinate_conj from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

private theorem fastTreeScreen_sum {p : Space3} (hp : p ≠ 0) {f : Fibre}
    (hf : Screen p f) (a : Component) : ∑ b, f b * screenCoordinate b p a = f a :=
  congrFun (Geometry.radialMeshFibreProjection_eq_of_screen hp hf) a

private theorem fastTreeScreen_conj_sum {p : Space3} (hp : p ≠ 0) {f : Fibre}
    (hf : Screen p f) (a : Component) : ∑ b, conj (f b) * screenCoordinate b p a = conj (f a) := by
  simpa only [map_sum, map_mul, screenCoordinate_conj] using
    congrArg (starRingEnd ℂ) (fastTreeScreen_sum hp hf a)

private theorem fastTreeShear_contract (c : Constants) (z : Space3 × Space3)
    (h₀ : z.1 ≠ 0) (h₁ : z.2 ≠ 0) (h₂ : z.1 + z.2 ≠ 0)
    (f g u : Fibre) (hf : Screen z.1 f) (hg : Screen z.2 g)
    (hu : Screen (z.1 + z.2) u) :
    (∑ x : Component, ∑ y : Component, ∑ d : Component,
      fastTreeShear c x y d z * conj (f x) * conj (g y) * u d) =
    (6 / ((c.hbar : ℂ) * Real.sqrt 2)) *
      ∑ s : Spins 3, fastTreeWhite c s z * conj (f (s 0)) * conj (g (s 1)) * u (s 2) := by
  let C : ℂ := 6 / ((c.hbar : ℂ) * Real.sqrt 2)
  let K := fun s : Spins 3 => fastTreeWhite c s z
  let F := fun (s : Spins 3) (x : Component) => conj (f x) * screenCoordinate x z.1 (s 0)
  let G := fun (s : Spins 3) (y : Component) => conj (g y) * screenCoordinate y z.2 (s 1)
  let U := fun (s : Spins 3) (d : Component) => u d * screenCoordinate d (z.1 + z.2) (s 2)
  let P (s : Spins 3) (x y d : Component) := K s * F s x * G s y * U s d
  calc
    _ = C * ∑ x, ∑ y, ∑ d, ∑ s, P s x y d := by
      simp only [fastTreeShear, C, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp only [P, K, F, G, U]
      ring
    _ = C * ∑ x, ∑ y, ∑ s, ∑ d, P s x y d := by
      apply congrArg (fun t : ℂ => C * t)
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = C * ∑ x, ∑ s, ∑ y, ∑ d, P s x y d := by
      apply congrArg (fun t : ℂ => C * t)
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = C * ∑ s, ∑ x, ∑ y, ∑ d, P s x y d := by rw [Finset.sum_comm]
    _ = C * ∑ s, K s * (∑ x, F s x) * (∑ y, G s y) * (∑ d, U s d) := by
      apply congrArg (fun t : ℂ => C * t)
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [P, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      simp only [C, K, F, G, U, fastTreeScreen_conj_sum h₀ hf, fastTreeScreen_conj_sum h₁ hg,
        fastTreeScreen_sum h₂ hu]

private theorem fastTreeTurn_rotate (f : Amp) (p : Space3) (a : Component) :
    rotateScalar f p a = fastTreeTurn a * f p a := by
  by_cases h : a = sc <;> simp [rotateScalar, signAmp, undoScalar, fastTreeTurn, h]

/-- Testing the white shear on the daughter screens and the parent screen gives the
conjugate of the polarized ordered shear integrand with its radial cutoff. -/
theorem fastTreeShear_plane (c : Constants) (cut : ShearCut) (z : Space3 × Space3)
    (h₀ : z.1 ≠ 0) (h₁ : z.2 ≠ 0) (h₂ : z.1 + z.2 ≠ 0)
    (f g u : Amp) (hf : Screen z.1 (f z.1)) (hg : Screen z.2 (g z.2))
    (hu : Screen (z.1 + z.2) (u (z.1 + z.2))) :
    (Real.sqrt 2 : ℂ) * (cut.weight (planeTriple z) : ℂ) *
      (∑ x : Component, ∑ y : Component, ∑ d : Component,
        fastTreeShear c x y d z * conj (f z.1 x) * conj (g z.2 y) * u (z.1 + z.2) d) =
      conj ((6 / (c.hbar : ℂ)) * ∑ a : Spins 3,
        spinTriple (a 0) (a 1) (a 2)
          (fun k => (fastShear_kernel c cut k a + conj (fastShear_kernel c cut (-k) a)) / 2)
          (rotateScalar f) (rotateScalar g) (realMate (rotateScalar u)) z) := by
  rw [fastTreeShear_contract c z h₀ h₁ h₂ _ _ _ hf hg hu, ← mul_assoc]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hnorm : (Real.sqrt 2 : ℂ) * (cut.weight (planeTriple z) : ℂ) *
      (6 / ((c.hbar : ℂ) * Real.sqrt 2)) = 6 / (c.hbar : ℂ) * (cut.weight (planeTriple z) : ℂ) := by
    rw [mul_right_comm, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hs]
  rw [hnorm]
  have hcut : cut.weight (-planeTriple z) = cut.weight (planeTriple z) := by
    simp [ShearCut.weight]
  have hparent : -(-z.1 - z.2) = z.1 + z.2 := by abel
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, map_sum, spinTriple,
    fastShear_kernel, hcut, map_add, Complex.conj_conj, realMate, hparent,
    fastTreeTurn_rotate, fastTreeWhite, mul_assoc]
  apply congrArg (fun t : ℂ => (6 / (c.hbar : ℂ)) * t)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end QG.Scalar.Scattering
