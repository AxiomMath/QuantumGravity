import QG.Scalar.Scattering.Trees.Vertices.CoeffLinear
import QG.Scalar.Scattering.Trees.Vertices.CoeffProduct
import QG.Scalar.Scattering.Trees.Vertices.CoeffSpatial
import QG.Scalar.Scattering.Trees.Vertices.ActionSmooth

/-! The square-free subset convolution for the Christoffel symbols. -/

noncomputable section
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem coefficient_sub (A : Finset ι) {f g : (ι → ℝ) → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient A (fun t => f t - g t) = coefficient A f - coefficient A g := by
  apply eq_sub_of_add_eq
  rw [← coefficient_add A (hf.sub hg) hg]
  simp

private theorem coefficient_half (A : Finset ι) {f : (ι → ℝ) → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    coefficient A (fun t => f t / 2) = coefficient A f / 2 := by
  have hhalf := hf.div_const (2 : ℂ)
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_two, ← coefficient_add A hhalf hhalf]
  congr 1
  funext t
  ring

/-- The Christoffel coefficients convolve inverse-metric entries with spatial
 derivatives of metric coefficients. -/
theorem coefficient_christoffel (A : Finset ι) {G : (ι → ℝ) → Four → CTensor} {X : Four}
    (hG : ContDiffAt ℝ ∞ (Function.uncurry G) (0, X)) (hdet : (G 0 X).det ≠ 0)
    (a i j : Index) :
    coefficient A (fun t => christoffel (G t) X a i j) =
      (∑ b, ∑ B ∈ A.powerset, coefficient B (fun t => ((G t X)⁻¹) a b) *
        (complexD (fun Y => coefficient (A \ B) (fun t => G t Y b j)) i X +
          complexD (fun Y => coefficient (A \ B) (fun t => G t Y b i)) j X -
          complexD (fun Y => coefficient (A \ B) (fun t => G t Y i j)) b X)) / 2 := by
  let inverseEntry (b : Index) (t : ι → ℝ) := ((G t X)⁻¹) a b
  let D (r s k : Index) (t : ι → ℝ) := complexD (fun Y => G t Y r s) k X
  let derivatives (b : Index) (t : ι → ℝ) := D b j i t + D b i j t - D i j b t
  have hslice : ContDiffAt ℝ ∞ (fun t => G t X) 0 :=
    hG.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hinverse (b : Index) : ContDiffAt ℝ ∞ (inverseEntry b) 0 :=
    smooth_matrix_entry (smooth_matrix_inv hslice hdet) a b
  have hentry (r s : Index) : ContDiffAt ℝ ∞ (Function.uncurry fun t Y => G t Y r s) (0, X) :=
    smooth_matrix_entry hG r s
  have hD (r s k : Index) : ContDiffAt ℝ ∞ (D r s k) 0 :=
    (smooth_complexD (hentry r s) k).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hderivatives (b : Index) : ContDiffAt ℝ ∞ (derivatives b) 0 :=
    ((hD b j i).add (hD b i j)).sub (hD i j b)
  have hterm (b : Index) : ContDiffAt ℝ ∞ (fun t => inverseEntry b t * derivatives b t) 0 :=
    (hinverse b).mul (hderivatives b)
  have hcoeffD (S : Finset ι) (r s k : Index) : coefficient S (D r s k) =
      complexD (fun Y => coefficient S (fun t => G t Y r s)) k X :=
    coefficient_complexD S _ k (hentry r s)
  change coefficient A (fun t => (∑ b, inverseEntry b t * derivatives b t) / 2) = _
  rw [coefficient_half A (ContDiffAt.sum fun b _ => hterm b)]
  apply congrArg (fun z : ℂ => z / 2)
  rw [coefficient_sum A Finset.univ (fun b t => inverseEntry b t * derivatives b t) (fun b _ => hterm b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coefficient_mul A (hinverse b) (hderivatives b)]
  refine Finset.sum_congr rfl fun B _ => ?_
  change coefficient B (inverseEntry b) *
    coefficient (A \ B) (fun t => D b j i t + D b i j t - D i j b t) = _
  rw [coefficient_sub (A \ B) ((hD b j i).add (hD b i j)) (hD i j b),
    coefficient_add (A \ B) (hD b j i) (hD b i j), hcoeffD, hcoeffD, hcoeffD]

end QG.Scalar.Scattering
