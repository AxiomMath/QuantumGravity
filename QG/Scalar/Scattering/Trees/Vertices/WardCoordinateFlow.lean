import QG.Scalar.Scattering.Trees.Vertices.WardDensity
import QG.Scalar.Scattering.Trees.Vertices.WardDeterminant

/-! The exact label-square-zero coordinate variation on the finite jets. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering.WardJet
open QG.ScalarModel

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem supportedAt_add {a : ι} {f g : WardJet ι} (hf : SupportedAt a f) (hg : SupportedAt a g) :
    SupportedAt a (f + g) := by intro B hB; simp [hf B hB, hg B hB]

theorem supportedAt_sum {a : ι} {τ : Type} (s : Finset τ) (f : τ → WardJet ι)
    (hf : ∀ t ∈ s, SupportedAt a (f t)) : SupportedAt a (∑ t ∈ s, f t) := by
  intro B hB
  rw [sum_apply]
  exact Finset.sum_eq_zero fun t ht => hf t ht B hB

def labelMonomial (a : ι) : WardJet ι := fun B => if B = {a} then 1 else 0

theorem labelMonomial_supported (a : ι) : SupportedAt a (labelMonomial a) := by
  intro B hB
  have hh : B ≠ {a} := by intro h; exact hB (by simp [h])
  simp [labelMonomial, hh]

theorem labelMonomial_mul (a : ι) (f : WardJet ι) (B : Finset ι) :
    (labelMonomial a * f) B = if a ∈ B then f (B \ {a}) else 0 := by
  change (∑ C ∈ B.powerset, (if C = {a} then 1 else 0) * f (B \ C)) = _
  simp [ite_mul]

def insertSlice (a : ι) (f : WardJet ι) : WardJet ι := fun B => f (insert a B)

theorem factor_labelMonomial {a : ι} {f : WardJet ι} (hf : SupportedAt a f) :
    labelMonomial a * insertSlice a f = f := by
  ext B
  rw [labelMonomial_mul]
  by_cases hB : a ∈ B
  · simp [hB, insertSlice]
  · simp [hB, hf B hB]

variable (p : ι → Index → ℂ) (ξ : Index → WardJet ι)

def transportScalar (f : WardJet ι) : WardJet ι := ∑ a, ξ a * diff p a f

theorem transportScalar_supported {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) (f : WardJet ι) :
    SupportedAt a (transportScalar p ξ f) :=
  supportedAt_sum _ _ fun j _ => supportedAt_mul (hξ j)

private theorem transportScalar_product (f g : WardJet ι) :
    transportScalar p ξ (f * g) = transportScalar p ξ f * g + f * transportScalar p ξ g := by
  simp only [transportScalar, diff_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

def flowPull {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) : WardJet ι →+* WardJet ι where
  toFun f := f + transportScalar p ξ f
  map_zero' := by simp [transportScalar]
  map_one' := by simp [transportScalar, show ∀ i, diff p i 1 = 0 from (wardJetFrame p).diff_one]
  map_add' f g := by
    simp only [transportScalar, map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_mul' f g := by
    rw [transportScalar_product]
    have h := supportedAt_product_zero (transportScalar_supported p ξ hξ f)
      (transportScalar_supported p ξ hξ g)
    linear_combination -h

def flowDerivatives : WardFrame.Tensor (WardJet ι) := Matrix.of fun a i => diff p i (ξ a)

private theorem flowDerivatives_square {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) :
    flowDerivatives p ξ * flowDerivatives p ξ = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, flowDerivatives, Matrix.of_apply]
  exact Finset.sum_eq_zero fun b _ => supportedAt_product_zero
    (supportedAt_diff p b (hξ i)) (supportedAt_diff p j (hξ b))

def flowCoordinate {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) :
    (wardJetFrame p).CoordinateChange where
  pull := flowPull p ξ hξ
  jacobian := 1 + flowDerivatives p ξ
  inverse := 1 - flowDerivatives p ξ
  left_inv := by
    calc
      _ = 1 - flowDerivatives p ξ * flowDerivatives p ξ := by noncomm_ring
      _ = _ := by rw [flowDerivatives_square p ξ hξ, sub_zero]
  right_inv := by
    calc
      _ = 1 - flowDerivatives p ξ * flowDerivatives p ξ := by noncomm_ring
      _ = _ := by rw [flowDerivatives_square p ξ hξ, sub_zero]
  chain i f := by
    change diff p i (f + transportScalar p ξ f) =
      ∑ a, (1 + flowDerivatives p ξ) a i * (diff p a f + transportScalar p ξ (diff p a f))
    have hzero (j : Index) : diff p i (ξ j) * transportScalar p ξ (diff p j f) = 0 :=
      supportedAt_product_zero (supportedAt_diff p i (hξ j))
        (transportScalar_supported p ξ hξ (diff p j f))
    simp only [Matrix.add_apply, flowDerivatives, Matrix.of_apply, add_mul, mul_add, hzero, add_zero,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [map_add, transportScalar, map_sum, diff_mul, diff_comm p i, Finset.sum_add_distrib]
    abel
  mixed a i j := by
    change diff p i ((1 + flowDerivatives p ξ) a j) = diff p j ((1 + flowDerivatives p ξ) a i)
    simp only [Matrix.add_apply, flowDerivatives, Matrix.of_apply, Matrix.one_apply, map_add]
    have hz (i j : Index) : diff p i (if a = j then 1 else 0) = 0 := by
      by_cases h : a = j <;> simp [h, show diff p i 1 = 0 from (wardJetFrame p).diff_one i]
    rw [hz i j, hz j i, diff_comm]

theorem flowPull_constant {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) (z : ℂ) :
    flowPull p ξ hξ (constant z) = constant z := by
  have hz (j : Index) : diff p j (constant z : WardJet ι) = 0 := by
    ext A
    by_cases hA : A = ∅ <;> simp [diff_apply, constant_apply, hA]
  change constant z + transportScalar p ξ (constant z) = constant z
  simp [transportScalar, hz]

theorem flowCoordinate_det {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) :
    (flowCoordinate p ξ hξ).jacobian.det = 1 + (flowDerivatives p ξ).trace := by
  let N := flowDerivatives p ξ
  let M : WardFrame.Tensor (WardJet ι) := N.map (insertSlice a)
  let e := labelMonomial a
  have hN : e • M = N := by
    apply Matrix.ext
    intro i j
    exact WardJet.factor_labelMonomial (supportedAt_diff p j (hξ i))
  have he : e * e = 0 := supportedAt_product_zero (labelMonomial_supported a) (labelMonomial_supported a)
  change (1 + N).det = 1 + N.trace
  rw [← hN, WardFrame.det_one_add_of_smul_squarezero e he, Matrix.trace_smul, smul_eq_mul, mul_comm M.trace]

theorem flow_density_divergence {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) (f : WardJet ι) :
    (flowCoordinate p ξ hξ).jacobian.det * (flowCoordinate p ξ hξ).pull f =
      f + ∑ i, diff p i (ξ i * f) := by
  rw [flowCoordinate_det]
  change (1 + (flowDerivatives p ξ).trace) * (f + transportScalar p ξ f) = _
  have ht : SupportedAt a (flowDerivatives p ξ).trace :=
    supportedAt_sum _ _ fun i _ => supportedAt_diff p i (hξ i)
  have hz := supportedAt_product_zero ht (transportScalar_supported p ξ hξ f)
  rw [mul_add, add_mul, add_mul, one_mul, one_mul, hz, add_zero]
  simp only [diff_mul, Matrix.trace, Matrix.diag, flowDerivatives, Matrix.of_apply,
    transportScalar, Finset.sum_add_distrib, Finset.sum_mul]
  abel

theorem flow_density_top {a : ι} (hξ : ∀ j, SupportedAt a (ξ j)) (f : WardJet ι)
    (A : Finset ι) (hA : ∀ i, (∑ b ∈ A, p b i) = 0) :
    ((flowCoordinate p ξ hξ).jacobian.det * (flowCoordinate p ξ hξ).pull f) A = f A := by
  rw [flow_density_divergence]
  simp [sum_apply, diff_apply, hA]

end QG.Scalar.Scattering.WardJet
