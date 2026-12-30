import QG.Geometry.Hamiltonian.CubicPairing

/-! The four components of the Hamiltonian vector field of E₃,
interpreted in the real spatial L² spaces. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

private def productBilinear : TT →ₗ[ℝ] TT →ₗ[ℝ] TensorL2 :=
  LinearMap.mk₂ ℝ (fun q p => tensorL2 (productTensor q p))
    (by
      intro q p r
      rw [← map_add]
      congr 1
      funext i j
      simp [productTensor, Finset.sum_add_distrib])
    (by
      intro a q p
      rw [← map_smul]
      congr 1
      funext i j
      simp [productTensor, Finset.smul_sum])
    (by
      intro q p r
      rw [← map_add]
      congr 1
      funext i j
      simp [productTensor, Finset.sum_add_distrib])
    (by
      intro a q p
      rw [← map_smul]
      congr 1
      funext i j
      simp [productTensor, Finset.smul_sum])

private def gradientBilinear : Test →ₗ[ℝ] Test →ₗ[ℝ] TensorL2 :=
  LinearMap.mk₂ ℝ (fun f g => tensorL2 (gradientOuter f g))
    (by
      intro f g h
      rw [← map_add]
      congr 1
      funext i j
      simp [gradientOuter])
    (by
      intro a f g
      rw [← map_smul]
      congr 1
      funext i j
      simp [gradientOuter])
    (by
      intro f g h
      rw [← map_add]
      congr 1
      funext i j
      simp [gradientOuter])
    (by
      intro a f g
      rw [← map_smul]
      congr 1
      funext i j
      simp [gradientOuter])

private theorem test_pair_deriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] TensorL2) (q h : TT) (f g : E) :
    HasDerivAt (fun t : ℝ =>
      ⟪tensorL2 (q + t • h).val, B (f + t • g) (f + t • g)⟫_ℝ)
      (⟪tensorL2 q.val, B f g⟫_ℝ + ⟪tensorL2 q.val, B g f⟫_ℝ +
        ⟪tensorL2 h.val, B f f⟫_ℝ) 0 := by
  have hv (t : ℝ) : (q + t • h).val = q.val + t • h.val := rfl
  have hd := (pair_derivative (tensorL2 q.val) (tensorL2 h.val)).inner ℝ
    (bilinear_derivative B f g f g)
  simp only [hv, map_add tensorL2, map_smul tensorL2]
  simpa only [zero_smul, add_zero, inner_add_right] using hd

private theorem kinetic_deriv (q h p k : TT) :
    HasDerivAt (fun t : ℝ => ⟪tensorL2 (q + t • h).val,
      tensorL2 (productTensor (p + t • k) (p + t • k))⟫_ℝ)
      (⟪tensorL2 (productTensor q p + productTensor p q), tensorL2 k.val⟫_ℝ +
        ⟪tensorL2 (productTensor p p), tensorL2 h.val⟫_ℝ) 0 := by
  rw [map_add, inner_add_left, real_inner_comm, real_inner_comm (tensorL2 k.val),
    real_inner_comm (tensorL2 h.val), ← productTensor_cycle q p k, productTensor_cycle k p q]
  exact test_pair_deriv productBilinear q h p k

private theorem matter_deriv (q h : TT) (f g : Test) :
    HasDerivAt (fun t : ℝ => ⟪tensorL2 (q + t • h).val,
      tensorL2 (gradientOuter (f + t • g) (f + t • g))⟫_ℝ)
      (-2 * ⟪scalarL2 (scalarDivergence q f), scalarL2 g⟫_ℝ +
        ⟪tensorL2 (gradientOuter f f), tensorL2 h.val⟫_ℝ) 0 := by
  have hd := test_pair_deriv gradientBilinear q h f g
  have he (a b : Test) : gradientBilinear a b = tensorL2 (gradientOuter a b) := rfl
  simp only [he] at hd
  rw [gradientOuter_swap q f g, gradientOuter_ibp, real_inner_comm (tensorL2 (gradientOuter f f))]
    at hd
  convert hd using 1
  ring

def cubicQ (c : Constants) (z : Label) : TensorL2 :=
  c.kappa • spatialTT.starProjection
    (tensorL2 (productTensor z.1.1 z.2.1 + productTensor z.2.1 z.1.1))

def cubicP (c : Constants) (z : Label) : TensorL2 :=
  c.kappa • spatialTT.starProjection (tensorL2
    (-productTensor z.2.1 z.2.1 + (1/2 : ℝ) • gradientOuter z.1.2 z.1.2 +
      (2 : ℝ) • curvatureEuler z.1.1.val))

def cubicPi (c : Constants) (z : Label) : Test :=
  -c.kappa • scalarDivergence z.1.1 z.1.2

theorem cubic_tt (c : Constants) (z : Label) : WeakTT (cubicQ c z) ∧ WeakTT (cubicP c z) :=
  ⟨spatialTT.smul_mem _ (spatialTT.starProjection_apply_mem _),
    spatialTT.smul_mem _ (spatialTT.starProjection_apply_mem _)⟩

/-- Pair X_{E₃} with the test vector w using σ. The scalar configuration
component of X_{E₃} is zero. -/
def cubicPair (c : Constants) (z w : Label) : ℝ :=
  ⟪cubicQ c z, tensorL2 w.2.1.val⟫_ℝ - ⟪cubicP c z, tensorL2 w.1.1.val⟫_ℝ -
    ⟪scalarL2 (cubicPi c z), scalarL2 w.1.2⟫_ℝ

theorem cubic_variation (c : Constants) (z w : Label) :
    HasDerivAt (fun t : ℝ => cubicEnergy c (z + t • w)) (cubicPair c z w) 0 := by
  let q := z.1.1
  let p := z.2.1
  let f := z.1.2
  let h := w.1.1
  let k := w.2.1
  let g := w.1.2
  have hd := (((kinetic_deriv q h p k).sub ((matter_deriv q h f g).div_const 2)).sub
    ((curvatureEuler_tt q h).const_mul 2)).const_mul c.kappa
  simp only [cubic_pairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  convert hd using 1
  simp only [cubicPair, cubicQ, cubicP, cubicPi, real_inner_smul_left,
    (projectTT_iff.mp rfl).2 w.2.1, (projectTT_iff.mp rfl).2 w.1.1,
    q, h, p, k, f, g, map_add, map_neg, map_smul, inner_add_left, inner_neg_left]
  ring

end QG.Geometry
