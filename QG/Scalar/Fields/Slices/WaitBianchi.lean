import QG.Scalar.Geometry.Spacetime.GaugeCurvature
import QG.Scalar.Geometry.Spacetime.MetricDifferential

/-! Coordinate forms of the second Bianchi identity on a spacetime neighborhood. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (curvature curvature_apply d4_mul d4_sum gamma gamma_apply
  matrixD matrixD_apply matrixD_transpose)

theorem matrixD_smooth_at {A : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 2 A p) (i : Index) : ContDiffAt ℝ 1 (matrixD A i) p := by
  refine contDiffAt_metric_iff.mpr fun a b => ?_
  simp only [matrixD_apply]
  exact (((contDiffAt_metric_iff.mp hA) a b).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const

private theorem matrixD_comm_at {A : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 2 A p) (i j : Index) :
    matrixD (matrixD A i) j p = matrixD (matrixD A j) i p := by
  ext a b
  simp only [matrixD_apply]
  have hs := contDiffAt_metric_iff.mp hA a b
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold d4
  simp [fderiv_clm_apply hd (differentiableAt_const _)]
  exact hs.isSymmSndFDerivAt (by norm_num) _ _

private theorem matrixD_add_at {A B : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 1 A p) (hB : ContDiffAt ℝ 1 B p) (i : Index) :
    matrixD (fun q => A q + B q) i p = matrixD A i p + matrixD B i p := by
  ext a b
  simp only [matrixD_apply, Matrix.add_apply, d4, fderiv_fun_add
    (((contDiffAt_metric_iff.mp hA) a b).differentiableAt one_ne_zero)
    (((contDiffAt_metric_iff.mp hB) a b).differentiableAt one_ne_zero),
    _root_.add_apply]

theorem matrixD_sub_at {A B : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 1 A p) (hB : ContDiffAt ℝ 1 B p) (i : Index) :
    matrixD (fun q => A q - B q) i p = matrixD A i p - matrixD B i p := by
  ext a b
  simp only [matrixD_apply, Matrix.sub_apply, d4, fderiv_fun_sub
    (((contDiffAt_metric_iff.mp hA) a b).differentiableAt one_ne_zero)
    (((contDiffAt_metric_iff.mp hB) a b).differentiableAt one_ne_zero),
    _root_.sub_apply]

theorem matrixD_mul_at {A B : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 1 A p) (hB : ContDiffAt ℝ 1 B p) (i : Index) :
    matrixD (fun q => A q * B q) i p = matrixD A i p * B p + A p * matrixD B i p := by
  ext a b
  have hA j k := ((contDiffAt_metric_iff.mp hA) j k).differentiableAt one_ne_zero
  have hB j k := ((contDiffAt_metric_iff.mp hB) j k).differentiableAt one_ne_zero
  simp only [matrixD_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [d4_sum (f := fun k q => A q a k * B q k b) Finset.univ
    (fun k _ => (hA a k).mul (hB k b)) i, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => d4_mul (hA a k) (hB k b) i

private theorem matrixD_eq_of_eventuallyEq {A B : Metric4} {p : Four}
    (h : A =ᶠ[𝓝 p] B) (i : Index) : matrixD A i p = matrixD B i p := by
  ext a b
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i))
    ((h.fun_comp fun M => M a b).fderiv_eq)

private theorem curvature_smooth_at {C : Index → Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 2 (C i) p) (i j : Index) : ContDiffAt ℝ 1 (curvature C i j) p := by
  have h₁ (a : Index) : ContDiffAt ℝ 1 (C a) p := (hC a).of_le (by norm_num)
  exact (((matrixD_smooth_at (hC j) i).sub (matrixD_smooth_at (hC i) j)).add
    ((h₁ i).mul (h₁ j))).sub ((h₁ j).mul (h₁ i))

private theorem matrixD_curvature {C : Index → Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 2 (C i) p) (k i j : Index) :
    matrixD (curvature C i j) k p =
      matrixD (matrixD (C j) i) k p - matrixD (matrixD (C i) j) k p +
        (matrixD (C i) k p * C j p + C i p * matrixD (C j) k p) -
        (matrixD (C j) k p * C i p + C j p * matrixD (C i) k p) := by
  have h₁ (a : Index) : ContDiffAt ℝ 1 (C a) p := (hC a).of_le (by norm_num)
  have hd (a b : Index) := matrixD_smooth_at (hC a) b
  have hm (a b : Index) := (h₁ a).mul (h₁ b)
  unfold curvature
  rw [matrixD_sub_at (((hd j i).sub (hd i j)).add (hm i j)) (hm j i),
    matrixD_add_at ((hd j i).sub (hd i j)) (hm i j),
    matrixD_sub_at (hd j i) (hd i j), matrixD_mul_at (h₁ i) (h₁ j),
    matrixD_mul_at (h₁ j) (h₁ i)]

/-- The induced connection differentiates the endomorphism slots of curvature. -/
def curvatureEndDerivative (C : Index → Metric4) (k i j : Index) (p : Four) : Tensor :=
  matrixD (curvature C i j) k p + C k p * curvature C i j p - curvature C i j p * C k p

/-- The second Bianchi identity for a matrix-valued connection, in coordinate directions. -/
theorem curvatureEndDerivative_cyclic {C : Index → Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 2 (C i) p) (k i j : Index) :
    curvatureEndDerivative C k i j p + curvatureEndDerivative C i j k p +
      curvatureEndDerivative C j k i p = 0 := by
  simp only [curvatureEndDerivative, matrixD_curvature hC]
  rw [matrixD_comm_at (hC j) k i, matrixD_comm_at (hC i) k j,
    matrixD_comm_at (hC k) i j]
  unfold curvature
  noncomm_ring

/-- The curvature two-form is alternating in its coordinate directions. -/
theorem curvature_swap (C : Index → Metric4) (i j : Index) (p : Four) :
    curvature C j i p = -curvature C i j p := by
  unfold curvature
  abel

/-- The full tensor derivative acts also on the two coordinate slots of the curvature. -/
def curvatureTensorDerivative (C : Index → Metric4) (k i j : Index) (p : Four) : Tensor :=
  curvatureEndDerivative C k i j p -
    ∑ a, ((C k p) a i • curvature C a j p + (C k p) a j • curvature C i a p)

theorem curvatureTensorDerivative_swap (C : Index → Metric4) (k i j : Index) (p : Four) :
    curvatureTensorDerivative C k j i p = -curvatureTensorDerivative C k i j p := by
  have hd : matrixD (curvature C j i) k p = -(matrixD (curvature C i j) k p) := by
    rw [show curvature C j i = fun q => -curvature C i j q from
      funext (curvature_swap C i j)]
    ext a b
    simp [matrixD_apply, d4]
  have hsum : (∑ a, (C k p a j • curvature C a i p + C k p a i • curvature C j a p)) =
      -(∑ a, (C k p a i • curvature C a j p + C k p a j • curvature C i a p)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [curvature_swap C i a, curvature_swap C a j]
      simp [smul_neg, add_comm]
  simp only [curvatureTensorDerivative, curvatureEndDerivative, hd, hsum]
  rw [curvature_swap C i j]
  noncomm_ring

theorem curvatureTensorDerivative_cyclic {C : Index → Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 2 (C i) p)
    (ht : ∀ a k i, C k p a i = C i p a k) (k i j : Index) :
    curvatureTensorDerivative C k i j p + curvatureTensorDerivative C i j k p +
      curvatureTensorDerivative C j k i p = 0 := by
  have h : (∑ a, (C k p a i • curvature C a j p + C k p a j • curvature C i a p)) +
      (∑ a, (C i p a j • curvature C a k p + C i p a k • curvature C j a p)) +
      (∑ a, (C j p a k • curvature C a i p + C j p a i • curvature C k a p)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_const_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [ht a i k, ht a j k, ht a j i, curvature_swap C a i p, curvature_swap C a j p,
      curvature_swap C a k p]
    simp only [smul_neg]
    abel
  unfold curvatureTensorDerivative
  rw [show ∀ (A B D E F G : Tensor), A - B + (D - E) + (F - G) =
      (A + D + F) - (B + E + G) by intros; abel,
    curvatureEndDerivative_cyclic hC k i j, h, sub_zero]

/-- Twice the Ricci divergence equals the scalar curvature derivative, expressed as
the two contractions of the covariant derivative of the curvature tensor. -/
theorem bianchi_contract {G : Tensor} {D : Index → Index → Index → Tensor}
    (hG : G.IsSymm) (hAlt : ∀ k i j, D k j i = -D k i j)
    (hCyc : ∀ k i j, D k i j + D i j k + D j k i = 0)
    (hSkew : ∀ k i j, D k i j * G + G * (D k i j)ᵀ = 0) (k : Index) :
    (∑ b, ∑ j, G b j * ∑ a, D k a j a b) =
      2 * ∑ b, ∑ j, G b j * ∑ a, D j a k a b := by
  let A := ∑ b, ∑ j, G b j * ∑ a, D k a j a b
  let B := ∑ b, ∑ j, G b j * ∑ a, D j a k a b
  let E := ∑ b, ∑ j, G b j * ∑ a, D a j k a b
  have hc (b j : Index) : (∑ a, D k a j a b) + (∑ a, D a j k a b) -
      (∑ a, D j a k a b) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro a _
    have h := congrArg (fun M : Tensor => M a b) (hCyc k a j)
    rw [hAlt j a k] at h
    simpa only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, sub_eq_add_neg] using h
  have hsum : A + E - B = 0 := by
    unfold A E B
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [← mul_add, ← mul_sub, hc, mul_zero]
  have hentry (a j : Index) :
      (∑ b, G b j * D a j k a b) = -(∑ b, G a b * D a j k j b) := by
    have h := congrArg (fun M : Tensor => M a j) (hSkew a j k)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    simp only [mul_comm] at h ⊢
    exact eq_neg_of_add_eq_zero_left h
  have hE : E = -B := by
    unfold E B
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ j, ∑ b, ∑ a, G b j * D a j k a b) =
          ∑ a, ∑ j, ∑ b, G b j * D a j k a b := by
        calc
          _ = ∑ j, ∑ a, ∑ b, G b j * D a j k a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = -(∑ a, ∑ b, ∑ j, G a b * D a j k j b) := by
        simp_rw [hentry, Finset.sum_neg_distrib]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
      _ = -(∑ b, ∑ j, ∑ a, G b j * D j a k a b) := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by
          rw [hG.apply j b]
  change A = 2 * B
  rw [hE] at hsum
  linarith

private theorem curvatureEndDerivative_metric_skew {C : Index → Metric4} {g : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hC : ∀ i, ContDiffAt ℝ 2 (C i) p)
    (hcompat : ∀ k, matrixD g k p = (C k p)ᵀ * g p + g p * C k p)
    (hskew : ∀ i j, (fun q => (curvature C i j q)ᵀ * g q + g q * curvature C i j q)
      =ᶠ[𝓝 p] fun _ => (0 : Tensor)) (k i j : Index) :
    (curvatureEndDerivative C k i j p)ᵀ * g p + g p * curvatureEndDerivative C k i j p = 0 := by
  let F := curvature C i j
  let D := matrixD F k p
  let K := C k p
  have hF : ContDiffAt ℝ 1 F p := curvature_smooth_at hC i j
  have hFt : ContDiffAt ℝ 1 (fun q => (F q)ᵀ) p :=
    contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp hF b a
  have h₀ : matrixD (fun q => (F q)ᵀ * g q + g q * F q) k p = 0 := by
    rw [matrixD_eq_of_eventuallyEq (hskew i j)]
    ext a b
    simp [matrixD_apply, d4]
  rw [matrixD_add_at (hFt.mul hg) (hg.mul hF), matrixD_mul_at hFt hg, matrixD_mul_at hg hF,
    matrixD_transpose, hcompat] at h₀
  change ((D + K * F p - F p * K)ᵀ) * g p + g p * (D + K * F p - F p * K) = 0
  have hs : (F p)ᵀ * g p + g p * F p = 0 := (hskew i j).eq_of_nhds
  calc
    _ = ((Dᵀ * g p + (F p)ᵀ * (Kᵀ * g p + g p * K)) +
        ((Kᵀ * g p + g p * K) * F p + g p * D)) -
          Kᵀ * ((F p)ᵀ * g p + g p * F p) - ((F p)ᵀ * g p + g p * F p) * K := by
      simp only [transpose_sub, transpose_add, transpose_mul]
      noncomm_ring
    _ = 0 := by
      have h₀' : ((Dᵀ * g p + (F p)ᵀ * (Kᵀ * g p + g p * K)) +
          ((Kᵀ * g p + g p * K) * F p + g p * D)) = 0 := h₀
      rw [h₀', hs, mul_zero, zero_mul, sub_zero, sub_zero]

theorem curvatureTensorDerivative_metric_skew {C : Index → Metric4} {g : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hC : ∀ i, ContDiffAt ℝ 2 (C i) p)
    (hcompat : ∀ k, matrixD g k p = (C k p)ᵀ * g p + g p * C k p)
    (hskew : ∀ i j, (fun q => (curvature C i j q)ᵀ * g q + g q * curvature C i j q)
      =ᶠ[𝓝 p] fun _ => (0 : Tensor)) (k i j : Index) :
    (curvatureTensorDerivative C k i j p)ᵀ * g p + g p * curvatureTensorDerivative C k i j p = 0 := by
  let F := curvature C
  let S := ∑ a, ((C k p) a i • F a j p + (C k p) a j • F i a p)
  have hs (a b : Index) : (F a b p)ᵀ * g p + g p * F a b p = 0 := (hskew a b).eq_of_nhds
  have hS : Sᵀ * g p + g p * S = 0 := by
    unfold S
    simp only [Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    apply Finset.sum_eq_zero
    intro a _
    rw [show ∀ (x y z w : Tensor), x + y + (z + w) = (x + z) + (y + w) by intros; abel,
      ← smul_add, ← smul_add, hs, hs, smul_zero, smul_zero, add_zero]
  have hD := curvatureEndDerivative_metric_skew hg hC hcompat hskew k i j
  change ((curvatureEndDerivative C k i j p - S)ᵀ) * g p +
    g p * (curvatureEndDerivative C k i j p - S) = 0
  rw [transpose_sub, sub_mul, mul_sub, show ∀ (x y z w : Tensor),
    x - y + (z - w) = (x + z) - (y + w) by intros; abel, hD, hS, sub_zero]

theorem metric_skew_inverse {g F : Tensor} (hu : IsUnit g.det)
    (hs : Fᵀ * g + g * F = 0) : F * g⁻¹ + g⁻¹ * Fᵀ = 0 := by
  have h := congrArg (fun M : Tensor => g⁻¹ * M * g⁻¹) hs
  have hl : g⁻¹ * (Fᵀ * g) * g⁻¹ = g⁻¹ * Fᵀ := by
    calc
      _ = (g⁻¹ * Fᵀ) * (g * g⁻¹) := by noncomm_ring
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, mul_one]
  have hr : g⁻¹ * (g * F) * g⁻¹ = F * g⁻¹ := by
    rw [← Matrix.mul_assoc g⁻¹ g, Matrix.nonsing_inv_mul _ hu, one_mul]
  change g⁻¹ * (Fᵀ * g + g * F) * g⁻¹ = g⁻¹ * 0 * g⁻¹ at h
  rwa [Matrix.mul_add, Matrix.add_mul, hl, hr, mul_zero, zero_mul, add_comm] at h

theorem bianchi_contract_of_metricConnection {C : Index → Metric4} {g : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hC : ∀ i, ContDiffAt ℝ 2 (C i) p)
    (hG : (g p).IsSymm) (hu : IsUnit (g p).det)
    (ht : ∀ a k i, C k p a i = C i p a k)
    (hcompat : ∀ k, matrixD g k p = (C k p)ᵀ * g p + g p * C k p)
    (hskew : ∀ i j, (fun q => (curvature C i j q)ᵀ * g q + g q * curvature C i j q)
      =ᶠ[𝓝 p] fun _ => (0 : Tensor)) (k : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * ∑ a, curvatureTensorDerivative C k a j p a b) =
      2 * ∑ b, ∑ j, (g p)⁻¹ b j * ∑ a, curvatureTensorDerivative C j a k p a b := by
  let D (k i j : Index) := curvatureTensorDerivative C k i j p
  refine bianchi_contract (D := D) ?_ (fun k i j => curvatureTensorDerivative_swap C k i j p)
    (fun k i j => curvatureTensorDerivative_cyclic hC ht k i j) ?_ k
  · change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, hG.eq]
  · intro k i j
    exact metric_skew_inverse hu (curvatureTensorDerivative_metric_skew hg hC hcompat hskew k i j)

/-- The Levi-Civita derivative of the covariant Ricci tensor. -/
def ricciCovariantDerivative (g : Metric4) (k b j : Index) (p : Four) : ℝ :=
  matrixD (ricci g) k p b j -
    ∑ r, (connection g p r k b * ricci g p r j + connection g p r k j * ricci g p b r)

theorem curvatureTensorDerivative_trace {g : Metric4} {p : Four}
    (hΓ : ∀ i, ContDiffAt ℝ 2 (gamma g i) p) (k b j : Index) :
    (∑ a, curvatureTensorDerivative (gamma g) k a j p a b) = ricciCovariantDerivative g k b j p := by
  let C := gamma g
  let F := curvature C
  have hder : matrixD (ricci g) k p b j = ∑ a, matrixD (F a j) k p a b := by
    have hf (a : Index) : DifferentiableAt ℝ (fun q => F a j q a b) p :=
      ((contDiffAt_metric_iff.mp (curvature_smooth_at hΓ a j)) a b).differentiableAt one_ne_zero
    simp only [matrixD_apply]
    change d4 (fun q => ∑ a, riemann g q a b a j) k p = _
    have he (q : Four) : (∑ a, riemann g q a b a j) = ∑ a, F a j q a b :=
      Finset.sum_congr rfl fun a _ => (curvature_apply g a j q a b).symm
    rw [funext he, d4_sum Finset.univ (fun a _ => hf a)]
  have hswap : (∑ a, ∑ r, C k p a r * F a j p r b) =
      ∑ a, ∑ r, C k p r a * F r j p a b := Finset.sum_comm
  have htrace (j b : Index) : (∑ a, F a j p a b) = ricci g p b j := by
    change _ = ∑ a, riemann g p a b a j
    exact Finset.sum_congr rfl fun a _ => curvature_apply g a j p a b
  have hright : (∑ a, ∑ r, F a j p a r * C k p r b) =
      ∑ r, C k p r b * ricci g p r j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by
      simp_rw [mul_comm _ (C k p r b), ← Finset.mul_sum, htrace]
  have hlast : (∑ a, ∑ r, C k p r j * F a r p a b) =
      ∑ r, C k p r j * ricci g p b r := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, htrace]
  change (∑ a, (matrixD (F a j) k p + C k p * F a j p - F a j p * C k p -
    ∑ r, (C k p r a • F r j p + C k p r j • F a r p)) a b) = _
  rw [ricciCovariantDerivative, hder]
  change _ = (∑ a, matrixD (F a j) k p a b) -
    ∑ r, (C k p r b * ricci g p r j + C k p r j * ricci g p b r)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hswap, hright, hlast]
  ring

/-- Covariant differentiation of columns of covectors in the given connection. -/
def covectorMatrixDerivative (C : Index → Metric4) (U : Metric4) (i : Index) (p : Four) : Tensor :=
  matrixD U i p - (C i p)ᵀ * U p

/-- The curvature acts on the covector slot with the dual sign. -/
theorem covectorMatrixDerivative_comm {C : Index → Metric4} {U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (C i) p) (hU : ContDiffAt ℝ 2 U p) (i j : Index) :
    covectorMatrixDerivative C (covectorMatrixDerivative C U j) i p -
      covectorMatrixDerivative C (covectorMatrixDerivative C U i) j p =
      -((curvature C i j p)ᵀ * U p) := by
  have hCt (a : Index) : ContDiffAt ℝ 1 (fun q => (C a q)ᵀ) p :=
    contDiffAt_metric_iff.mpr fun b c => contDiffAt_metric_iff.mp (hC a) c b
  have hU₁ : ContDiffAt ℝ 1 U p := hU.of_le (by norm_num)
  have hd (a b : Index) : matrixD (covectorMatrixDerivative C U b) a p =
      matrixD (matrixD U b) a p -
        ((matrixD (C b) a p)ᵀ * U p + (C b p)ᵀ * matrixD U a p) := by
    unfold covectorMatrixDerivative
    rw [matrixD_sub_at (matrixD_smooth_at hU b) ((hCt b).mul hU₁),
      matrixD_mul_at (hCt b) hU₁, matrixD_transpose]
  unfold covectorMatrixDerivative
  change matrixD (covectorMatrixDerivative C U j) i p -
      (C i p)ᵀ * (matrixD U j p - (C j p)ᵀ * U p) -
    (matrixD (covectorMatrixDerivative C U i) j p -
      (C j p)ᵀ * (matrixD U i p - (C i p)ᵀ * U p)) = _
  rw [hd, hd, matrixD_comm_at hU j i]
  unfold curvature
  simp only [transpose_sub, transpose_add, transpose_mul]
  noncomm_ring

/-- The extra connection term differentiates the covariant derivative index. -/
def covectorMatrixHessian (C : Index → Metric4) (U : Metric4) (i j : Index) (p : Four) : Tensor :=
  covectorMatrixDerivative C (covectorMatrixDerivative C U j) i p -
    ∑ a, C i p a j • covectorMatrixDerivative C U a p

theorem covectorMatrixHessian_comm {C : Index → Metric4} {U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (C i) p) (hU : ContDiffAt ℝ 2 U p)
    (ht : ∀ a i j, C i p a j = C j p a i) (i j : Index) :
    covectorMatrixHessian C U i j p - covectorMatrixHessian C U j i p =
      -((curvature C i j p)ᵀ * U p) := by
  rw [covectorMatrixHessian, covectorMatrixHessian, show
    (∑ a, C i p a j • covectorMatrixDerivative C U a p) =
      ∑ a, C j p a i • covectorMatrixDerivative C U a p by simp only [ht _ i j]]
  rw [show ∀ (a b c : Tensor), a - c - (b - c) = a - b by intros; abel]
  exact covectorMatrixDerivative_comm hC hU i j

end QG.Scalar.Fields
