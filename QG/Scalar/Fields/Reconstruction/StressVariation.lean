import QG.Scalar.Fields.Reconstruction.EnvelopeCore
import QG.Canonical.Gradient
import QG.Scalar.Geometry.Dirichlet.PerturbIntegration
import QG.Canonical.RegularPoint
import QG.Geometry.Constraints.MatrixVariation
import QG.Scalar.Geometry.Dirichlet.Weighted

/-! Pointwise metric variation of the scalar Hamiltonian at fixed canonical data. -/

noncomputable section
open Filter Set Matrix MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical

private def TensorVariation {n : Type*} (A : ℝ → Matrix n n ℝ) (D : Matrix n n ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => A t i j) (D i j) 0

namespace TensorVariation

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : ℝ → Matrix n n ℝ} {D F : Matrix n n ℝ}

omit [DecidableEq n] in
private theorem mul (ha : TensorVariation A D) (hb : TensorVariation B F) :
    TensorVariation (fun t => A t * B t) (D * B 0 + A 0 * F) := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha i k).mul (hb k j)

private def determinant : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

private theorem det_rows (ha : TensorVariation A D) :
    HasDerivAt (fun t => (A t).det) (∑ k, ((A 0).updateRow k (D k)).det) 0 := by
  have h : HasDerivAt (fun t i j => A t i j) (fun i j => D i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ha i j
  have hd := (determinant.hasFDerivAt _).comp_hasDerivAt 0 h
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hd
  exact hd

private theorem det_row (M D : Matrix n n ℝ) (hu : IsUnit M.det) (k : n) :
    (M.updateRow k (D k)).det = (D * M⁻¹) k k * M.det := by
  have hp : D * M⁻¹ * M = D := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hr : D k = ∑ j, (D * M⁻¹) k j • M j := by
    funext i
    calc
      _ = (D * M⁻¹ * M) k i := congrArg (fun A : Matrix n n ℝ => A k i) hp.symm
      _ = _ := by simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hr, Matrix.det_updateRow_sum, smul_eq_mul]

private theorem det (ha : TensorVariation A D) (hp : (A 0).det ≠ 0) :
    HasDerivAt (fun t => (A t).det) ((D * (A 0)⁻¹).trace * (A 0).det) 0 := by
  simpa only [det_row _ D (isUnit_iff_ne_zero.mpr hp), ← Finset.sum_mul, Matrix.trace,
    Matrix.diag_apply] using ha.det_rows

private theorem diff_det (hd : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) 0) :
    DifferentiableAt ℝ (fun t => (A t).det) 0 := by
  let M : Matrix n n ℝ := Matrix.of fun i j => deriv (fun t => A t i j) 0
  have hm : TensorVariation A M := fun i j => (hd i j).hasDerivAt
  exact hm.det_rows.differentiableAt

private theorem diff_inv (ha : TensorVariation A D) (hp : (A 0).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((ha.det hp).differentiableAt.inv hp).mul (diff_det ?_)
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simpa only [Matrix.updateRow_ne he] using (ha a b).differentiableAt

private theorem inv (ha : TensorVariation A D) (hp : (A 0).det ≠ 0) :
    TensorVariation (fun t => (A t)⁻¹) (-((A 0)⁻¹ * D * (A 0)⁻¹)) := by
  let M : Matrix n n ℝ := Matrix.of fun i j => deriv (fun t => (A t)⁻¹ i j) 0
  have hm : TensorVariation (fun t => (A t)⁻¹) M := fun i j => (ha.diff_inv hp i j).hasDerivAt
  have he : ∀ᶠ t in 𝓝 0, A t * (A t)⁻¹ = 1 := by
    filter_upwards [(ha.det hp).continuousAt.eventually_ne hp] with t ht
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)
  have hz : D * (A 0)⁻¹ + A 0 * M = 0 := by
    ext i j
    exact ((ha.mul hm i j).congr_of_eventuallyEq
      (show (fun _ => (1 : Matrix n n ℝ) i j) =ᶠ[𝓝 0] _ from he.mono fun t h =>
        congrArg (fun B : Matrix n n ℝ => B i j) h.symm)).unique (hasDerivAt_const _ _)
  have hM : M = -((A 0)⁻¹ * D * (A 0)⁻¹) := by
    have h := congrArg ((A 0)⁻¹ * ·) (eq_neg_of_add_eq_zero_right hz)
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
      Matrix.one_mul, mul_neg, ← Matrix.mul_assoc] at h
  rwa [← hM]

end TensorVariation

private theorem tensorVariation_ray {n : Type*} (g m : Matrix n n ℝ) :
    TensorVariation (fun a : ℝ => g + a • m) m := by
  intro i j
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id' (0 : ℝ)).mul_const (m i j)).const_add (g i j)

private theorem contract_trace (A B : Tensor) : contract A B = (Aᵀ * B).trace := by
  simp only [contract, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem contract_swap (A B : Tensor) : contract A B = contract B A := by
  simp only [contract, mul_comm]

private theorem contract_neg_left (A B : Tensor) : contract (-A) B = -contract A B := by
  simp only [contract, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem contract_sub_right (A B D : Tensor) : contract A (B-D) = contract A B - contract A D := by
  simp only [contract, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem contract_smul_right (s : ℝ) (A B : Tensor) : contract A (s • B) = s * contract A B := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem contract_cycles (B m A : Tensor) (hB : B.IsSymm) (hm : m.IsSymm) :
    contract (B * m * B) A = contract m (B * A * B) := by
  simp only [contract_trace, Matrix.transpose_mul, hB.eq, hm.eq, Matrix.mul_assoc]
  exact (Matrix.trace_mul_comm B (m * (B * A))).trans (by simp only [Matrix.mul_assoc])

private theorem massElement_ray (g m : Tensor) (hm : m.IsSymm) (hg : g.det < 0) :
    HasDerivAt (fun a : ℝ => massElement (g + a • m))
      (massElement g * (contract m g⁻¹ / 2)) 0 := by
  have hzero : g + (0 : ℝ) • m = g := by simp
  have hd := (tensorVariation_ray g m).det (by rw [hzero]; exact hg.ne)
  rw [hzero] at hd
  have hn : -(g + (0 : ℝ) • m).det ≠ 0 := by rw [hzero]; exact neg_ne_zero.mpr hg.ne
  have h := hd.neg.sqrt hn
  change HasDerivAt (fun a => massElement (g + a • m))
    (-((m * g⁻¹).trace * g.det) / (2 * massElement (g + (0 : ℝ) • m))) 0 at h
  rw [hzero] at h
  have he : massElement g * (contract m g⁻¹ / 2) =
      -((m * g⁻¹).trace * g.det) / (2 * massElement g) := by
    rw [contract_trace, hm.eq]
    unfold massElement
    have hpos := Real.sqrt_pos.mpr (neg_pos.mpr hg)
    field_simp [hpos.ne']
    rw [Real.sq_sqrt (neg_nonneg.mpr hg.le)]
    ring
  rw [he]
  exact h

private theorem contract_inverse_ray (g m A : Tensor) (hg : g.IsSymm) (hm : m.IsSymm)
    (hdet : g.det < 0) :
    HasDerivAt (fun a : ℝ => contract (g + a • m)⁻¹ A)
      (-contract m (raise g A)) 0 := by
  have hzero : g + (0 : ℝ) • m = g := by simp
  have hi := (tensorVariation_ray g m).inv (by rw [hzero]; exact hdet.ne)
  rw [hzero] at hi
  rw [raise, ← contract_cycles g⁻¹ m A hg.inv hm, ← contract_neg_left]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hi i j).mul_const (A i j)

private theorem stress_density_ray (g m : Tensor) (α : Form4) (hg : g.IsSymm) (hm : m.IsSymm)
    (hdet : g.det < 0) :
    HasDerivAt (fun a : ℝ => massElement (g + a • m) / 2 *
      contract (g + a • m)⁻¹ (Matrix.of fun i j => α i * α j))
      (-(1 / 2 : ℝ) * contract m (raise g (stressAt g α)) * massElement g) 0 := by
  let A : Tensor := Matrix.of fun i j => α i * α j
  have hd := ((massElement_ray g m hm hdet).div_const 2).mul (contract_inverse_ray g m A hg hm hdet)
  have hprod : g⁻¹ * g * g⁻¹ = g⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet.ne), Matrix.one_mul]
  have hraise : raise g (stressAt g α) =
      raise g A - (contract g⁻¹ A / 2) • g⁻¹ := by
    change g⁻¹ * (A - (contract g⁻¹ A / 2) • g) * g⁻¹ = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hprod]
    rfl
  convert hd using 1
  rw [hraise, contract_sub_right, contract_smul_right]
  simp only [zero_smul, add_zero]
  ring

private theorem spatial_shift (g : Tensor) (hh : IsUnit (spatialBlock g).det) :
    spatialBlock g *ᵥ shiftOf g = fun i => g 0 i.succ := by
  change spatialBlock g *ᵥ ((spatialBlock g)⁻¹ *ᵥ fun i => g 0 i.succ) = _
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hh, one_mulVec]

private theorem spatial_solve (g : Tensor) (hg : g.IsSymm) (hh : IsUnit (spatialBlock g).det)
    {w : Form4} (d : Axis → ℝ) (hw : ∀ i : Axis, (g *ᵥ w) i.succ = d i) :
    (fun i : Axis => w i.succ) = (spatialBlock g)⁻¹ *ᵥ d - w 0 • shiftOf g := by
  let h := spatialBlock g
  let v := fun i : Axis => w i.succ
  have he : h *ᵥ (v + w 0 • shiftOf g) = d := by
    rw [mulVec_add, mulVec_smul, spatial_shift g hh]
    funext i
    have hi := hw i
    rw [mulVec, dotProduct, Fin.sum_univ_succ, hg.apply 0 i.succ] at hi
    exact (add_comm _ _).trans (by
      change w 0 * g 0 i.succ + (h *ᵥ v) i = d i
      rw [mul_comm (w 0)]
      exact hi)
  have he' := congrArg (fun u => h⁻¹ *ᵥ u) he
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hh, Matrix.one_mulVec] at he'
  exact eq_sub_of_add_eq he'

private theorem inverse_time_column (g : Tensor) (hg : g.IsSymm)
    (hh : IsUnit (spatialBlock g).det) (hdet : IsUnit g.det) (i : Axis) :
    g⁻¹ i.succ 0 = -(g⁻¹ 0 0 * shiftOf g i) := by
  let w := g⁻¹ *ᵥ Pi.single (0 : Index) 1
  have hw : g *ᵥ w = Pi.single 0 1 := by
    rw [show w = g⁻¹ *ᵥ Pi.single (0 : Index) 1 by rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have he := congrFun (spatial_solve g hg hh (w := w) (0 : Axis → ℝ)
    (fun j => by rw [hw]; simp [Fin.succ_ne_zero])) i
  simpa only [w, mulVec_single_one, col_apply, mulVec_zero, Pi.sub_apply,
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_sub] using he

private def spatialPair (h : Mat3) (d : Axis → ℝ) : ℝ :=
  ∑ i, ∑ j, h i j * d i * d j

private def shiftPair (g : Tensor) (d : Axis → ℝ) : ℝ := ∑ i, shiftOf g i * d i

private theorem quadratic_split (g : Tensor) (hg : g.IsSymm) (hh : IsUnit (spatialBlock g).det)
    (hdet : IsUnit g.det) (d : Axis → ℝ) (τ : ℝ) :
    contract g⁻¹ (Matrix.of fun i j => (Fin.cases τ d : Form4) i * Fin.cases τ d j) =
      spatialPair (spatialBlock g)⁻¹ d + g⁻¹ 0 0 * (τ - shiftPair g d) ^ 2 := by
  let α : Form4 := Fin.cases τ d
  let w := g⁻¹ *ᵥ α
  have hw : g *ᵥ w = α := by
    rw [show w = g⁻¹ *ᵥ α by rfl, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have ht : w 0 = g⁻¹ 0 0 * (τ - shiftPair g d) := by
    dsimp only [w]
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    have hrow (i : Axis) : g⁻¹ 0 i.succ = -(g⁻¹ 0 0 * shiftOf g i) :=
      (hg.inv.apply i.succ 0).trans (inverse_time_column g hg hh hdet i)
    simp only [α, Fin.cases_zero, Fin.cases_succ, hrow, neg_mul, mul_assoc, shiftPair]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]
    ring
  have hsp := spatial_solve g hg hh (w := w) d (fun i => by rw [hw]; rfl)
  have hQ : contract g⁻¹ (Matrix.of fun i j => α i * α j) = ∑ i, α i * w i := by
    simp only [contract, Matrix.of_apply, w, mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hQ, Fin.sum_univ_succ]
  change τ * w 0 + ∑ i : Axis, d i * w i.succ = _
  have hsp' (i : Axis) : w i.succ = ((spatialBlock g)⁻¹ *ᵥ d) i - w 0 * shiftOf g i :=
    congrFun hsp i
  simp only [hsp', mul_sub, Finset.sum_sub_distrib]
  have hP : (∑ i : Axis, d i * ((spatialBlock g)⁻¹ *ᵥ d) i) =
      spatialPair (spatialBlock g)⁻¹ d := by
    simp only [spatialPair, mulVec, dotProduct, Finset.mul_sum, mul_left_comm (d _)]
    simp only [mul_assoc]
  have hS : (∑ i : Axis, d i * (w 0 * shiftOf g i)) = w 0 * shiftPair g d := by
    rw [shiftPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hP, hS, ht]
  ring

private theorem inv_time_det (g : Tensor) :
    g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]

private theorem lapse_mass (g : Tensor) (_hh : 0 < (spatialBlock g).det) (hg : g.det < 0) :
    lapseOf g = massElement g / Real.sqrt (spatialBlock g).det := by
  rw [lapseOf, inv_time_det, inv_div, ← neg_div, Real.sqrt_div (neg_nonneg.mpr hg.le), massElement]

private theorem quadratic_envelope_identity (y : Amp) (g : Tensor) (r : Space3)
    (hg : g.IsSymm) (hh : 0 < (spatialBlock g).det) (hdet : g.det < 0) (τ : ℝ) :
    let πs := velocity y sc r
    let d := fun i => partialD (position y sc) i r
    let α : Form4 := Fin.cases τ d
    let P := massElement g * g⁻¹ 0 0
    scalarHamiltonian y g r = πs * τ + massElement g / 2 *
      contract g⁻¹ (Matrix.of fun i j => α i * α j) -
      (πs + P * (τ - shiftPair g d)) ^ 2 / (2 * P) := by
  let πs := velocity y sc r
  let d := fun i => partialD (position y sc) i r
  let μ := massElement g
  let v := Real.sqrt (spatialBlock g).det
  have hm : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hdet)
  have hv : 0 < v := Real.sqrt_pos.mpr hh
  have hμsq : μ ^ 2 = -g.det := Real.sq_sqrt (neg_nonneg.mpr hdet.le)
  have hvsq : v ^ 2 = (spatialBlock g).det := Real.sq_sqrt hh.le
  have hi : g⁻¹ 0 0 = -(v ^ 2) / μ ^ 2 := by
    rw [inv_time_det, hvsq, hμsq, div_neg, neg_div, neg_neg]
  change scalarHamiltonian y g r = πs * τ + μ / 2 *
    contract g⁻¹ (Matrix.of fun i j => (Fin.cases τ d : Form4) i * Fin.cases τ d j) -
    (πs + μ * g⁻¹ 0 0 * (τ - shiftPair g d)) ^ 2 / (2 * (μ * g⁻¹ 0 0))
  rw [quadratic_split g hg (isUnit_iff_ne_zero.mpr hh.ne') (isUnit_iff_ne_zero.mpr hdet.ne)
    d τ, hi]
  change lapseOf g * (πs ^ 2 / (2 * v) + v / 2 * spatialPair (spatialBlock g)⁻¹ d) +
    πs * shiftPair g d = _
  rw [lapse_mass g hh hdet]
  change μ / v * _ + _ = _
  field_simp [hm.ne', hv.ne']
  ring

private theorem envelope_stationary (g : Tensor) (hh : 0 < (spatialBlock g).det)
    (hdet : g.det < 0) (πs : ℝ) (d : Axis → ℝ) :
    πs + massElement g * g⁻¹ 0 0 *
      ((lapseOf g * πs / Real.sqrt (spatialBlock g).det + shiftPair g d) - shiftPair g d) = 0 := by
  let μ := massElement g
  let v := Real.sqrt (spatialBlock g).det
  have hm : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hdet)
  have hv : 0 < v := Real.sqrt_pos.mpr hh
  have hμsq : μ ^ 2 = -g.det := Real.sq_sqrt (neg_nonneg.mpr hdet.le)
  have hvsq : v ^ 2 = (spatialBlock g).det := Real.sq_sqrt hh.le
  have hi : g⁻¹ 0 0 = -(v ^ 2) / μ ^ 2 := by
    rw [inv_time_det, hvsq, hμsq, div_neg, neg_div, neg_neg]
  rw [lapse_mass g hh hdet, add_sub_cancel_right, hi]
  change πs + μ * (-(v ^ 2) / μ ^ 2) * (μ / v * πs / v) = _
  field_simp [hm.ne', hv.ne']
  ring

/-- Metric variation at fixed scalar position and momentum, evaluated on
the instantaneous ADM scalar gradient. -/
theorem scalarHamiltonian_metric_derivative (y : Amp) (g m : Tensor) (r : Space3)
    (hg : g.IsSymm) (hm : m.IsSymm) (hh : 0 < (spatialBlock g).det) (hdet : g.det < 0) :
    let d := fun i => partialD (position y sc) i r
    let τ := lapseOf g * velocity y sc r / Real.sqrt (spatialBlock g).det + shiftPair g d
    let α : Form4 := Fin.cases τ d
    HasDerivAt (fun a : ℝ => scalarHamiltonian y (g + a • m) r)
      (-(1 / 2 : ℝ) * contract m (raise g (stressAt g α)) * massElement g) 0 := by
  intro d τ α
  let γ (a : ℝ) := g + a • m
  let πs := velocity y sc r
  let P (a : ℝ) := massElement (γ a) * (γ a)⁻¹ 0 0
  let L (a : ℝ) := πs + P a * (τ - shiftPair (γ a) d)
  let F (a : ℝ) := πs * τ + massElement (γ a) / 2 *
    contract (γ a)⁻¹ (Matrix.of fun i j => α i * α j) - L a ^ 2 / (2 * P a)
  have hγ : γ 0 = g := by simp [γ]
  have hv : TensorVariation γ m := tensorVariation_ray g m
  have hsp : TensorVariation (fun a => spatialBlock (γ a)) (spatialBlock m) :=
    fun i j => hv i.succ j.succ
  have hh' : (spatialBlock (γ 0)).det ≠ 0 := by rw [hγ]; exact hh.ne'
  have hdet' : (γ 0).det ≠ 0 := by rw [hγ]; exact hdet.ne
  have hPdiff : DifferentiableAt ℝ P 0 :=
    (massElement_ray g m hm hdet).differentiableAt.mul (hv.diff_inv hdet' 0 0)
  have hSdiff : DifferentiableAt ℝ (fun a => shiftPair (γ a) d) 0 := by
    unfold shiftPair shiftOf
    exact DifferentiableAt.fun_sum fun i _ => (DifferentiableAt.fun_sum fun j _ =>
      (hsp.diff_inv hh' i j).mul (hv 0 j.succ).differentiableAt).mul_const (d i)
  have hLdiff : DifferentiableAt ℝ L 0 :=
    (hPdiff.mul ((differentiableAt_const τ).sub hSdiff)).const_add πs
  have hL₀ : L 0 = 0 := by
    dsimp only [L, P]
    rw [hγ]
    exact envelope_stationary g hh hdet πs d
  have hP₀ : 2 * P 0 ≠ 0 := by
    dsimp only [P]
    rw [hγ, inv_time_det]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hdet)).ne'
      (div_ne_zero hh.ne' hdet.ne))
  have hsq : HasDerivAt (fun a => L a ^ 2) 0 0 := by
    simpa [hL₀, pow_two] using hLdiff.hasDerivAt.fun_mul hLdiff.hasDerivAt
  have hQ : HasDerivAt (fun a => L a ^ 2 / (2 * P a)) 0 0 := by
    have h := hsq.fun_div (hPdiff.const_mul 2).hasDerivAt hP₀
    simpa [hL₀] using h
  have hF : HasDerivAt F
      (-(1 / 2 : ℝ) * contract m (raise g (stressAt g α)) * massElement g) 0 := by
    simpa only [F, γ, Pi.sub_def, sub_zero] using ((stress_density_ray g m α hg hm hdet).const_add (πs * τ)).sub hQ
  apply hF.congr_of_eventuallyEq
  have hhnear : ∀ᶠ a in 𝓝 0, 0 < (spatialBlock (γ a)).det := by
    have hp : 0 < (spatialBlock (γ 0)).det := by rw [hγ]; exact hh
    exact (hsp.det hh').continuousAt.eventually (lt_mem_nhds hp)
  have hdnear : ∀ᶠ a in 𝓝 0, (γ a).det < 0 := by
    have hp : (γ 0).det < 0 := by rw [hγ]; exact hdet
    exact (hv.det hdet').continuousAt.eventually (gt_mem_nhds hp)
  filter_upwards [hhnear, hdnear] with a ha₁ ha₂
  exact quadratic_envelope_identity y (γ a) r (hg.add (hm.smul a)) ha₁ ha₂ τ

/-- Pointwise source coefficient with the canonical scalar ADM gradient. -/
theorem lift_scalarHamiltonian_metric_derivative (c : Constants) (y : Amp) (a : Aux)
    (r : Space3) (m : Tensor) (hm : m.IsSymm) (hh : (spatialMetric c y a r).PosDef)
    (hn : 0 < 1 + a.2.1 r) :
    let g := liftMetric c y a r
    HasDerivAt (fun s : ℝ => scalarHamiltonian y (g + s • m) r)
      (-(1 / 2 : ℝ) * contract m (raise g (stressAt g (scalarGradient c y a r))) * massElement g) 0 := by
  intro g
  have ⟨hsp, hd⟩ := QG.Scalar.Geometry.zeroSource_margins hh hn
  simp only [Pi.zero_apply, add_zero] at hsp hd
  have hg : g.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rfl
    · rfl
    · exact (Matrix.isHermitian_iff_isSymm.mp hh.1).apply i j
  have hα : scalarGradient c y a r =
      Fin.cases (lapseOf g * velocity y sc r / Real.sqrt (spatialBlock g).det +
        shiftPair g (fun i => partialD (position y sc) i r)) (fun i => partialD (position y sc) i r) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact scalarGradient_time c y a r hh hn
    · rfl
  rw [hα]
  exact scalarHamiltonian_metric_derivative y g m r hg hm hsp.det_pos hd

private theorem continuousAt_finsetSum {P ι : Type*} [TopologicalSpace P]
    {f : ι → P → ℝ} {q : P} (s : Finset ι) (h : ∀ i ∈ s, ContinuousAt (f i) q) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y := (0 : ℝ)))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem metric_inv_continuousAt {P n : Type*} [TopologicalSpace P] [Fintype n]
    [DecidableEq n] {f : P → Matrix n n ℝ} {p : P} (hf : ContinuousAt f p)
    (hd : (f p).det ≠ 0) : ContinuousAt (fun q => (f q)⁻¹) p :=
  (continuousAt_matrix_inv (f p) (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd)).comp hf

private theorem metric_entry_continuousAt {P n : Type*} [TopologicalSpace P]
    {f : P → Matrix n n ℝ} {p : P} (hf : ContinuousAt f p) (i j : n) :
    ContinuousAt (fun q => f q i j) p :=
  (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hf)

private theorem spatialBlock_continuous : Continuous spatialBlock := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply j.succ).comp (continuous_apply i.succ)

private theorem continuousAt_spatial_inverse {P : Type*} [TopologicalSpace P]
    {g : P → Tensor} {p : P} (hg : ContinuousAt g p) (hh : 0 < (spatialBlock (g p)).det) :
    ContinuousAt (fun q => (spatialBlock (g q))⁻¹) p :=
  metric_inv_continuousAt (spatialBlock_continuous.continuousAt.comp hg) hh.ne'

private theorem continuousAt_spatial_volume {P : Type*} [TopologicalSpace P]
    {g : P → Tensor} {p : P} (hg : ContinuousAt g p) :
    ContinuousAt (fun q => √(spatialBlock (g q)).det) p :=
  (Real.continuous_sqrt.comp (continuous_id.matrix_det.comp spatialBlock_continuous)).continuousAt.comp hg

private theorem continuousAt_lapseOf {P : Type*} [TopologicalSpace P]
    {g : P → Tensor} {p : P} (hg : ContinuousAt g p) (hh : 0 < (spatialBlock (g p)).det)
    (hd : (g p).det < 0) : ContinuousAt (fun q => lapseOf (g q)) p := by
  have hne : (g p)⁻¹ 0 0 ≠ 0 := by rw [inv_time_det]; exact div_ne_zero hh.ne' hd.ne
  exact Real.continuous_sqrt.continuousAt.comp
    (((metric_entry_continuousAt (metric_inv_continuousAt hg hd.ne) 0 0).inv₀ hne).neg)

private theorem continuousAt_shiftOf {P : Type*} [TopologicalSpace P]
    {g : P → Tensor} {p : P} (hg : ContinuousAt g p) (hh : 0 < (spatialBlock (g p)).det)
    (i : Axis) : ContinuousAt (fun q => shiftOf (g q) i) p := by
  unfold shiftOf
  exact continuousAt_finsetSum _ fun j _ =>
    (metric_entry_continuousAt (continuousAt_spatial_inverse hg hh) i j).mul
      (metric_entry_continuousAt hg 0 j.succ)

private theorem continuousAt_contract {P : Type*} [TopologicalSpace P]
    {u v : P → Tensor} {p : P} (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ContinuousAt (fun q => contract (u q) (v q)) p := by
  unfold contract
  exact continuousAt_finsetSum _ fun i _ => continuousAt_finsetSum _ fun j _ =>
    (metric_entry_continuousAt hu i j).mul (metric_entry_continuousAt hv i j)

private theorem continuousAt_scalarHamiltonian {P : Type*} [TopologicalSpace P]
    {y : Amp} (hy : SmoothEnergy y) {g : P → Tensor} {r : P → Space3} {p : P}
    (hg : ContinuousAt g p) (hr : ContinuousAt r p) (hh : 0 < (spatialBlock (g p)).det)
    (hd : (g p).det < 0) :
    ContinuousAt (fun q => scalarHamiltonian y (g q) (r q)) p := by
  let d := fun (q : P) (i : Axis) => partialD (position y sc) i (r q)
  let πs := fun q : P => velocity y sc (r q)
  have hv := continuousAt_spatial_volume hg
  have hπ : ContinuousAt πs p := (Energy.velocity_smooth hy sc).continuous.continuousAt.comp hr
  have hdc (i : Axis) : ContinuousAt (fun q => d q i) p :=
    (QG.Geometry.partialD_continuous ((Energy.position_smooth hy sc).of_le (by norm_num)) i).continuousAt.comp hr
  have hvpos : 2 * Real.sqrt (spatialBlock (g p)).det ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hh).ne'
  have hsp : ContinuousAt (fun q => spatialPair (spatialBlock (g q))⁻¹ (d q)) p := by
    unfold spatialPair
    exact continuousAt_finsetSum _ fun i _ => continuousAt_finsetSum _ fun j _ =>
      ((metric_entry_continuousAt (continuousAt_spatial_inverse hg hh) i j).mul (hdc i)).mul (hdc j)
  have hsh : ContinuousAt (fun q => shiftPair (g q) (d q)) p := by
    unfold shiftPair
    exact continuousAt_finsetSum _ fun i _ => (continuousAt_shiftOf hg hh i).mul (hdc i)
  exact ((continuousAt_lapseOf hg hh hd).mul
    (((hπ.pow 2).div (hv.const_mul 2) hvpos).add ((hv.div_const 2).mul hsp))).add (hπ.mul hsh)

private def metricStressCoefficient (y : Amp) (g m : Tensor) (r : Space3) : ℝ :=
  let d := fun i => partialD (position y sc) i r
  let τ := lapseOf g * velocity y sc r / Real.sqrt (spatialBlock g).det + shiftPair g d
  let α : Form4 := Fin.cases τ d
  show ℝ from -(1 / 2 : ℝ) * contract m (raise g (stressAt g α)) * massElement g

private theorem continuousAt_metricStressCoefficient {P : Type*} [TopologicalSpace P]
    {y : Amp} (hy : SmoothEnergy y) {g m : P → Tensor} {r : P → Space3} {p : P}
    (hg : ContinuousAt g p) (hm : ContinuousAt m p) (hr : ContinuousAt r p)
    (hh : 0 < (spatialBlock (g p)).det) (hd : (g p).det < 0) :
    ContinuousAt (fun q => metricStressCoefficient y (g q) (m q) (r q)) p := by
  let d := fun (q : P) (i : Axis) => partialD (position y sc) i (r q)
  let πs := fun q : P => velocity y sc (r q)
  let τ := fun q => lapseOf (g q) * πs q / Real.sqrt (spatialBlock (g q)).det + shiftPair (g q) (d q)
  let α (q : P) : Form4 := Fin.cases (τ q) (d q)
  let A (q : P) : Tensor := Matrix.of fun i j => α q i * α q j
  have hπ : ContinuousAt πs p := (Energy.velocity_smooth hy sc).continuous.continuousAt.comp hr
  have hdc (i : Axis) : ContinuousAt (fun q => d q i) p :=
    (QG.Geometry.partialD_continuous ((Energy.position_smooth hy sc).of_le (by norm_num)) i).continuousAt.comp hr
  have hsh : ContinuousAt (fun q => shiftPair (g q) (d q)) p := by
    unfold shiftPair
    exact continuousAt_finsetSum _ fun i _ => (continuousAt_shiftOf hg hh i).mul (hdc i)
  have hτ : ContinuousAt τ p := (((continuousAt_lapseOf hg hh hd).mul hπ).div
    (continuousAt_spatial_volume hg) (Real.sqrt_pos.mpr hh).ne').add hsh
  have hα (i : Index) : ContinuousAt (fun q => α q i) p :=
    Fin.cases hτ hdc i
  have hA : ContinuousAt A p :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hα i).mul (hα j)
  have hInv := metric_inv_continuousAt hg hd.ne
  have hTR : ContinuousAt (fun q => contract (g q)⁻¹ (A q) / 2) p :=
    (continuousAt_contract hInv hA).div_const 2
  have hStress : ContinuousAt (fun q => stressAt (g q) (α q)) p :=
    hA.sub (hTR.smul hg)
  have hRaise : ContinuousAt (fun q => raise (g q) (stressAt (g q) (α q))) p :=
    (hInv.mul hStress).mul hInv
  have hMass : ContinuousAt (fun q => massElement (g q)) p :=
    (Real.continuous_sqrt.comp continuous_id.neg).continuousAt.comp
      (continuous_id.matrix_det.continuousAt.comp hg)
  exact ((continuousAt_contract hm hRaise).const_mul (-(1 / 2 : ℝ))).mul hMass

private theorem isSymm_assemble {h : Mat3} (hh : h.IsSymm) (n : ℝ) (v : Axis → ℝ) :
    (assemble h n v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · exact hh.apply i j

private theorem continuous_liftMetric {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) : Continuous (liftMetric c y a) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hh (i j : Axis) : Continuous (fun x => spatialMetric c y a x i j) := (hr.metric i j).continuous
  have hv (i : Axis) := (hr.v i).continuous
  have hn : Continuous (fun x => 1 + a.2.1 x) := continuous_const.add hr.n.continuous
  have hb (i : Axis) : Continuous (fun x => ∑ j, spatialMetric c y a x i j * a.2.2 j x) :=
    continuous_finsetSum _ fun j _ => (hh i j).mul (hv j)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact (hn.pow 2).neg.add (continuous_finsetSum _ fun i _ => (hb i).mul (hv i))
  · exact hb j
  · exact hb i
  · exact hh i j

/-- The compact spatial source coefficient of the actual first-order action
with the canonical phase and auxiliary fields held fixed. -/
theorem action_metric_source_derivative {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    {m : Space3 → Tensor} (hmC : Continuous m) (hmK : HasCompactSupport m)
    (hmS : ∀ r, (m r).IsSymm) :
    HasDerivAt (fun s : ℝ => Energy.action c y (fun r => s • m r) a)
      (-(1 / 2 : ℝ) * ∫ r, contract (m r) (raise (liftMetric c y a r)
        (stressAt (liftMetric c y a r) (scalarGradient c y a r))) * massElement (liftMetric c y a r)) 0 := by
  let K := tsupport m
  let g := liftMetric c y a
  let γ (q : ℝ × Space3) := g q.2 + q.1 • m q.2
  let F (s : ℝ) (r : Space3) := Energy.source c y (fun r => s • m r) a r
  let D (s : ℝ) (r : Space3) := metricStressCoefficient y (γ (s,r)) (m r) r
  have hK : IsCompact K := hmK
  have hgC : Continuous g := continuous_liftMetric hr
  have hγ : Continuous γ := (hgC.comp continuous_snd).add (continuous_fst.smul (hmC.comp continuous_snd))
  have hγ₀ (r : Space3) : γ (0,r) = g r := by simp [γ]
  have hpos (r : Space3) : (spatialBlock (g r)).PosDef ∧ (g r).det < 0 := by
    simpa only [Pi.zero_apply, add_zero] using
      QG.Scalar.Geometry.zeroSource_margins (hr.positive r) (hr.lapse r)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ r ∈ K,
      0 < (spatialBlock (γ (s,r))).det ∧ (γ (s,r)).det < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro r _
    have h₁ : 0 < (spatialBlock (γ (0,r))).det := by rw [hγ₀]; exact (hpos r).1.det_pos
    have h₂ : (γ (0,r)).det < 0 := by rw [hγ₀]; exact (hpos r).2
    exact (((spatialBlock_continuous.comp hγ).matrix_det.continuousAt.eventually
      (lt_mem_nhds h₁)).and (hγ.matrix_det.continuousAt.eventually (gt_mem_nhds h₂)))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  have hU₀ : (0 : ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb, hb⟩
  have hup {q : ℝ × Space3} (hq : q ∈ Icc (-b) b ×ˢ K) :
      0 < (spatialBlock (γ q)).det ∧ (γ q).det < 0 := by
    apply hsub _ q.2 hq.2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hq.1).trans_lt (half_lt_self hε)
  have hF : ContinuousOn (fun q : ℝ × Space3 => F q.1 q.2) (Icc (-b) b ×ˢ K) := by
    intro q hq
    exact ((continuousAt_scalarHamiltonian hy hγ.continuousAt continuous_snd.continuousAt
      (hup hq).1 (hup hq).2).sub (continuousAt_scalarHamiltonian hy
        (hgC.comp continuous_snd).continuousAt continuous_snd.continuousAt
        (hpos q.2).1.det_pos (hpos q.2).2)).continuousWithinAt
  have hD : ContinuousOn (fun q : ℝ × Space3 => D q.1 q.2) (Icc (-b) b ×ˢ K) := by
    intro q hq
    have h := continuousAt_metricStressCoefficient hy hγ.continuousAt
      (hmC.comp continuous_snd).continuousAt continuous_snd.continuousAt (hup hq).1 (hup hq).2
    exact h.continuousWithinAt
  have hder (r : Space3) (hrK : r ∈ K) (s : ℝ) (hs : s ∈ Icc (-b) b) :
      HasDerivAt (fun u => F u r) (D s r) s := by
    have hgS : (g r).IsSymm := isSymm_assemble
      (Matrix.isHermitian_iff_isSymm.mp (hr.positive r).1) _ _
    have hsS : (γ (s,r)).IsSymm := hgS.add ((hmS r).smul s)
    have hd := scalarHamiltonian_metric_derivative y (γ (s,r)) (m r) r hsS (hmS r)
      (hup ⟨hs,hrK⟩).1 (hup ⟨hs,hrK⟩).2
    have htrans : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id' s).sub_const s
    have hc := (hd.scomp_of_eq s htrans (sub_self s).symm).sub_const (scalarHamiltonian y (g r) r)
    have he : (fun u => F u r) = fun u =>
        scalarHamiltonian y (γ (s,r) + (u-s) • m r) r - scalarHamiltonian y (g r) r := by
      funext u
      change scalarHamiltonian y (g r + u • m r) r - _ =
        scalarHamiltonian y (g r + s • m r + (u-s) • m r) r - _
      rw [add_assoc, ← add_smul, show s + (u-s) = u by ring]
    rw [he]
    simpa only [Function.comp_def, one_smul, metricStressCoefficient, D] using hc
  have hi := QG.Scalar.Geometry.compact_integral_hasDerivAt hK hU₀ hF hD hder
  have hFglobal (s : ℝ) : (∫ r in K, F s r) = ∫ r, F s r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r h => Energy.source_off c y _ a r
      (by rw [image_eq_zero_of_notMem_tsupport h, smul_zero])
  let S (r : Space3) := contract (m r) (raise (g r) (stressAt (g r) (scalarGradient c y a r))) *
    massElement (g r)
  have hSglobal : (∫ r in K, S r) = ∫ r, S r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r h =>
      by simp [S, image_eq_zero_of_notMem_tsupport h, contract]
  have hD₀ (r : Space3) : D 0 r = -(1 / 2 : ℝ) * S r := by
    dsimp only [D]
    rw [hγ₀]
    have hα := scalarGradient_time c y a r (hr.positive r) (hr.lapse r)
    have he : (Fin.cases (lapseOf (g r) * velocity y sc r / Real.sqrt (spatialBlock (g r)).det +
        shiftPair (g r) (fun i => partialD (position y sc) i r))
        (fun i => partialD (position y sc) i r) : Form4) = scalarGradient c y a r := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i
      · exact hα.symm
      · rfl
    dsimp only [metricStressCoefficient]
    rw [he]
    simp only [S, mul_assoc]
  have hcoef : (∫ r in K, D 0 r) = -(1 / 2 : ℝ) * ∫ r, S r := by
    simp only [hD₀, integral_const_mul, hSglobal]
  rw [hcoef] at hi
  have haction := hi.const_add (Energy.functional c (Energy.data y) (Energy.potentials a) (Energy.multipliers a))
  apply haction.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    change _ = Energy.functional c _ _ _ + ∫ r in K, F s r
    rw [hFglobal]
    rfl

private theorem isSymm_liftMetric_of_regular {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (v : Aux) (r : Space3) : (liftMetric c y v r).IsSymm := by
  apply isSymm_assemble
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · have h := (Matrix.isHermitian_iff_isSymm.mp (hr.positive r).1).apply i j
    change (spatialMetric c y a r) j i = (spatialMetric c y a r) i j at h
    simpa only [spatialMetric, Matrix.of_apply, kr, ite_eq_right hij, ite_eq_right (Ne.symm hij),
      mul_zero, zero_add] using h

set_option maxHeartbeats 1000000 in
/-- The sourced action along a stationary auxiliary path has the fixed-lift coefficient.
The source term requires joint continuity only on its compact spatial support. -/
theorem action_metric_source_stationary_envelope {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    {m : Space3 → Tensor} (hmC : Continuous m) (hmK : HasCompactSupport m)
    (hmS : ∀ r, (m r).IsSymm) {v : ℝ → Aux} (hv : v 0 = a)
    (hstationary : HasDerivAt (fun b : ℝ => Energy.action c y 0 (v b)) 0 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlift : ContinuousOn (fun q : ℝ × Space3 => liftMetric c y (v q.1) q.2)
      (Ioo (-ρ) ρ ×ˢ tsupport m)) :
    HasDerivAt (fun s : ℝ => Energy.action c y (fun r => s • m r) (v s))
      (-(1 / 2 : ℝ) * ∫ r, contract (m r) (raise (liftMetric c y a r)
        (stressAt (liftMetric c y a r) (scalarGradient c y a r))) * massElement (liftMetric c y a r)) 0 := by
  let K := tsupport m
  let J := Ioo (-ρ) ρ
  let Q := ((univ : Set ℝ) ×ˢ J) ×ˢ K
  let G (q : (ℝ × ℝ) × Space3) := liftMetric c y (v q.1.2) q.2
  let γ (q : (ℝ × ℝ) × Space3) := G q + q.1.1 • m q.2
  let F (q : ℝ × ℝ) (r : Space3) := Energy.source c y (fun r => q.1 • m r) (v q.2) r
  let D (q : ℝ × ℝ) (r : Space3) := metricStressCoefficient y (γ (q,r)) (m r) r
  have hK : IsCompact K := hmK
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hρ, hρ⟩
  let proj (q : (ℝ × ℝ) × Space3) : ℝ × Space3 := (q.1.2,q.2)
  have hproj : Continuous proj := by
    unfold proj
    fun_prop
  have hmap : MapsTo proj Q (J ×ˢ K) := by
    intro q hx
    change (_ ∈ (univ : Set ℝ) ∧ q.1.2 ∈ J) ∧ q.2 ∈ K at hx
    change q.1.2 ∈ J ∧ q.2 ∈ K
    exact ⟨hx.1.2,hx.2⟩
  have hG : ContinuousOn G Q := by
    change ContinuousOn ((fun q : ℝ × Space3 => liftMetric c y (v q.1) q.2) ∘ proj) Q
    change ContinuousOn (fun q : ℝ × Space3 => liftMetric c y (v q.1) q.2) (J ×ˢ K) at hlift
    exact ContinuousOn.comp hlift (show ContinuousOn proj Q from hproj.continuousOn) hmap
  have hsource : Continuous (fun q : (ℝ × ℝ) × Space3 => q.1.1 • m q.2) :=
    (continuous_fst.fst : Continuous (fun q : (ℝ × ℝ) × Space3 => q.1.1)).smul
      (hmC.comp continuous_snd)
  have hγ : ContinuousOn γ Q := hG.add hsource.continuousOn
  have hbase (r : Space3) : (spatialBlock (γ ((0,0),r))).PosDef ∧ (γ ((0,0),r)).det < 0 := by
    simpa only [γ, G, hv, zero_smul, add_zero, Pi.zero_apply] using
      QG.Scalar.Geometry.zeroSource_margins (hr.positive r) (hr.lapse r)
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0,0) : ℝ × ℝ), ∀ r ∈ K,
      0 < (spatialBlock (γ (q,r))).det ∧ (γ (q,r)).det < 0 := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let V : Set ((ℝ × ℝ) × K) := {q | q.1.2 ∈ J}
    let ι (q : (ℝ × ℝ) × K) : (ℝ × ℝ) × Space3 := (q.1, q.2.val)
    have hV : IsOpen V := isOpen_Ioo.preimage continuous_fst.snd
    have hι : Continuous ι := by
      unfold ι
      fun_prop
    have hιmap : MapsTo ι V Q := fun q hq => ⟨⟨mem_univ _, hq⟩, q.2.property⟩
    have hc : ContinuousOn (γ ∘ ι) V :=
      hγ.comp hι.continuousOn hιmap
    have hh : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0,0) : ℝ × ℝ), ∀ r : K,
        0 < (spatialBlock (γ (q,r.val))).det ∧ (γ (q,r.val)).det < 0 := by
      have hh := (isCompact_univ (X := K)).eventually_forall_of_forall_eventually
        (P := fun q (r : K) => 0 < (spatialBlock (γ (q,r.val))).det ∧ (γ (q,r.val)).det < 0)
        (x₀ := ((0,0) : ℝ × ℝ))
      apply (hh ?_).mono
      · exact fun _ hx r => hx r (mem_univ r)
      · intro r _
        have hmem : ((0,0),r) ∈ V := h0J
        have hc' := (hc _ hmem).continuousAt (hV.mem_nhds hmem)
        exact (continuous_id.matrix_det.continuousAt.comp
          (spatialBlock_continuous.continuousAt.comp hc')).eventually
            (lt_mem_nhds (hbase r.val).1.det_pos) |>.and
          ((continuous_id.matrix_det.continuousAt.comp hc').eventually (gt_mem_nhds (hbase r.val).2))
    exact hh.mono fun _ h r hrK => h ⟨r,hrK⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let b := min η ρ / 2
  let I := Icc (-b) b
  let U := I ×ˢ I
  have hb : 0 < b := half_pos (lt_min hη hρ)
  have hbη : b < η := (half_lt_self (lt_min hη hρ)).trans_le (min_le_left _ _)
  have hbρ : b < ρ := (half_lt_self (lt_min hη hρ)).trans_le (min_le_right _ _)
  have h0I : (0 : ℝ) ∈ I := abs_le.mp (by simpa only [abs_zero] using hb.le)
  have hU : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hsub : U ×ˢ K ⊆ Q := by
    intro q hq
    exact ⟨⟨mem_univ _, abs_lt.mp ((abs_le.mpr hq.1.2).trans_lt hbρ)⟩, hq.2⟩
  have hup (q : ℝ × ℝ) (hq : q ∈ U) (r : Space3) (hrK : r ∈ K) :
      0 < (spatialBlock (γ (q,r))).det ∧ (γ (q,r)).det < 0 := by
    apply hball _ r hrK
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt ((abs_le.mpr hq.1).trans_lt hbη) ((abs_le.mpr hq.2).trans_lt hbη)
  have hbaseMargins (q : ℝ × ℝ) (hq : q ∈ U) (r : Space3) (hrK : r ∈ K) :
      0 < (spatialBlock (G (q,r))).det ∧ (G (q,r)).det < 0 := by
    simpa only [γ, G, zero_smul, add_zero] using hup (0,q.2) ⟨h0I,hq.2⟩ r hrK
  have hFc : ContinuousOn (fun q : (ℝ × ℝ) × Space3 => F q.1 q.2) (U ×ˢ K) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_iff_continuousAt.mpr
    intro q
    have hγ' := (continuousOn_iff_continuous_domRestrict.mp (hγ.mono hsub)).continuousAt (x := q)
    have hG' := (continuousOn_iff_continuous_domRestrict.mp (hG.mono hsub)).continuousAt (x := q)
    have hr' := (continuous_snd.comp continuous_subtype_val).continuousAt (x := q)
    have hs := hup q.val.1 q.property.1 q.val.2 q.property.2
    have ht := hbaseMargins q.val.1 q.property.1 q.val.2 q.property.2
    exact (continuousAt_scalarHamiltonian hy hγ' hr' hs.1 hs.2).sub
      (continuousAt_scalarHamiltonian hy hG' hr' ht.1 ht.2)
  have hDc : ContinuousOn (fun q : (ℝ × ℝ) × Space3 => D q.1 q.2) (U ×ˢ K) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_iff_continuousAt.mpr
    intro q
    have hγ' := (continuousOn_iff_continuous_domRestrict.mp (hγ.mono hsub)).continuousAt (x := q)
    have hr' := (continuous_snd.comp continuous_subtype_val).continuousAt (x := q)
    have hs := hup q.val.1 q.property.1 q.val.2 q.property.2
    exact continuousAt_metricStressCoefficient hy hγ' (hmC.continuousAt.comp hr') hr' hs.1 hs.2
  have hder (r : Space3) (hrK : r ∈ K) (s d : ℝ) (hs : s ∈ I) (hd : d ∈ I) :
      HasDerivAt (fun u => F (u,d) r) (D (s,d) r) s := by
    have hγS := (isSymm_liftMetric_of_regular hr (v d) r).add ((hmS r).smul s)
    have hsign := hup (s,d) ⟨hs,hd⟩ r hrK
    have hh := scalarHamiltonian_metric_derivative y (γ ((s,d),r)) (m r) r hγS
      (hmS r) hsign.1 hsign.2
    have htrans : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id' s).sub_const s
    have hc := (hh.scomp_of_eq s htrans (sub_self s).symm).sub_const (scalarHamiltonian y (G ((s,d),r)) r)
    have he : (fun u => F (u,d) r) = fun u =>
        scalarHamiltonian y (γ ((s,d),r) + (u-s) • m r) r - scalarHamiltonian y (G ((s,d),r)) r := by
      funext u
      change scalarHamiltonian y (G ((s,d),r) + u • m r) r - _ =
        scalarHamiltonian y (G ((s,d),r) + s • m r + (u-s) • m r) r - _
      rw [add_assoc, ← add_smul, show s + (u-s) = u by ring]
    rw [he]
    simpa only [Function.comp_def, one_smul, metricStressCoefficient, D] using hc
  let B (s d : ℝ) := ∫ r in K, F (s,d) r
  let C (s d : ℝ) := ∫ r in K, D (s,d) r
  have hB₀ (d : ℝ) : B 0 d = 0 := by simp [B, F, Energy.source]
  have hC : ContinuousAt (fun q : ℝ × ℝ => C q.1 q.2) (0,0) := by
    apply (QG.Scalar.Geometry.compactParam_integral_continuousOn hU hK hDc).continuousAt
    apply mem_interior_iff_mem_nhds.mp
    rw [show U = Icc (-b) b ×ˢ Icc (-b) b by rfl, interior_prod_eq, interior_Icc]
    exact ⟨⟨neg_lt_zero.mpr hb, hb⟩, ⟨neg_lt_zero.mpr hb, hb⟩⟩
  have hBder (s : ℝ) (hs : s ∈ Ioo (-b) b) (d : ℝ) (hd : d ∈ Ioo (-b) b) :
      HasDerivAt (fun u => B u d) (C s d) s := by
    let f (q : ℝ × Space3) : (ℝ × ℝ) × Space3 := ((q.1,d),q.2)
    have hf : Continuous f := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have hmaps : MapsTo f (I ×ˢ K) (U ×ˢ K) :=
      fun _ hq => ⟨⟨hq.1,Ioo_subset_Icc_self hd⟩, hq.2⟩
    exact QG.Scalar.Geometry.compact_integral_hasDerivAt hK hs (hFc.comp hf.continuousOn hmaps)
      (hDc.comp hf.continuousOn hmaps) (fun r hrK u hu => hder r hrK u d hu (Ioo_subset_Icc_self hd))
  have hdiag := diagonal_hasDerivAt_of_horizontal hb hB₀ hC hBder
  have hfixed : HasDerivAt (fun s => B s 0) (C 0 0) 0 :=
    hBder 0 ⟨neg_lt_zero.mpr hb,hb⟩ 0 ⟨neg_lt_zero.mpr hb,hb⟩
  have hFglobal (s d : ℝ) : B s d = ∫ r, F (s,d) r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r h => Energy.source_off c y _ (v d) r
      (by rw [image_eq_zero_of_notMem_tsupport h, smul_zero])
  have haction (s d : ℝ) :
      Energy.action c y (fun r => s • m r) (v d) = Energy.action c y 0 (v d) + B s d := by
    rw [hFglobal]
    simp [Energy.action, F, Energy.source]
  have hfixed' : HasDerivAt (fun s : ℝ => Energy.action c y (fun r => s • m r) a) (C 0 0) 0 := by
    refine ((hfixed.const_add (Energy.action c y 0 (v 0))).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun s => by simpa only [hv] using haction s 0
  have hcoef := hfixed'.unique (action_metric_source_derivative hy hr hmC hmK hmS)
  rw [← hcoef]
  have hres := (hstationary.add hdiag).congr_of_eventuallyEq (Eventually.of_forall fun s => haction s s)
  simpa only [zero_add] using hres

end QG.Scalar.Fields
