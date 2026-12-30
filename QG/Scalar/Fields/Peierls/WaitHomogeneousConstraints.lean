import QG.Scalar.Fields.Peierls.WaitGaugeEulerTransport
import QG.Scalar.Fields.Peierls.MetricWaveVariation
import QG.Scalar.Fields.Peierls.WaitAuxiliaryEinsteinTrace
import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalData

/-! Homogeneous Euler derivatives in the covariant constraint projections. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Canonical.ProperChange
open private tensorDeriv_mul from QG.Scalar.Fields.Peierls.MetricWaveVariation
open private tensorEval_hasDerivAt from QG.Scalar.Fields.Peierls.WaitGaugeEulerTransport

/-- In the ADM frame, the normal-spatial Einstein residual is exactly
the corresponding mixed Ricci residual with its scalar flux subtracted. -/
theorem framedEinsteinResidual_mixed {h : Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {p : Four} (H : RegularADM h N V p)
    (c : Constants) (j : Axis) :
    let Q := admFrame V p
    let g := admMetric h N V
    (Qᵀ * (ein g p - (c.gamma / 2) • stress g φ p) * Q) 0 j.succ =
      (Qᵀ * ricci g p * Q) 0 j.succ -
        (c.gamma / 2) * (normalD V φ p * d4 φ j.succ p) := by
  intro Q g
  have hBlock : (Qᵀ * g p * Q) 0 j.succ = 0 := by
    change frameMetric (admMetric h N V) (admFrame V) p 0 j.succ = 0
    rw [admFrame_metric p (Matrix.isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)]
    rfl
  have hDyad : (Qᵀ * scalarDyad φ p * Q) 0 j.succ =
      normalD V φ p * d4 φ j.succ p := by
    change ((admFrame V p)ᵀ * scalarDyad φ p * admFrame V p) 0 j.succ = _
    rw [frameScalarDyad]
    rfl
  rw [← traceAdjust_ricciResidual, traceAdjust, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, hBlock, smul_zero, sub_zero]
  rw [ricciResidual, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, hDyad]
  rfl

/-- Lowering both Euler indices at a solved background preserves the zero
derivative. The affine perturbation uses the same metric in the residual
and the index conversion. -/
theorem hasDerivAt_einsteinResidual_of_homogeneous {c : Constants}
    {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hdet : IsUnit (g p).det) (hsol : fieldEq c g φ p = 0)
    (hE : HasDerivAt (fun s : ℝ => fieldEq c (g + s • m) (φ + s • ψ) p) 0 0)
    (i j : Index) :
    HasDerivAt (fun s : ℝ => (ein (g + s • m) p -
      (c.gamma / 2) • stress (g + s • m) (φ + s • ψ) p) i j) 0 0 := by
  let A (s : ℝ) := (g + s • m) p
  let E (s : ℝ) := (fieldEq c (g + s • m) (φ + s • ψ) p).1
  have hA₀ : A 0 = g p := by simp [A]
  have hE₀ : E 0 = 0 := by simpa [E] using congrArg Prod.fst hsol
  have hA (k l : Index) : HasDerivAt (fun s => A s k l) (m p k l) 0 := by
    simpa only [A,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (m p k l)).const_add (g p k l))
  have hE' (k l : Index) : HasDerivAt (fun s => E s k l) 0 0 := tensorEval_hasDerivAt hE k l
  have hD : HasDerivAt (fun s => (A s * E s * A s) i j) 0 0 := by
    simpa only [hE₀,mul_zero,zero_mul,add_zero,zero_add,Matrix.zero_apply] using
      tensorDeriv_mul (tensorDeriv_mul (D := m p) (E := 0) hA hE') hA i j
  have hAc : Continuous A := by
    change Continuous (fun s : ℝ => g p + s • m p)
    fun_prop
  have hdetC : ContinuousAt (fun s => (A s).det) 0 := by fun_prop
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), IsUnit (A s).det := by
    have hne := hdetC.eventually_ne (show (A 0).det ≠ 0 from hA₀.symm ▸ hdet.ne_zero)
    exact hne.mono fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hγ : c.gamma ≠ 0 :=
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hLower (s : ℝ) (hs : IsUnit (A s).det) :
      (-c.gamma) • (A s * E s * A s) =
        ein (g + s • m) p - (c.gamma / 2) • stress (g + s • m) (φ + s • ψ) p := by
    let T := (-c.gamma⁻¹) • ein (g + s • m) p +
      (2 : ℝ)⁻¹ • stress (g + s • m) (φ + s • ψ) p
    change (-c.gamma) • (A s * ((A s)⁻¹ * T * (A s)⁻¹) * A s) = _
    have h : A s * ((A s)⁻¹ * T * (A s)⁻¹) * A s = T := by
      calc
        _ = (A s * (A s)⁻¹) * T * ((A s)⁻¹ * A s) := by simp only [Matrix.mul_assoc]
        _ = T := by rw [Matrix.mul_nonsing_inv _ hs, Matrix.nonsing_inv_mul _ hs,
          Matrix.one_mul, Matrix.mul_one]
    rw [h]
    dsimp only [T]
    rw [smul_add, smul_smul, smul_smul,
      show -c.gamma * -c.gamma⁻¹ = 1 by field_simp, one_smul,
      show -c.gamma * (2 : ℝ)⁻¹ = -(c.gamma / 2) by ring, neg_smul, sub_eq_add_neg]
  have h := hD.const_mul (-c.gamma)
  rw [mul_zero] at h
  exact h.congr_of_eventuallyEq (hNear.mono fun s hs =>
    (congrArg (fun T : Tensor => T i j) (hLower s hs)).symm)

/-- All components in a differentiable ADM frame still have the zero
derivative. The derivative of the frame multiplies the solved residual. -/
theorem hasDerivAt_framedEinsteinResidual_of_homogeneous {c : Constants}
    {g m : Metric4} {φ ψ : Function4} {p : Four} {Q : ℝ → Tensor}
    (hdet : IsUnit (g p).det) (hsol : fieldEq c g φ p = 0)
    (hE : HasDerivAt (fun s : ℝ => fieldEq c (g + s • m) (φ + s • ψ) p) 0 0)
    (hQ : ∀ i j, DifferentiableAt ℝ (fun s => Q s i j) 0) (i j : Index) :
    HasDerivAt (fun s : ℝ => ((Q s)ᵀ * (ein (g + s • m) p -
      (c.gamma / 2) • stress (g + s • m) (φ + s • ψ) p) * Q s) i j) 0 0 := by
  let E (s : ℝ) := ein (g + s • m) p - (c.gamma / 2) • stress (g + s • m) (φ + s • ψ) p
  have hE₀ : E 0 = 0 := by
    have h := congrArg Prod.fst hsol
    have hγ : c.gamma ≠ 0 :=
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
    let A := g p
    let T := (-c.gamma⁻¹) • ein g p + (2 : ℝ)⁻¹ • stress g φ p
    change A⁻¹ * T * A⁻¹ = 0 at h
    have hT : T = 0 := by
      calc
        T = A * (A⁻¹ * T * A⁻¹) * A := by
          symm
          calc
            _ = (A * A⁻¹) * T * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
            _ = T := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet,
              Matrix.one_mul, Matrix.mul_one]
        _ = 0 := by rw [h,mul_zero,zero_mul]
    have h := congrArg (fun D : Tensor => (-c.gamma) • D) hT
    dsimp only [T] at h
    rw [smul_add, smul_smul, smul_smul,
      show -c.gamma * -c.gamma⁻¹ = 1 by field_simp, one_smul,
      show -c.gamma * (2 : ℝ)⁻¹ = -(c.gamma / 2) by ring, neg_smul, ← sub_eq_add_neg,
      smul_zero] at h
    simpa [E] using h
  let D : Tensor := Matrix.of fun a b => deriv (fun s => Q s a b) 0
  have hQ' (a b : Index) : HasDerivAt (fun s => Q s a b) (D a b) 0 :=
    (hQ a b).hasDerivAt
  have hQT (a b : Index) : HasDerivAt (fun s => (Q s)ᵀ a b) (Dᵀ a b) 0 :=
    hQ' b a
  have hE' (a b : Index) : HasDerivAt (fun s => E s a b) ((0 : Tensor) a b) 0 := by
    exact hasDerivAt_einsteinResidual_of_homogeneous hdet hsol hE a b
  simpa only [hE₀,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.zero_apply]
    using tensorDeriv_mul (tensorDeriv_mul hQT hE') hQ' i j

/-- An off-shell ADM constraint formula with a nonzero lapse-volume
coefficient transfers the homogeneous Euler derivative to the canonical
constraint. No differentiability of the constraint is assumed. -/
theorem hasDerivAt_constraint_of_framedEinsteinResidual {c : Constants}
    {g m : Metric4} {φ ψ : Function4} {p : Four} {Q : ℝ → Tensor}
    (hdet : IsUnit (g p).det) (hsol : fieldEq c g φ p = 0)
    (hE : HasDerivAt (fun s : ℝ => fieldEq c (g + s • m) (φ + s • ψ) p) 0 0)
    (hQ : ∀ i j, DifferentiableAt ℝ (fun s => Q s i j) 0)
    (i j : Index) {w C : ℝ → ℝ} (hw : DifferentiableAt ℝ w 0)
    (hw₀ : w 0 ≠ 0) (hC₀ : C 0 = 0)
    (hConstraint : (fun s : ℝ => w s * C s) =ᶠ[𝓝 0] fun s =>
      ((Q s)ᵀ * (ein (g + s • m) p -
        (c.gamma / 2) • stress (g + s • m) (φ + s • ψ) p) * Q s) i j) :
    HasDerivAt C 0 0 := by
  have hProjection := hasDerivAt_framedEinsteinResidual_of_homogeneous hdet hsol hE hQ i j
  have hD := hProjection.congr_of_eventuallyEq hConstraint
  have h := hD.div hw.hasDerivAt hw₀
  simp only [hC₀,mul_zero,zero_mul,sub_zero,zero_div] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hw.continuousAt.eventually_ne hw₀] with s hs
  change C s = w s * C s / w s
  rw [mul_comm, mul_div_cancel_right₀ _ hs]

/-- The four constraints of the actual Legendre data on every interior
slice of the signed wait follow from the same stationary branch. -/
theorem wait_development_sliceConstrained {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {t : ℝ} (ht : t ∈ interior d i) :
    SliceConstrained c (sliceData c (waitDevelopment e d i) t) := by
  intro r
  refine ⟨wait_development_constraint e hd hi ht r, fun j => ?_⟩
  let y := Canonical.segment e d i t
  let a := e.lift y
  let z := Canonical.Energy.data y
  let b := Canonical.Energy.potentials a
  let A : SliceData := (spatialMetric c y a, spatialMomentum c y a, position y sc, velocity y sc)
  have hBr := segment_branch e hd hi ht
  have hC := (QG.Scalar.Geometry.stationary_adm_equations hBr.smooth hBr.stationary r).2 j
  change QG.Geometry.SpatialSimilarity.momentumResidual c z b r j = 0 at hC
  have hh : (sliceFields c A).metric c slicePotentials = z.metric c b :=
    (sliceFields_metric c A).trans (Canonical.Energy.metric_data c y a).symm
  have hP : (sliceFields c A).momentum c slicePotentials = z.momentum c b :=
    (sliceFields_momentum c A).trans (Canonical.Energy.momentum_data c y a).symm
  have hφ : (sliceFields c A).phi = z.phi := rfl
  have hπ : (sliceFields c A).pi = z.pi := rfl
  rw [wait_development_sliceData e hd hi ht]
  change QG.Geometry.SpatialSimilarity.momentumResidual c (sliceFields c A) slicePotentials r j = 0
  simpa only [QG.Geometry.SpatialSimilarity.momentumResidual, hh, hP, hφ, hπ] using hC

end QG.Scalar.Fields
