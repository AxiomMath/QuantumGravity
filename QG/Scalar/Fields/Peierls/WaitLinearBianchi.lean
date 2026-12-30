import QG.Scalar.Fields.Peierls.WaitEulerBianchi
import QG.Scalar.Fields.Peierls.WaitParameterDerivative
import QG.Scalar.Fields.Peierls.MetricWaveVariation

/-! Linearization of the contracted identity at an Einstein–scalar solution. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel

def covariantTensorDerivative (g T : Metric4) (i j k : Index) (p : Four) : ℝ :=
  d4 (fun q => T q j k) i p -
    ∑ a, (connection g p a i j * T p a k + connection g p a i k * T p j a)

def ricciScalarDefect (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four) : Tensor :=
  Matrix.of fun i j => ricci g p i j - γ / 2 * (d4 φ i p * d4 φ j p)

theorem linearized_bianchi_from_affine_family {g m : Metric4} {φ ψ : Function4} {p : Four}
    (γ : ℝ)
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p)
    (hm : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p)
    (hu : IsUnit (g p).det) (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hbase : ∀ᶠ q in 𝓝 p, ricciScalarDefect γ g φ q = 0)
    (hbox : box g φ p = 0)
    (hVjoint : ∀ a b, ContDiffAt ℝ 2
      (fun z : ℝ × Four => ricciScalarDefect γ (affineMetric g m z.1) (affineScalar φ ψ z.1) z.2 a b)
      (0,p))
    (hVnear : ∀ᶠ q in 𝓝 p, (∀ a b, ContDiffAt ℝ 2 (fun r => g r a b) q) ∧
      (∀ a b, ContDiffAt ℝ 2 (fun r => m r a b) q) ∧ IsUnit (g q).det ∧
        DifferentiableAt ℝ φ q ∧ DifferentiableAt ℝ ψ q)
    (k : Index)
    (hWard : ∀ᶠ t in 𝓝 (0 : ℝ),
      let gₜ := affineMetric g m t
      let φₜ := affineScalar φ ψ t
      let Tₜ := ricciScalarDefect γ gₜ φₜ
      (∑ b, ∑ j, (gₜ p)⁻¹ b j * (covariantTensorDerivative gₜ Tₜ j b k p -
        covariantTensorDerivative gₜ Tₜ k b j p / 2)) =
        -γ / 2 * box gₜ φₜ p * d4 φₜ k p) :
    let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation γ g m φ ψ q)
    (∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
      covariantTensorDerivative g T k b j p / 2)) =
      -γ / 2 * scalarWaveVariation g m φ ψ p * d4 φ k p := by
  intro T
  let gₜ := affineMetric g m
  let φₜ := affineScalar φ ψ
  let A (t : ℝ) := ricciScalarDefect γ (gₜ t) (φₜ t)
  have hAnear (a b : Index) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun t => A t q a b) (T q a b) 0 := by
    filter_upwards [hVnear] with q hq
    exact hasDerivAt_metricScalarRicci_affine hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 γ a b
  have hA (a b : Index) := (hAnear a b).self_of_nhds
  have hA₀ (a b : Index) : (fun q => A 0 q a b) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hbase] with q hq
    simpa only [A, gₜ, φₜ, affineMetric_zero, affineScalar_zero, Matrix.zero_apply] using
      congrArg (fun M : Tensor => M a b) hq
  have hA₀val (a b : Index) : A 0 p a b = 0 := (hA₀ a b).eq_of_nhds
  have hA₀d (i a b : Index) : d4 (fun q => A 0 q a b) i p = 0 := by
    unfold d4
    rw [(hA₀ a b).fderiv_eq]
    simp
  have hDA (i a b : Index) :
      HasDerivAt (fun t => d4 (fun q => A t q a b) i p) (d4 (fun q => T q a b) i p) 0 :=
    hasDerivAt_d4_of_family (hVjoint a b) (hAnear a b) i
  have hconn (a i j : Index) := hasDerivAt_connection_affine
    (fun b c => (hg b c).differentiableAt (by norm_num))
    (fun b c => (hm b c).differentiableAt (by norm_num)) hu a i j
  have hproduct (a i j b c : Index) :
      HasDerivAt (fun t => connection (gₜ t) p a i j * A t p b c)
        (connection g p a i j * T p b c) 0 := by
    have h := (hconn a i j).mul (hA b c)
    change HasDerivAt (fun t => connection (gₜ t) p a i j * A t p b c)
      (connectionVariation g m p a i j * A 0 p b c + connection (gₜ 0) p a i j * T p b c) 0 at h
    simpa only [gₜ, affineMetric_zero, hA₀val, mul_zero, zero_add] using h
  have hcov (i j k : Index) :
      HasDerivAt (fun t => covariantTensorDerivative (gₜ t) (A t) i j k p)
        (covariantTensorDerivative g T i j k p) 0 :=
    (hDA i j k).sub (HasDerivAt.fun_sum fun a _ =>
      (hproduct a i j a k).add (hproduct a i k j a))
  have hcov₀ (i j k : Index) : covariantTensorDerivative (gₜ 0) (A 0) i j k p = 0 := by
    simp only [covariantTensorDerivative, hA₀d, hA₀val, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  have hleft (b j : Index) :
      HasDerivAt (fun t => (gₜ t p)⁻¹ b j * (covariantTensorDerivative (gₜ t) (A t) j b k p -
        covariantTensorDerivative (gₜ t) (A t) k b j p / 2))
        ((g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
          covariantTensorDerivative g T k b j p / 2)) 0 := by
    have hI := hasDerivAt_inverseMetric_entry (g p) (m p) hu b j
    have h := hI.mul ((hcov j b k).sub ((hcov k b j).div_const 2))
    change HasDerivAt (fun t => (gₜ t p)⁻¹ b j * (covariantTensorDerivative (gₜ t) (A t) j b k p -
      covariantTensorDerivative (gₜ t) (A t) k b j p / 2)) _ 0 at h
    simpa only [Pi.mul_apply, Pi.sub_apply, hcov₀, zero_div, sub_zero, mul_zero, zero_add,
      zero_smul, add_zero] using h
  have hr := hasDerivAt_box_affine
    (fun b c => (hg b c).differentiableAt (by norm_num))
    (fun b c => (hm b c).differentiableAt (by norm_num)) hu hφ hψ
  have hφd : HasDerivAt (fun t => d4 (φₜ t) k p) (d4 ψ k p) 0 := by
    simp only [φₜ, d4_affine (hφ.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))]
    exact hasDerivAt_affine_value ..
  have hright : HasDerivAt (fun t => -γ / 2 * box (gₜ t) (φₜ t) p * d4 (φₜ t) k p)
      (-γ / 2 * scalarWaveVariation g m φ ψ p * d4 φ k p) 0 := by
    have h := (hr.const_mul (-γ / 2)).mul hφd
    change HasDerivAt (fun t => -γ / 2 * box (gₜ t) (φₜ t) p * d4 (φₜ t) k p) _ 0 at h
    simpa only [gₜ, φₜ, affineMetric_zero, affineScalar_zero, hbox, mul_zero, zero_mul,
      add_zero] using h
  have hsum := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hleft b j
  have hw : (fun t => -γ / 2 * box (gₜ t) (φₜ t) p * d4 (φₜ t) k p) =ᶠ[𝓝 0]
      fun t => ∑ b, ∑ j, (gₜ t p)⁻¹ b j * (covariantTensorDerivative (gₜ t) (A t) j b k p -
        covariantTensorDerivative (gₜ t) (A t) k b j p / 2) := by
    filter_upwards [hWard] with t ht using ht.symm
  exact (hsum.congr_of_eventuallyEq hw).unique hright

end QG.Scalar.Fields
