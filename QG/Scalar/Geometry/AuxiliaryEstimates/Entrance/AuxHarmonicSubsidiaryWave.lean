import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicReducedField
import QG.Scalar.Fields.Peierls.WaitEulerBianchi
import QG.Scalar.Fields.Peierls.WaitGaugePropagation

/-! The homogeneous nonlinear subsidiary equation for the contracted
connection of a reduced Einstein–scalar solution. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

/-- Use the same covariant harmonic source in each column so the existing
covector wave and covariant Hessian apply directly. -/
def harmonicSourceColumns (g : Metric4) (p : Four) : Tensor :=
  Matrix.of fun i _ => harmonicSource g i p

/-- The connection term converting the coordinate gradient in the reduced
Ricci defect to a covariant gradient. -/
def harmonicSourceConnection (g : Metric4) (p : Four) : Tensor :=
  Matrix.of fun i j => ∑ a, connection g p a i j * harmonicSource g a p

private theorem harmonicSource_smooth {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (i : Index) :
    ContDiffOn ℝ ∞ (harmonicSource g i) S := by
  unfold harmonicSource
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (inv_contDiffOn_entries hg (fun q hq => (hu q hq).ne_zero) a b).mul ?_
  exact (contDiffOn_d4_of_isOpen hS (hg b i) a).sub
    ((contDiffOn_d4_of_isOpen hS (hg a b) i).div_const 2)

private theorem traceDivergence_add_germ {g T A B : Metric4} {p : Four}
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) p)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) p)
    (he : T =ᶠ[𝓝 p] fun q => A q + B q) (k : Index) :
    tensorTraceDivergence g T p k =
      tensorTraceDivergence g A p k + tensorTraceDivergence g B p k := by
  have hval (i j : Index) : T p i j = A p i j + B p i j :=
    congrArg (fun M : Tensor => M i j) he.eq_of_nhds
  have hd (i j k : Index) : d4 (fun q => T q j k) i p =
      d4 (fun q => A q j k) i p + d4 (fun q => B q j k) i p := by
    have hp : (fun q => T q j k) =ᶠ[𝓝 p] fun q => A q j k + B q j k :=
      he.mono fun q hq => congrArg (fun M : Tensor => M j k) hq
    simp [d4, hp.fderiv_eq, fderiv_fun_add (hA j k) (hB j k)]
  have hcov (i j k : Index) : covariantTensorDerivative g T i j k p =
      covariantTensorDerivative g A i j k p + covariantTensorDerivative g B i j k p := by
    simp only [covariantTensorDerivative, hval, hd, mul_add, Finset.sum_add_distrib]
    ring
  simp only [tensorTraceDivergence, hcov, add_div, add_sub_add_comm, mul_add, Finset.sum_add_distrib]

private theorem harmonicSymDerivative_add_connection {g : Metric4} {p : Four}
    (ht : ∀ a i j, connection g p a i j = connection g p a j i) (i j l : Index) :
    symCovectorDerivative g (harmonicSourceColumns g) l p i j + harmonicSourceConnection g p i j =
      (d4 (harmonicSource g j) i p + d4 (harmonicSource g i) j p) / 2 := by
  simp only [symCovectorDerivative, harmonicSourceColumns, harmonicSourceConnection,
    Matrix.of_apply, covectorMatrixDerivative, Matrix.sub_apply, matrixD_apply, Matrix.mul_apply,
    Matrix.transpose_apply, gamma_apply]
  simp only [ht _ j i]
  ring

/-- The coordinate reduced system has a homogeneous wave equation for its
covariant harmonic source. The divergence of the connection term is first
order in that source. The coefficients are taken from the same smooth reduced
solution on the open domain. -/
theorem ReducedEinsteinScalar.subsidiaryWave {c : Constants} {g : Metric4} {φ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hφ : ContDiffOn ℝ ∞ φ S) (hReduced : ∀ q ∈ S, ReducedEinsteinScalar c g φ q)
    {p : Four} (hp : p ∈ S) (k l : Index) :
    let U := harmonicSourceColumns g
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) +
      2 * tensorTraceDivergence g (harmonicSourceConnection g) p k -
      c.gamma * (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) * d4 φ k p = 0 := by
  let U := harmonicSourceColumns g
  let A := symCovectorDerivative g U l
  let B := harmonicSourceConnection g
  let T := fun q => ADM.ricciResidual c g φ q
  have hSource := harmonicSource_smooth hS hg hu
  have hU : ContDiffAt ℝ 2 U p := ADM.contDiffAt_metric_iff.mpr fun i _ =>
    ((hSource i).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hΓ (a i j : Index) := contDiffOn_connection_entries hS hg
    (fun q hq => (hu q hq).ne_zero) a i j
  have hD4 (a i : Index) := contDiffOn_d4_of_isOpen hS (hSource a) i
  have hA (i j : Index) : DifferentiableAt ℝ (fun q => A q i j) p := by
    have hCov (i j : Index) : ContDiffOn ℝ ∞ (fun q =>
        covectorMatrixDerivative (gamma g) U i q j l) S := by
      simp only [covectorMatrixDerivative, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        matrixD_apply, gamma_apply, U, harmonicSourceColumns, Matrix.of_apply]
      exact (hD4 j i).sub (ContDiffOn.sum fun a _ => (hΓ a i j).mul (hSource a))
    exact (((hCov i j).add (hCov j i)).div_const 2).differentiableOn (by simp) p hp |>.differentiableAt
      (hS.mem_nhds hp)
  have hB (i j : Index) : DifferentiableAt ℝ (fun q => B q i j) p := by
    have h : ContDiffOn ℝ ∞ (fun q => B q i j) S := by
      simp only [B, harmonicSourceConnection, Matrix.of_apply]
      exact ContDiffOn.sum fun a _ => (hΓ a i j).mul (hSource a)
    exact (h.differentiableOn (by simp) p hp).differentiableAt (hS.mem_nhds hp)
  have hRed : T =ᶠ[𝓝 p] fun q => A q + B q := by
    filter_upwards [hS.mem_nhds hp] with q hq
    obtain ⟨hg₂, _, ht, _, _⟩ := open_metric_connection hS hg hs hu hq
    have hh := (hReduced q hq).defects hg₂ (hu q hq)
      (Filter.mem_of_superset (hS.mem_nhds hq) fun q hq => hs q hq)
    ext i j
    exact (hh.1 i j).trans (harmonicSymDerivative_add_connection
      (fun a i j => ht a i j) i j l).symm
  have hφ₂ : ContDiffAt ℝ 2 φ p := (hφ.contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hT : tensorTraceDivergence g T p k = -c.gamma / 2 * box g φ p * d4 φ k p := by
    have hRic (i j : Index) :=
      contDiffOn_ricci_entries hS hg (fun q hq => (hu q hq).ne_zero) i j
    have hDerivative (i j k : Index) : covariantTensorDerivative g T i j k p =
        ricciScalarCovariantDerivative c.gamma g φ i j k p := by
      exact (ricciScalarCovariantDerivative_eq hφ₂ c.gamma i j k
        (((hRic j k).differentiableOn (by simp)) p hp |>.differentiableAt (hS.mem_nhds hp))).symm
    simp only [tensorTraceDivergence, hDerivative]
    exact einsteinScalar_contracted_of_open_metric hS hg hs hu hp hφ₂ c.gamma k
  have hBalance := traceDivergence_add_germ (g := g) hA hB hRed k
  have hWave := symCovectorDerivative_traceDivergence hS hg hs hu hp hU k l
  have hBox := ((hReduced p hp).defects
    (open_metric_connection hS hg hs hu hp).1 (hu p hp)
    (Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => hs q hq)).2
  have hUpper : (g p)⁻¹ *ᵥ (fun i => harmonicSource g i p) = fun i => contractedConnection g i p := by
    rw [show (fun i => harmonicSource g i p) = g p *ᵥ (fun i => contractedConnection g i p) from
      funext fun i => harmonicSource_eq_lowered (hu p hp)
        (Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => hs q hq) i,
      mulVec_mulVec, nonsing_inv_mul _ (hu p hp), one_mulVec]
  have hContract : (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) =
      ∑ a, contractedConnection g a p * d4 φ a p := by
    simp only [← Finset.sum_mul, U, harmonicSourceColumns, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg (· * d4 φ a p) (congrFun hUpper a)
  change 2 * tensorTraceDivergence g A p k = _ at hWave
  rw [hT, hBox] at hBalance
  change _ + _ + 2 * tensorTraceDivergence g B p k - c.gamma *
    (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) * d4 φ k p = 0
  rw [hContract]
  linear_combination -2 * hBalance - hWave

/-- The ADM normal and mixed projections supply the second vanishing Cauchy
datum for the harmonic source, provided the gauge holds on the initial slice. -/
theorem ReducedEinsteinScalar.harmonicSource_time_zero_of_germ {c : Constants} {g : Metric4} {φ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 2 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {τ : ℝ} {x : Space3} (hSlice : ∀ᶠ y : Space3 in 𝓝 x, (τ, y) ∈ S)
    (hGauge : ∀ᶠ y : Space3 in 𝓝 x, waveGauge g (τ, y)) (hReduced : ReducedEinsteinScalar c g φ (τ, x))
    {h : Mat3} {N : ℝ} {V : Axis → ℝ} (hh : h.PosDef) (hN : 0 < N)
    (hADM : g (τ, x) = assemble h N V)
    (hMixed : ∀ j : Axis, (ADM.normalMultiple V ᵥ* ADM.ricciResidual c g φ (τ, x)) j.succ = 0)
    (hNormal : ADM.normalMultiple V ⬝ᵥ (ADM.traceAdjust (g (τ, x))
      (ADM.ricciResidual c g φ (τ, x)) *ᵥ ADM.normalMultiple V) = 0) (i : Index) :
    d4 (harmonicSource g i) 0 (τ, x) = 0 := by
  let p : Four := (τ, x)
  let R := ADM.ricciResidual c g φ p
  have hSymm : ∀ᶠ q in 𝓝 p, (g q).IsSymm :=
    Filter.mem_of_superset (hS.mem_nhds hSlice.self_of_nhds) fun q hq => hs q hq
  have hg₂ : ContDiffAt ℝ 2 g p := ADM.contDiffAt_metric_iff.mpr
    fun i j => (hg i j).contDiffAt (hS.mem_nhds hSlice.self_of_nhds)
  have hPoint := hReduced.defects hg₂ (hu p hSlice.self_of_nhds) hSymm
  have hSpace (a : Index) (j : Axis) : d4 (harmonicSource g a) j.succ p = 0 := by
    have hD (i j k : Index) : ContDiffOn ℝ 1 (d4 (fun q => g q i j) k) S :=
      ((hg i j).fderiv_of_isOpen hS (by norm_num)).clm_apply contDiffOn_const
    have hInv (i j : Index) : ContDiffOn ℝ 1 (fun q => (g q)⁻¹ i j) S :=
      (inv_contDiffOn_entries hg (fun q hq => (hu q hq).ne_zero) i j).of_le (by norm_num)
    have hC : ContDiffOn ℝ 1 (harmonicSource g a) S := by
      unfold harmonicSource
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (hInv i j).mul ((hD j a i).sub ((hD i j a).div_const 2))
    have hDiff := (hC.contDiffAt (hS.mem_nhds hSlice.self_of_nhds)).differentiableAt one_ne_zero
    have hZero : (fun y : Space3 => harmonicSource g a (τ, y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hSlice,hGauge] with y hy hGaugeY
      have hΓ : ∀ j, contractedConnection g j (τ, y) = 0 := hGaugeY
      rw [harmonicSource_eq_lowered (hu _ hy)
        (Filter.mem_of_superset (hS.mem_nhds hy) fun q hq => hs q hq)]
      simp only [hΓ, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
    rw [ADM.d4_space hDiff j]
    simp [partialD, hZero.fderiv_eq (𝕜 := ℝ)]
  have hSpatial (a b : Axis) : R a.succ b.succ = 0 := by
    change ADM.ricciResidual c g φ p a.succ b.succ = 0
    rw [hPoint.1, hSpace, hSpace]
    ring
  have hRs : R.IsSymm := Matrix.IsSymm.ext fun a b => by
    change ADM.ricciResidual c g φ p b a = ADM.ricciResidual c g φ p a b
    rw [hPoint.1, hPoint.1, add_comm]
  have hMixed' (j : Axis) : (R *ᵥ ADM.normalMultiple V) j.succ = 0 := by
    have hEq : R *ᵥ ADM.normalMultiple V = ADM.normalMultiple V ᵥ* R := by
      ext a
      simp only [mulVec, vecMul, dotProduct, hRs.apply a, mul_comm]
    rw [hEq]
    exact hMixed j
  have hR : R = 0 := ADM.zero_of_einstein_projections hh hN R hSpatial hMixed hMixed'
    (hADM ▸ hNormal)
  have hi (j : Index) : ADM.ricciResidual c g φ p 0 j = 0 :=
    congrArg (fun M : Tensor => M 0 j) hR
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := hi 0
    rw [hPoint.1] at h
    linarith
  · have h := hi j.succ
    rw [hPoint.1, hSpace] at h
    linarith

theorem ReducedEinsteinScalar.harmonicSource_time_zero {c : Constants} {g : Metric4} {φ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 2 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {τ : ℝ} (hSlice : ∀ x : Space3, (τ, x) ∈ S) (hGauge : ∀ x : Space3, waveGauge g (τ, x))
    {x : Space3} (hReduced : ReducedEinsteinScalar c g φ (τ, x))
    {h : Mat3} {N : ℝ} {V : Axis → ℝ} (hh : h.PosDef) (hN : 0 < N)
    (hADM : g (τ, x) = assemble h N V)
    (hMixed : ∀ j : Axis, (ADM.normalMultiple V ᵥ* ADM.ricciResidual c g φ (τ, x)) j.succ = 0)
    (hNormal : ADM.normalMultiple V ⬝ᵥ (ADM.traceAdjust (g (τ, x))
      (ADM.ricciResidual c g φ (τ, x)) *ᵥ ADM.normalMultiple V) = 0) (i : Index) :
    d4 (harmonicSource g i) 0 (τ, x) = 0 :=
  hReduced.harmonicSource_time_zero_of_germ hS hg hs hu
    (Filter.Eventually.of_forall hSlice) (Filter.Eventually.of_forall hGauge)
    hh hN hADM hMixed hNormal i

end QG.Scalar.Geometry.Gauge
