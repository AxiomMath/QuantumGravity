import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryWave
import QG.Scalar.Fields.Peierls.WaitGaugeCoordinateCoupling

/-! The subsidiary wave in coordinate scalar-wave form on the solved metric. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private harmonicSource_smooth from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryWave
open private coordinateHessianLowerLinear hessianLowerLinear_eq from
  QG.Scalar.Fields.Peierls.WaitGaugeCoordinateCoupling

private def connectionProduct (g : Metric4) (p : Four) (i j : Index) :
    GaugeCoordinateJet →ₗ[ℝ] ℝ :=
  ∑ a, connection g p a i j • LinearMap.proj (a, none)

private def covariantConnectionProduct (g : Metric4) (p : Four) (d i j : Index) :
    GaugeCoordinateJet →ₗ[ℝ] ℝ :=
  (∑ a, (d4 (fun q => connection g q a i j) d p • LinearMap.proj (a, none) +
    connection g p a i j • LinearMap.proj (a, some d))) -
  (∑ a, connection g p a d i • connectionProduct g p a j) -
  (∑ a, connection g p a d j • connectionProduct g p i a)

private def traceConnectionProduct (g : Metric4) (p : Four) (k : Index) :
    GaugeCoordinateJet →ₗ[ℝ] ℝ :=
  ∑ b, ∑ j, (g p)⁻¹ b j •
    (covariantConnectionProduct g p j b k - (1 / 2 : ℝ) • covariantConnectionProduct g p k b j)

/-- The nonlinear subsidiary wave is homogeneous and linear in the gauge first jet
once the reduced metric and scalar have been fixed. -/
def subsidiaryForce (c : Constants) (g : Metric4) (φ : Function4) (p : Four) (k : Index) :
    GaugeCoordinateJet →ₗ[ℝ] ℝ :=
  gaugeCoordinateForce c.gamma g φ p k - (2 : ℝ) • traceConnectionProduct g p k

private theorem traceConnectionProduct_eq {g : Metric4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) {p : Four} (hp : p ∈ S) (k : Index) :
    traceConnectionProduct g p k (gaugeCoordinateJet (harmonicSource g) p) =
      tensorTraceDivergence g (harmonicSourceConnection g) p k := by
  have hSource := harmonicSource_smooth hS hg hu
  have hΓ := contDiffOn_connection_entries hS hg (fun q hq => (hu q hq).ne_zero)
  have hΓD (a i j : Index) :
      DifferentiableAt ℝ (fun q => connection g q a i j) p :=
    ((hΓ a i j).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hSD (a : Index) : DifferentiableAt ℝ (harmonicSource g a) p :=
    ((hSource a).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hD (d i j : Index) :
      d4 (fun q => harmonicSourceConnection g q i j) d p =
        ∑ a, (d4 (fun q => connection g q a i j) d p * harmonicSource g a p +
          connection g p a i j * d4 (harmonicSource g a) d p) := by
    change d4 (fun q => ∑ a, connection g q a i j * harmonicSource g a q) d p = _
    rw [d4_sum Finset.univ (f := fun a q => connection g q a i j * harmonicSource g a q)
      (fun a _ => (hΓD a i j).mul (hSD a)) d]
    exact Finset.sum_congr rfl fun a _ => d4_mul (hΓD a i j) (hSD a) d
  have hCov (d i j : Index) :
      covariantConnectionProduct g p d i j (gaugeCoordinateJet (harmonicSource g) p) =
        covariantTensorDerivative g (harmonicSourceConnection g) d i j p := by
    unfold covariantTensorDerivative
    rw [hD]
    simp only [covariantConnectionProduct, connectionProduct, gaugeCoordinateJet,
      LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, harmonicSourceConnection, Matrix.of_apply,
      Finset.sum_add_distrib]
    ring
  simp only [traceConnectionProduct, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, hCov, tensorTraceDivergence, div_eq_mul_inv, one_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring

theorem ReducedEinsteinScalar.subsidiaryWave_firstJet {c : Constants} {g : Metric4}
    {φ : Function4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hφ : ContDiffOn ℝ ∞ φ S) (hReduced : ∀ q ∈ S, ReducedEinsteinScalar c g φ q)
    {p : Four} (hp : p ∈ S) (k : Index) :
    box g (harmonicSource g k) p =
      subsidiaryForce c g φ p k (gaugeCoordinateJet (harmonicSource g) p) := by
  let U := harmonicSourceColumns g
  have hU : ContDiffAt ℝ 2 U p := ADM.contDiffAt_metric_iff.mpr fun i _ =>
    ((harmonicSource_smooth hS hg hu i).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  obtain ⟨_, hΓ, _, _, _⟩ := open_metric_connection hS hg hs hu hp
  have hsplit := covectorWave_split (fun j => (hΓ j).of_le (by norm_num)) hU (hs p hp) k 0
  have h := ReducedEinsteinScalar.subsidiaryWave hS hg hs hu hφ hReduced hp k 0
  change (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k 0) +
    _ + _ - _ = 0 at h
  rw [hsplit] at h
  have hLower (i j : Index) :
      coordinateHessianLowerLinear (gamma g) i j p k (gaugeCoordinateJet (harmonicSource g) p) =
        covectorHessianLower (gamma g) U i j p k 0 :=
    hessianLowerLinear_eq (gamma g) (harmonicSource g) i j p k 0
  have hUEntry (a : Index) : U p a 0 = harmonicSource g a p := rfl
  have hMatter (a : Index) :
      (∑ b, (g p)⁻¹ a b * d4 φ a p * harmonicSource g b p) =
        ∑ b, (g p)⁻¹ a b * U p b 0 * d4 φ a p := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hUEntry]
    ring
  have hForce : gaugeCoordinateForce c.gamma g φ p k (gaugeCoordinateJet (harmonicSource g) p) =
      -(∑ b, ∑ j, (g p)⁻¹ b j * covectorHessianLower (gamma g) U j b p k 0) -
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a 0) +
      c.gamma * (∑ a, ∑ b, (g p)⁻¹ a b * U p b 0 * d4 φ a p) * d4 φ k p := by
    simp only [gaugeCoordinateForce, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, hLower, gaugeCoordinateJet, hMatter, hUEntry]
    ring
  simp only [subsidiaryForce, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hForce,
    traceConnectionProduct_eq hS hg hu hp]
  exact (show box g (fun q => U q k 0) p = _ from by linarith)

theorem subsidiaryForce_smooth {g : Metric4} {φ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (hφ : ContDiffOn ℝ ∞ φ S)
    (c : Constants) {z : Four → GaugeCoordinateJet}
    (hz : ∀ a, ContDiffOn ℝ ∞ (fun p => z p a) S) (k : Index) :
    ContDiffOn ℝ ∞ (fun p => subsidiaryForce c g φ p k (z p)) S := by
  have hd q hq := (hu q hq).ne_zero
  have hi := inv_contDiffOn_entries hg hd
  have hΓ := contDiffOn_connection_entries hS hg hd
  have hΓ' (a i j d : Index) := contDiffOn_d4_of_isOpen hS (hΓ a i j) d
  have hP (i j : Index) :
      ContDiffOn ℝ ∞ (fun p => connectionProduct g p i j (z p)) S := by
    simp only [connectionProduct, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact ContDiffOn.sum fun a _ => (hΓ a i j).mul (hz (a, none))
  have hCov (d i j : Index) :
      ContDiffOn ℝ ∞ (fun p => covariantConnectionProduct g p d i j (z p)) S := by
    simp only [covariantConnectionProduct, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact ((ContDiffOn.sum fun a _ => ((hΓ' a i j d).mul (hz (a, none))).add
      ((hΓ a i j).mul (hz (a, some d)))).sub
      (ContDiffOn.sum fun a _ => (hΓ a d i).mul (hP a j))).sub
      (ContDiffOn.sum fun a _ => (hΓ a d j).mul (hP i a))
  have hTrace : ContDiffOn ℝ ∞ (fun p => traceConnectionProduct g p k (z p)) S := by
    simp only [traceConnectionProduct, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul]
    exact ContDiffOn.sum fun b _ => ContDiffOn.sum fun j _ =>
      (hi b j).mul ((hCov j b k).sub (contDiffOn_const.mul (hCov k b j)))
  simp only [subsidiaryForce, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  exact (gaugeCoordinateForce_smooth hS hg hφ hd c.gamma hz k).sub (contDiffOn_const.mul hTrace)

end QG.Scalar.Geometry.Gauge
