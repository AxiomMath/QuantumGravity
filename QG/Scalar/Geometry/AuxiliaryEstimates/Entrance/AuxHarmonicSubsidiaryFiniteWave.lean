import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryForce

/-! Finite-regularity differential identities on a symmetric nonsingular metric domain. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Geometry.ADM (connection_local contDiffAt_metric_iff curvature_metric_skew)
open QG.Scalar.Geometry.Gauge (curvature curvature_apply d4_sum gamma gamma_apply matrixD matrixD_apply)
open private scalarGradient_contraction from QG.Scalar.Fields.Peierls.WaitEulerBianchi

theorem contDiffOn_d4_of_succ {f : Function4} {S : Set Four} {n : ℕ∞ω} (hS : IsOpen S)
    (hf : ContDiffOn ℝ (n+1) f S) (k : Index) : ContDiffOn ℝ n (d4 f k) S :=
  (hf.fderiv_of_isOpen hS le_rfl).clm_apply contDiffOn_const

theorem contDiffOn_connection_entries_two {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (a i j : Index) :
    ContDiffOn ℝ 2 (fun p => connection g p a i j) S := by
  simp only [connection]
  refine (ContDiffOn.sum fun b _ => (inv_contDiffOn_entries (fun i j => (hg i j).of_le (by norm_num)) hd a b).mul ?_).div_const 2
  exact ((contDiffOn_d4_of_succ (n := 2) hS (hg b j) i).add
    (contDiffOn_d4_of_succ (n := 2) hS (hg b i) j)).sub (contDiffOn_d4_of_succ (n := 2) hS (hg i j) b)

theorem contDiffOn_ricci_entries_one {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ 1 (fun p => ricci g p i j) S := by
  have hΓ := contDiffOn_connection_entries_two hS hg hd
  simp only [ricci, riemann, Matrix.of_apply]
  exact ContDiffOn.sum fun a _ =>
    ((contDiffOn_d4_of_succ (n := 1) hS (hΓ a j i) a).sub
      (contDiffOn_d4_of_succ (n := 1) hS (hΓ a a i) j)).add
        (ContDiffOn.sum fun k _ => (((hΓ a a k).mul (hΓ k j i)).sub ((hΓ a j k).mul (hΓ k a i))).of_le (by norm_num))

theorem open_metric_connection_three {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) :
    ContDiffAt ℝ 2 g p ∧ (∀ i, ContDiffAt ℝ 2 (gamma g i) p) ∧
      (∀ a i j, gamma g i p a j = gamma g j p a i) ∧
      (∀ i, matrixD g i p = (gamma g i p)ᵀ * g p + g p * gamma g i p) ∧
      ∀ i j, (fun q => (curvature (gamma g) i j q)ᵀ * g q + g q * curvature (gamma g) i j q)
        =ᶠ[𝓝 p] fun _ => (0 : Tensor) := by
  have hd (q : Four) (hq : q ∈ S) : ContDiffAt ℝ 2 g q :=
    contDiffAt_metric_iff.mpr fun a b => ((hg a b).contDiffAt (hS.mem_nhds hq)).of_le (by norm_num)
  have hΓ (i : Index) : ContDiffAt ℝ 2 (gamma g i) p := by
    apply contDiffAt_metric_iff.mpr
    intro a j
    simp only [gamma_apply]
    have h := contDiffOn_connection_entries_two hS hg (fun q hq => (hu q hq).ne_zero) a i j
    exact h.contDiffAt (hS.mem_nhds hp)
  have hcompat' (q : Four) (hq : q ∈ S) :=
    connection_local (Filter.mem_of_superset (hS.mem_nhds hq) (fun r hr => hs r hr)) (hu q hq)
  have hcompat_nhds {q : Four} (hq : q ∈ S) (i : Index) :
      matrixD g i =ᶠ[𝓝 q] fun r => (gamma g i r)ᵀ * g r + g r * gamma g i r := by
    filter_upwards [hS.mem_nhds hq] with r hr using (hcompat' r hr).1 i
  have hskew (i j : Index) : (fun q => (curvature (gamma g) i j q)ᵀ * g q +
      g q * curvature (gamma g) i j q) =ᶠ[𝓝 p] fun _ => (0 : Tensor) := by
    filter_upwards [hS.mem_nhds hp] with q hq using
      curvature_metric_skew (hd q hq) (hu q hq) (hcompat_nhds hq) i j
  exact ⟨hd p hp, hΓ, fun a i j => (hcompat' p hp).2 i j a, (hcompat' p hp).1, hskew⟩

/-- The contraction of the covariant curvature gradient on an open, smooth metric domain. -/
theorem bianchi_contract_of_open_metric_three {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (k : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * ricciCovariantDerivative g k b j p) =
      2 * ∑ b, ∑ j, (g p)⁻¹ b j * ricciCovariantDerivative g j b k p := by
  obtain ⟨hd, hΓ, ht, hcomp, hskew⟩ := open_metric_connection_three hS hg hs hu hp
  have h := bianchi_contract_of_metricConnection (hd.of_le (by norm_num)) hΓ
    (hs p hp) (hu p hp) ht hcomp hskew k
  simpa only [curvatureTensorDerivative_trace hΓ] using h

theorem einsteinScalar_contracted_of_open_metric_three {g : Metric4} {φ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (hφ : ContDiffAt ℝ 2 φ p) (γ : ℝ) (k : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * (ricciScalarCovariantDerivative γ g φ j b k p -
      ricciScalarCovariantDerivative γ g φ k b j p / 2)) =
      -γ / 2 * box g φ p * d4 φ k p := by
  let G := (g p)⁻¹
  let H : Tensor := Matrix.of fun i j => scalarCovariantHessianEntry g φ i j p
  let v : Form4 := fun i => d4 φ i p
  have hG : G.IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, (hs p hp).eq]
  have hH : H.IsSymm := IsSymm.ext fun i j =>
    scalarCovariantHessianEntry_symm hφ (Filter.mem_of_superset (hS.mem_nhds hp) (fun q hq => hs q hq)) (hu p hp) j i
  have hR := bianchi_contract_of_open_metric_three hS hg hs hu hp k
  have hgrad := scalarGradient_contraction hG hH v k
  have hbox : box g φ p = ∑ b, ∑ j, G b j * H j b := by
    unfold box
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl fun j _ => by
      change G b j * scalarCovariantHessianEntry g φ b j p = G b j * H j b
      rw [hH.apply b j]
      rfl
  have hL (b j : Index) : ricciScalarCovariantDerivative γ g φ j b k p -
      ricciScalarCovariantDerivative γ g φ k b j p / 2 =
      (ricciCovariantDerivative g j b k p - ricciCovariantDerivative g k b j p / 2) -
        γ / 2 * (H j b * v k + v b * H j k - (H k b * v j + v b * H k j) / 2) := by
    simp only [ricciScalarCovariantDerivative, H, v, Matrix.of_apply]
    ring
  have hpull (A B C : Index → Index → ℝ) :
      (∑ b, ∑ j, G b j * (A b j - B b j / 2 - C b j)) =
        (∑ b, ∑ j, G b j * A b j) - (∑ b, ∑ j, G b j * B b j) / 2 -
          ∑ b, ∑ j, G b j * C b j := by
    simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [hL]
  rw [hpull]
  have hD : (∑ b, ∑ j, G b j * (γ / 2 * (H j b * v k + v b * H j k -
      (H k b * v j + v b * H k j) / 2))) = γ / 2 * box g φ p * v k := by
    calc
      _ = γ / 2 * (∑ b, ∑ j, G b j * (H j b * v k + v b * H j k -
          (H k b * v j + v b * H k j) / 2)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hgrad, ← hbox, mul_assoc]
  change (∑ b, ∑ j, G b j * ricciCovariantDerivative g j b k p) -
    (∑ b, ∑ j, G b j * ricciCovariantDerivative g k b j p) / 2 -
      (∑ b, ∑ j, G b j * (γ / 2 * (H j b * v k + v b * H j k -
        (H k b * v j + v b * H k j) / 2))) = -γ / 2 * box g φ p * v k
  rw [hD]
  change (∑ b, ∑ j, G b j * ricciCovariantDerivative g k b j p) =
    2 * ∑ b, ∑ j, G b j * ricciCovariantDerivative g j b k p at hR
  rw [hR]
  ring

theorem covectorHessian_traceReverse_of_open_metric_three {g U : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (hU : ContDiffAt ℝ 2 U p) (k l : Index) :
    let H := fun i j => covectorMatrixHessian (gamma g) U i j p
    (∑ b, ∑ j, (g p)⁻¹ b j * (H j b k l + H j k b l - H k b j l)) =
      (∑ b, ∑ j, (g p)⁻¹ b j * H j b k l) +
        ∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l := by
  obtain ⟨_, hΓ, ht, _, hskew⟩ := open_metric_connection_three hS hg hs hu hp
  have hinv : ((g p)⁻¹).IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, (hs p hp).eq]
  exact covectorHessian_traceReverse_contraction (fun i => (hΓ i).of_le (by norm_num))
    hU ht hinv (fun j k => metric_skew_inverse (hu p hp) (hskew j k).eq_of_nhds) k l

theorem symCovectorDerivative_traceDivergence_three {g U : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (hU : ContDiffAt ℝ 2 U p) (k l : Index) :
    let T := symCovectorDerivative g U l
    2 * (∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
      covariantTensorDerivative g T k b j p / 2)) =
      (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
        ∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l := by
  intro T
  let H (i j : Index) := covectorMatrixHessian (gamma g) U i j p
  let G := (g p)⁻¹
  have hG : G.IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, (hs p hp).eq]
  obtain ⟨_, hΓ, _, _, _⟩ := open_metric_connection_three hS hg hs hu hp
  have hD (i j k : Index) :
      covariantTensorDerivative g T i j k p = (H i j k l + H i k j l) / 2 :=
    covariantTensorDerivative_symCovectorDerivative (fun i => (hΓ i).of_le (by norm_num))
      hU i j k l
  have hswap : (∑ b, ∑ j, G b j * H k j b l) = ∑ b, ∑ j, G b j * H k b j l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by rw [hG.apply b j]
  have htrace := covectorHessian_traceReverse_of_open_metric_three hS hg hs hu hp hU k l
  change (∑ b, ∑ j, G b j * (H j b k l + H j k b l - H k b j l)) = _ at htrace
  rw [← htrace]
  simp only [hD]
  change 2 * (∑ b, ∑ j, G b j * ((H j b k l + H j k b l) / 2 -
    ((H k b j l + H k j b l) / 2) / 2)) = _
  simp only [mul_sub, ← mul_div_assoc, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, hswap]
  ring

end QG.Scalar.Fields

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private traceDivergence_add_germ harmonicSymDerivative_add_connection from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryWave
open private connectionProduct covariantConnectionProduct traceConnectionProduct from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryForce
open private coordinateHessianLowerLinear hessianLowerLinear_eq from
  QG.Scalar.Fields.Peierls.WaitGaugeCoordinateCoupling

theorem harmonicSource_contDiffOn_two {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (i : Index) :
    ContDiffOn ℝ 2 (harmonicSource g i) S := by
  unfold harmonicSource
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (inv_contDiffOn_entries (fun i j => (hg i j).of_le (by norm_num)) (fun q hq => (hu q hq).ne_zero) a b).mul ?_
  exact (contDiffOn_d4_of_succ (n := 2) hS (hg b i) a).sub
    ((contDiffOn_d4_of_succ (n := 2) hS (hg a b) i).div_const 2)

theorem ReducedEinsteinScalar.subsidiaryWave_three {c : Constants} {g : Metric4} {φ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hφ : ContDiffOn ℝ 2 φ S) (hReduced : ∀ q ∈ S, ReducedEinsteinScalar c g φ q)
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
  have hSource := harmonicSource_contDiffOn_two hS hg hu
  have hU : ContDiffAt ℝ 2 U p := ADM.contDiffAt_metric_iff.mpr fun i _ =>
    (hSource i).contDiffAt (hS.mem_nhds hp)
  have hΓ (a i j : Index) := contDiffOn_connection_entries_two hS hg
    (fun q hq => (hu q hq).ne_zero) a i j
  have hD4 (a i : Index) := contDiffOn_d4_of_succ (n := 1) hS (hSource a) i
  have hA (i j : Index) : DifferentiableAt ℝ (fun q => A q i j) p := by
    have hCov (i j : Index) : ContDiffOn ℝ 1 (fun q =>
        covectorMatrixDerivative (gamma g) U i q j l) S := by
      simp only [covectorMatrixDerivative, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        matrixD_apply, gamma_apply, U, harmonicSourceColumns, Matrix.of_apply]
      exact (hD4 j i).sub ((ContDiffOn.sum fun a _ => (hΓ a i j).mul (hSource a)).of_le (by norm_num))
    exact (((hCov i j).add (hCov j i)).div_const 2).differentiableOn (by simp) p hp |>.differentiableAt
      (hS.mem_nhds hp)
  have hB (i j : Index) : DifferentiableAt ℝ (fun q => B q i j) p := by
    have h : ContDiffOn ℝ 2 (fun q => B q i j) S := by
      simp only [B, harmonicSourceConnection, Matrix.of_apply]
      exact ContDiffOn.sum fun a _ => (hΓ a i j).mul (hSource a)
    exact (h.differentiableOn (by simp) p hp).differentiableAt (hS.mem_nhds hp)
  have hRed : T =ᶠ[𝓝 p] fun q => A q + B q := by
    filter_upwards [hS.mem_nhds hp] with q hq
    obtain ⟨hg₂, _, ht, _, _⟩ := open_metric_connection_three hS hg hs hu hq
    have hh := (hReduced q hq).defects hg₂ (hu q hq)
      (Filter.mem_of_superset (hS.mem_nhds hq) fun q hq => hs q hq)
    ext i j
    exact (hh.1 i j).trans (harmonicSymDerivative_add_connection
      (fun a i j => ht a i j) i j l).symm
  have hφ₂ : ContDiffAt ℝ 2 φ p := hφ.contDiffAt (hS.mem_nhds hp)
  have hT : tensorTraceDivergence g T p k = -c.gamma / 2 * box g φ p * d4 φ k p := by
    have hRic (i j : Index) :=
      contDiffOn_ricci_entries_one hS hg (fun q hq => (hu q hq).ne_zero) i j
    have hDerivative (i j k : Index) : covariantTensorDerivative g T i j k p =
        ricciScalarCovariantDerivative c.gamma g φ i j k p := by
      exact (ricciScalarCovariantDerivative_eq hφ₂ c.gamma i j k
        (((hRic j k).differentiableOn (by simp)) p hp |>.differentiableAt (hS.mem_nhds hp))).symm
    simp only [tensorTraceDivergence, hDerivative]
    exact einsteinScalar_contracted_of_open_metric_three hS hg hs hu hp hφ₂ c.gamma k
  have hBalance := traceDivergence_add_germ (g := g) hA hB hRed k
  have hWave := symCovectorDerivative_traceDivergence_three hS hg hs hu hp hU k l
  have hBox := ((hReduced p hp).defects
    (open_metric_connection_three hS hg hs hu hp).1 (hu p hp)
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

private theorem traceConnectionProduct_eq_three {g : Metric4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) {p : Four} (hp : p ∈ S) (k : Index) :
    traceConnectionProduct g p k (gaugeCoordinateJet (harmonicSource g) p) =
      tensorTraceDivergence g (harmonicSourceConnection g) p k := by
  have hSource := harmonicSource_contDiffOn_two hS hg hu
  have hΓ := contDiffOn_connection_entries_two hS hg (fun q hq => (hu q hq).ne_zero)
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

theorem ReducedEinsteinScalar.subsidiaryWave_firstJet_three {c : Constants} {g : Metric4}
    {φ : Function4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hφ : ContDiffOn ℝ 2 φ S) (hReduced : ∀ q ∈ S, ReducedEinsteinScalar c g φ q)
    {p : Four} (hp : p ∈ S) (k : Index) :
    box g (harmonicSource g k) p =
      subsidiaryForce c g φ p k (gaugeCoordinateJet (harmonicSource g) p) := by
  let U := harmonicSourceColumns g
  have hU : ContDiffAt ℝ 2 U p := ADM.contDiffAt_metric_iff.mpr fun i _ =>
    (harmonicSource_contDiffOn_two hS hg hu i).contDiffAt (hS.mem_nhds hp)
  obtain ⟨_, hΓ, _, _, _⟩ := open_metric_connection_three hS hg hs hu hp
  have hsplit := covectorWave_split (fun j => (hΓ j).of_le (by norm_num)) hU (hs p hp) k 0
  have h := ReducedEinsteinScalar.subsidiaryWave_three hS hg hs hu hφ hReduced hp k 0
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
    traceConnectionProduct_eq_three hS hg hu hp]
  exact (show box g (fun q => U q k 0) p = _ from by linarith)

private theorem gaugeCoordinateForce_contDiffOn_one {g : Metric4} {φ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S)
    (hφ : ContDiffOn ℝ 2 φ S) (hdet : ∀ p ∈ S, (g p).det ≠ 0)
    (γ : ℝ) {z : Four → GaugeCoordinateJet}
    (hz : ∀ a, ContDiffOn ℝ 1 (fun p => z p a) S) (k : Index) :
    ContDiffOn ℝ 1 (fun p => gaugeCoordinateForce γ g φ p k (z p)) S := by
  have hInv := inv_contDiffOn_entries (m := 1) (fun i j => (hg i j).of_le (by norm_num)) hdet
  have hΓ₂ := contDiffOn_connection_entries_two hS hg hdet
  have hΓ (a i j : Index) := (hΓ₂ a i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hRic := contDiffOn_ricci_entries_one hS hg hdet
  have hD (i j a b : Index) : ContDiffOn ℝ 1 (fun p => matrixD (gamma g j) i p a b) S := by
    simp only [matrixD_apply, gamma_apply]
    exact contDiffOn_d4_of_succ (n := 1) hS (hΓ₂ a j b) i
  have hP (a : Index) : ContDiffOn ℝ 1 (d4 φ a) S := contDiffOn_d4_of_succ (n := 1) hS hφ a
  have hLower (i j : Index) :
      ContDiffOn ℝ 1 (fun p => coordinateHessianLowerLinear (gamma g) i j p k (z p)) S := by
    simp only [coordinateHessianLowerLinear, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, gamma_apply]
    exact (((ContDiffOn.sum fun a _ => (hD i j a k).mul (hz (a,none))).neg.sub
      (ContDiffOn.sum fun a _ => (hΓ a j k).mul (hz (a,some i)))).sub
      (ContDiffOn.sum fun a _ => (hΓ a i k).mul ((hz (a,some j)).sub
        (ContDiffOn.sum fun b _ => (hΓ b j a).mul (hz (b,none)))))).add
      (ContDiffOn.sum fun a _ => (hΓ a i j).mul
        (ContDiffOn.sum fun b _ => (hΓ b a k).mul (hz (b,none))))
  simp only [gaugeCoordinateForce, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact ((ContDiffOn.sum fun b _ => ContDiffOn.sum fun j _ => (hInv b j).mul (hLower j b)).neg.sub
    (ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ => (hInv a b).mul (hRic b k)).mul (hz (a,none)))).add
    (contDiffOn_const.mul ((hP k).mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hInv a b).mul (hP a)).mul (hz (b,none)))))

theorem subsidiaryForce_contDiffOn_one {g : Metric4} {φ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ 3 (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (hφ : ContDiffOn ℝ 2 φ S)
    (c : Constants) {z : Four → GaugeCoordinateJet}
    (hz : ∀ a, ContDiffOn ℝ 1 (fun p => z p a) S) (k : Index) :
    ContDiffOn ℝ 1 (fun p => subsidiaryForce c g φ p k (z p)) S := by
  have hd q hq := (hu q hq).ne_zero
  have hi := inv_contDiffOn_entries (m := 1) (fun i j => (hg i j).of_le (by norm_num)) hd
  have hΓ₂ := contDiffOn_connection_entries_two hS hg hd
  have hΓ (a i j : Index) := (hΓ₂ a i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hΓ' (a i j d : Index) := contDiffOn_d4_of_succ (n := 1) hS (hΓ₂ a i j) d
  have hP (i j : Index) :
      ContDiffOn ℝ 1 (fun p => connectionProduct g p i j (z p)) S := by
    simp only [connectionProduct, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact ContDiffOn.sum fun a _ => (hΓ a i j).mul (hz (a, none))
  have hCov (d i j : Index) :
      ContDiffOn ℝ 1 (fun p => covariantConnectionProduct g p d i j (z p)) S := by
    simp only [covariantConnectionProduct, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact ((ContDiffOn.sum fun a _ => ((hΓ' a i j d).mul (hz (a, none))).add
      ((hΓ a i j).mul (hz (a, some d)))).sub
      (ContDiffOn.sum fun a _ => (hΓ a d i).mul (hP a j))).sub
      (ContDiffOn.sum fun a _ => (hΓ a d j).mul (hP i a))
  have hTrace : ContDiffOn ℝ 1 (fun p => traceConnectionProduct g p k (z p)) S := by
    simp only [traceConnectionProduct, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul]
    exact ContDiffOn.sum fun b _ => ContDiffOn.sum fun j _ =>
      (hi b j).mul ((hCov j b k).sub (contDiffOn_const.mul (hCov k b j)))
  simp only [subsidiaryForce, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  exact (gaugeCoordinateForce_contDiffOn_one hS hg hφ hd c.gamma hz k).sub (contDiffOn_const.mul hTrace)

end QG.Scalar.Geometry.Gauge
