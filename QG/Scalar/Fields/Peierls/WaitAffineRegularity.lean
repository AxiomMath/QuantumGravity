import QG.Scalar.Fields.Peierls.WaitLinearBianchi

/-! Joint parameter regularity of the spacetime Ricci defect. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel

section Parameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev SpacetimeParameter (E : Type*) := E × Four

private def parameterCoordinate (F : SpacetimeParameter E → ℝ) (i : Index) (z : SpacetimeParameter E) : ℝ :=
  fderiv ℝ F z (0, unit4 i)

private theorem parameterCoordinate_smooth {U : Set (SpacetimeParameter E)} (hU : IsOpen U)
    {F : SpacetimeParameter E → ℝ} (hF : ContDiffOn ℝ ∞ F U) (i : Index) :
    ContDiffOn ℝ ∞ (parameterCoordinate F i) U :=
  (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem d4_eq_parameterCoordinate {U : Set (SpacetimeParameter E)} (hU : IsOpen U)
    {F : SpacetimeParameter E → ℝ} (hF : ContDiffOn ℝ ∞ F U) {z : SpacetimeParameter E} (hz : z ∈ U)
    (i : Index) :
    d4 (fun q => F (z.1, q)) i z.2 = parameterCoordinate F i z := by
  have hFz : DifferentiableAt ℝ F z :=
    (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  let L := (0 : Four →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Four)
  have hv : HasFDerivAt (fun q : Four => (z.1, q)) L z.2 :=
    (hasFDerivAt_const (x := z.2) (c := z.1)).prodMk (hasFDerivAt_id z.2)
  exact congrArg (fun A : Four →L[ℝ] ℝ => A (unit4 i)) (hFz.hasFDerivAt.comp z.2 hv).fderiv

private theorem parameter_det_smooth {U : Set (SpacetimeParameter E)} {G : SpacetimeParameter E → Tensor}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) :
    ContDiffOn ℝ ∞ (fun z => (G z).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => hG (σ j) j)

private theorem parameter_inv_smooth {U : Set (SpacetimeParameter E)} {G : SpacetimeParameter E → Tensor}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) (hD : ∀ z ∈ U, (G z).det ≠ 0)
    (a b : Index) :
    ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ a b) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((parameter_det_smooth hG).inv hD).mul (parameter_det_smooth ?_)
  intro i j
  by_cases h : i = b
  · subst i
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const (c := (Pi.single a (1 : ℝ) : Index → ℝ) j))
  · simpa only [Matrix.updateRow_ne h] using hG i j

private theorem parameter_connection_smooth {U : Set (SpacetimeParameter E)} (hU : IsOpen U)
    {G : SpacetimeParameter E → Tensor} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hD : ∀ z ∈ U, (G z).det ≠ 0) (a i j : Index) :
    ContDiffOn ℝ ∞ (fun z : SpacetimeParameter E => connection (fun q => G (z.1,q)) z.2 a i j) U := by
  have hjet (k a b : Index) := parameterCoordinate_smooth hU (hG a b) k
  have h := (ContDiffOn.sum fun b (_ : b ∈ Finset.univ) =>
    (parameter_inv_smooth hG hD a b).mul (((hjet i b j).add (hjet j b i)).sub (hjet b i j))).div_const 2
  refine h.congr fun z hz => ?_
  simp only [connection]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by
    rw [d4_eq_parameterCoordinate hU (hG b j) hz i,
      d4_eq_parameterCoordinate hU (hG b i) hz j, d4_eq_parameterCoordinate hU (hG i j) hz b]

private theorem parameter_ricci_smooth {U : Set (SpacetimeParameter E)} (hU : IsOpen U)
    {G : SpacetimeParameter E → Tensor} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hD : ∀ z ∈ U, (G z).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ ∞ (fun z : SpacetimeParameter E => ricci (fun q => G (z.1,q)) z.2 i j) U := by
  let Γ (a i j : Index) (z : SpacetimeParameter E) := connection (fun q => G (z.1,q)) z.2 a i j
  have hΓ (a i j : Index) : ContDiffOn ℝ ∞ (Γ a i j) U := parameter_connection_smooth hU hG hD a i j
  have hjet (k a i j : Index) := parameterCoordinate_smooth hU (hΓ a i j) k
  have h := ContDiffOn.sum fun a (_ : a ∈ Finset.univ) =>
    ((hjet a a j i).sub (hjet j a a i)).add
      (ContDiffOn.sum fun b (_ : b ∈ Finset.univ) =>
        ((hΓ a a b).mul (hΓ b j i)).sub ((hΓ a j b).mul (hΓ b a i)))
  refine h.congr fun z hz => ?_
  simp only [ricci, Matrix.of_apply, riemann]
  exact Finset.sum_congr rfl fun a _ => by
    change d4 (fun q => Γ a j i (z.1,q)) a z.2 - d4 (fun q => Γ a a i (z.1,q)) j z.2 + _ = _
    rw [d4_eq_parameterCoordinate hU (hΓ a j i) hz a,
      d4_eq_parameterCoordinate hU (hΓ a a i) hz j]

theorem parameter_ricciScalarDefect_smooth {U : Set (SpacetimeParameter E)} (hU : IsOpen U)
    {G : SpacetimeParameter E → Tensor} {Φ : SpacetimeParameter E → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hD : ∀ z ∈ U, (G z).det ≠ 0) (γ : ℝ) (i j : Index) :
    ContDiffOn ℝ ∞
      (fun z : SpacetimeParameter E => ricciScalarDefect γ (fun q => G (z.1,q)) (fun q => Φ (z.1,q)) z.2 i j) U := by
  have hjet (k : Index) := parameterCoordinate_smooth hU hΦ k
  have h := (parameter_ricci_smooth hU hG hD i j).sub
    ((contDiffOn_const (c := γ / 2)).mul ((hjet i).mul (hjet j)))
  refine h.congr fun z hz => ?_
  simp only [ricciScalarDefect, Matrix.of_apply]
  rw [d4_eq_parameterCoordinate hU hΦ hz i, d4_eq_parameterCoordinate hU hΦ hz j]

end Parameter

private abbrev ParameterSpace := ℝ × Four

theorem affine_ricciScalarDefect_smooth {g m : Metric4} {φ ψ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ ψ S)
    {p : Four} (hp : p ∈ S) (hu : IsUnit (g p).det)
    (γ : ℝ) (i j : Index) :
    ContDiffAt ℝ 2
      (fun z : ℝ × Four => ricciScalarDefect γ (affineMetric g m z.1) (affineScalar φ ψ z.1) z.2 i j)
      (0,p) := by
  let V : Set ParameterSpace := Prod.snd ⁻¹' S
  let G (z : ParameterSpace) := affineMetric g m z.1 z.2
  let Φ (z : ParameterSpace) := affineScalar φ ψ z.1 z.2
  have hV : IsOpen V := hS.preimage continuous_snd
  have hmaps : MapsTo Prod.snd V S := fun _ hz => hz
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) V := by
    change ContDiffOn ℝ ∞ (fun z : ParameterSpace => g z.2 i j + z.1 * m z.2 i j) V
    exact ((hg i j).comp contDiff_snd.contDiffOn hmaps).add
        (contDiff_fst.contDiffOn.mul ((hm i j).comp contDiff_snd.contDiffOn hmaps))
  have hΦ : ContDiffOn ℝ ∞ Φ V :=
    (hφ.comp contDiff_snd.contDiffOn hmaps).add
      (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn hmaps))
  let U := V ∩ (fun z => (G z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hU : IsOpen U := (parameter_det_smooth hG).continuousOn.isOpen_inter_preimage hV isOpen_ne
  have hUp : ((0 : ℝ), p) ∈ U := by
    refine ⟨hp, ?_⟩
    change (G (0,p)).det ≠ 0
    simpa only [G, affineMetric_zero] using hu.ne_zero
  have hs := parameter_ricciScalarDefect_smooth hU (fun a b => (hG a b).mono inter_subset_left)
    (hΦ.mono inter_subset_left) (fun z hz => hz.2) γ i j
  exact (hs.contDiffAt (hU.mem_nhds hUp)).of_le (by simp)

theorem linearized_bianchi_of_open_metric {g m : Metric4} {φ ψ : Function4} {S : Set Four}
    (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hms : ∀ q ∈ S, (m q).IsSymm)
    (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ ψ S)
    {p : Four} (hp : p ∈ S) (γ : ℝ)
    (hbase : ∀ q ∈ S, ricciScalarDefect γ g φ q = 0) (hbox : box g φ p = 0) (k : Index) :
    let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation γ g m φ ψ q)
    (∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
      covariantTensorDerivative g T k b j p / 2)) =
      -γ / 2 * scalarWaveVariation g m φ ψ p * d4 φ k p := by
  have hg₂ (q : Four) (hq : q ∈ S) (a b : Index) :
      ContDiffAt ℝ 2 (fun r => g r a b) q :=
    ((hg a b).contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hm₂ (q : Four) (hq : q ∈ S) (a b : Index) :
      ContDiffAt ℝ 2 (fun r => m r a b) q :=
    ((hm a b).contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hφ₂ (q : Four) (hq : q ∈ S) : ContDiffAt ℝ 2 φ q :=
    (hφ.contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hψ₂ (q : Four) (hq : q ∈ S) : ContDiffAt ℝ 2 ψ q :=
    (hψ.contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hnear : ∀ᶠ q in 𝓝 p, (∀ a b, ContDiffAt ℝ 2 (fun r => g r a b) q) ∧
      (∀ a b, ContDiffAt ℝ 2 (fun r => m r a b) q) ∧ IsUnit (g q).det ∧
        DifferentiableAt ℝ φ q ∧ DifferentiableAt ℝ ψ q := by
    filter_upwards [hS.mem_nhds hp] with q hq using ⟨hg₂ q hq, hm₂ q hq, hu q hq,
      (hφ₂ q hq).differentiableAt (by simp), (hψ₂ q hq).differentiableAt (by simp)⟩
  refine linearized_bianchi_from_affine_family γ (hg₂ p hp) (hm₂ p hp) (hu p hp) (hφ₂ p hp)
    (hψ₂ p hp) (Filter.mem_of_superset (hS.mem_nhds hp) (fun q hq => hbase q hq)) hbox
    (affine_ricciScalarDefect_smooth hS hg hm hφ hψ hp (hu p hp) γ) hnear k ?_
  have hc : ContinuousAt (fun t : ℝ => (affineMetric g m t p).det) 0 :=
    (QG.Scalar.Geometry.ADM.det_differentiable.continuous.continuousAt).comp
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
  have htu : ∀ᶠ t in 𝓝 (0 : ℝ), (affineMetric g m t p).det ≠ 0 :=
    hc.eventually_ne (by simpa only [affineMetric_zero] using (hu p hp).ne_zero)
  filter_upwards [htu] with t ht
  let gₜ := affineMetric g m t
  let φₜ := affineScalar φ ψ t
  let U := S ∩ (fun q => (gₜ q).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hgt (i j : Index) : ContDiffOn ℝ ∞ (fun q => gₜ q i j) S := by
    change ContDiffOn ℝ ∞ (fun q => g q i j + t * m q i j) S
    exact (hg i j).add (contDiffOn_const.mul (hm i j))
  have hφt : ContDiffOn ℝ ∞ φₜ S := hφ.add (contDiffOn_const.mul hψ)
  have hdet : ContDiffOn ℝ ∞ (fun q => (gₜ q).det) S := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => hgt (σ j) j)
  have hU : IsOpen U := hdet.continuousOn.isOpen_inter_preimage hS isOpen_ne
  have hpU : p ∈ U := ⟨hp, ht⟩
  have hUs (q : Four) (hq : q ∈ U) : (gₜ q).IsSymm := by
    change (g q + t • m q)ᵀ = (g q + t • m q)
    rw [Matrix.transpose_add, Matrix.transpose_smul, (hs q hq.1).eq, (hms q hq.1).eq]
  have hUu (q : Four) (hq : q ∈ U) : IsUnit (gₜ q).det := isUnit_iff_ne_zero.mpr hq.2
  have hφt₂ : ContDiffAt ℝ 2 φₜ p := ((hφt.mono inter_subset_left).contDiffAt
    (hU.mem_nhds hpU)).of_le (by simp)
  have hR (b j : Index) : DifferentiableAt ℝ (fun q => ricci gₜ q b j) p :=
    ((contDiffOn_ricci_entries hU (fun a b => (hgt a b).mono inter_subset_left)
      (fun q hq => (hUu q hq).ne_zero) b j).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hcov (i j l : Index) :
      covariantTensorDerivative gₜ (ricciScalarDefect γ gₜ φₜ) i j l p =
        ricciScalarCovariantDerivative γ gₜ φₜ i j l p :=
    (ricciScalarCovariantDerivative_eq hφt₂ γ i j l (hR j l)).symm
  change (∑ b, ∑ j, (gₜ p)⁻¹ b j * (covariantTensorDerivative gₜ (ricciScalarDefect γ gₜ φₜ) j b k p -
    covariantTensorDerivative gₜ (ricciScalarDefect γ gₜ φₜ) k b j p / 2)) =
      -γ / 2 * box gₜ φₜ p * d4 φₜ k p
  simp only [hcov]
  exact einsteinScalar_contracted_of_open_metric hU
    (fun a b => (hgt a b).mono inter_subset_left) hUs hUu hpU hφt₂ γ k

end QG.Scalar.Fields
