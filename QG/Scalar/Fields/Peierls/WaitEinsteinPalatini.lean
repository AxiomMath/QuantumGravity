import QG.Scalar.Fields.Slices.WaitSourceReciprocity
import QG.Scalar.Geometry.Spacetime.ScalarDivergence

/-! Contracted coordinate Palatini and scalar boundary identities for the actual wait fields. -/

noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (connection_local scalarCurrent scalarCurrent_differentiableAt
  scalarCurrent_divergence contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum gamma gamma_apply matrixD matrixD_apply)
open private densityInv densityInv_entry_differentiableAt d4_densityInv scalarCurrent_eq
  from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private parameter_det_smooth parameter_connection_smooth
  from QG.Scalar.Fields.Peierls.WaitAffineRegularity
open private einsteinScalarBoundaryFlux_parameterRate_smooth from QG.Scalar.Fields.Slices.WaitSourceReciprocity

/-- The linearized Ricci expression with the derivative of the connection
written directly as the coordinate derivative of its variation. -/
private def palatiniRicci (g : Metric4) (U : Four → Index → Index → Index → ℝ) (p : Four) : Tensor :=
  Matrix.of fun i j => ∑ a,
    (d4 (fun q => U q a j i) a p - d4 (fun q => U q a a i) j p +
      ∑ b, (U p a a b * connection g p b j i + connection g p a a b * U p b j i -
        U p a j b * connection g p b a i - connection g p a j b * U p b a i))

private def palatiniFlux (g : Metric4) (U : Four → Index → Index → Index → ℝ)
    (a : Index) (p : Four) : ℝ :=
  ∑ i, ∑ j, (densityInv g p i j * U p a j i - densityInv g p i a * U p j j i)

private theorem palatini_d4_sub {f g : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (k : Index) :
    d4 (fun q => f q - g q) k p = d4 f k p - d4 g k p := by
  change fderiv ℝ (f - g) p (unit4 k) = fderiv ℝ f p (unit4 k) - fderiv ℝ g p (unit4 k)
  rw [fderiv_sub hf hg]
  rfl

private theorem index_sum_four (f : Index → ℝ) : (∑ a, f a) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 3500000 in
private theorem palatini_contracted (g : Metric4) (U : Four → Index → Index → Index → ℝ)
    {p : Four} (hg : DifferentiableAt ℝ g p) (hdet : (g p).det < 0)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hU : ∀ a i j, DifferentiableAt ℝ (fun q => U q a i j) p) :
    contract (densityInv g p) (palatiniRicci g U p) = ∑ a, d4 (palatiniFlux g U a) a p := by
  obtain ⟨hcomp, htor⟩ := connection_local hgs (isUnit_iff_ne_zero.mpr hdet.ne)
  let W := densityInv g
  let Γ := gamma g
  have hW (a b : Index) : DifferentiableAt ℝ (fun q => W q a b) p :=
    densityInv_entry_differentiableAt hg hdet a b
  have hWD (a i j : Index) : d4 (fun q => W q i j) a p =
      (Γ a p).trace * W p i j - ∑ b, (Γ a p i b * W p b j + W p i b * Γ a p j b) := by
    change matrixD (densityInv g) a p i j = _
    rw [d4_densityInv hg hdet hcomp]
    simp only [W, Γ, densityInv, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.add_apply, smul_eq_mul, mul_sub, mul_add, Finset.mul_sum,
      sub_sub, Finset.sum_add_distrib]
    apply congrArg₂ (· - ·)
    · ring
    · rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
  have hD (a : Index) : d4 (palatiniFlux g U a) a p = ∑ i, ∑ j,
      (d4 (fun q => W q i j) a p * U p a j i + W p i j * d4 (fun q => U q a j i) a p -
        (d4 (fun q => W q i a) a p * U p j j i + W p i a * d4 (fun q => U q j j i) a p)) := by
    have hd₁ (i j : Index) : DifferentiableAt ℝ (fun q => W q i j * U q a j i) p :=
      (hW i j).mul (hU a j i)
    have hd₂ (i j : Index) : DifferentiableAt ℝ (fun q => W q i a * U q j j i) p :=
      (hW i a).mul (hU j j i)
    let term (i j : Index) : Function4 := fun q => W q i j * U q a j i - W q i a * U q j j i
    have hd (i j : Index) : DifferentiableAt ℝ (term i j) p := (hd₁ i j).sub (hd₂ i j)
    change d4 (fun q => ∑ i, ∑ j, term i j q) a p = _
    rw [d4_sum Finset.univ (f := fun i q => ∑ j, term i j q)
      (fun i _ => DifferentiableAt.fun_sum fun j _ => hd i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d4_sum Finset.univ (f := term i) (fun j _ => hd i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change d4 (fun q => W q i j * U q a j i - W q i a * U q j j i) a p = _
    rw [palatini_d4_sub (hd₁ i j) (hd₂ i j), d4_mul (hW i j) (hU a j i),
      d4_mul (hW i a) (hU j j i)]
  have ht (a i j : Index) : Γ i p a j = Γ j p a i := htor i j a
  simp only [contract, palatiniRicci, Matrix.of_apply, hD, hWD, ← gamma_apply,
    index_sum_four, Matrix.trace, Matrix.diag]
  change _ = _
  simp only [← show Γ = gamma g from rfl, ht 0 1 0, ht 1 1 0, ht 2 1 0, ht 3 1 0,
    ht 0 2 0, ht 1 2 0, ht 2 2 0, ht 3 2 0, ht 0 2 1, ht 1 2 1, ht 2 2 1, ht 3 2 1,
    ht 0 3 0, ht 1 3 0, ht 2 3 0, ht 3 3 0, ht 0 3 1, ht 1 3 1, ht 2 3 1, ht 3 3 1,
    ht 0 3 2, ht 1 3 2, ht 2 3 2, ht 3 3 2]
  ring1

private theorem palatiniConnectionVariation_differentiableAt {g m : Metric4} {p : Four}
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p)
    (hm : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p) (hdet : IsUnit (g p).det)
    (a i j : Index) : DifferentiableAt ℝ (fun q => connectionVariation g m q a i j) p := by
  have hG := (contDiffAt_metric_iff.mpr hg).differentiableAt two_ne_zero
  have hM := (contDiffAt_metric_iff.mpr hm).differentiableAt two_ne_zero
  have hInv := QG.Scalar.Geometry.ADM.matrix_inv_differentiableAt hG hdet
  have hEntry (f : Metric4) (hf : DifferentiableAt ℝ f p) (i j : Index) :
      DifferentiableAt ℝ (fun q => f q i j) p := by
    let L : Tensor →ₗ[ℝ] ℝ :=
      { toFun := fun T => T i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.differentiableAt.comp p hf
  have hNum {g' : Metric4} (h : ∀ a b, ContDiffAt ℝ 2 (fun q => g' q a b) p) (a i j : Index) :
      DifferentiableAt ℝ (fun q => connectionNumerator g' q a i j) p := by
    have hd (a b k : Index) := differentiableAt_d4 (h a b) k
    simp only [connectionNumerator, matrixD_apply]
    exact ((hd a j i).add (hd a i j)).sub (hd i j a)
  have hRaise : DifferentiableAt ℝ (fun q => raise (g q) (m q)) p := (hInv.mul hM).mul hInv
  have hsum : DifferentiableAt ℝ (fun q => ∑ k,
      ((-raise (g q) (m q) a k) * connectionNumerator g q k i j +
        (g q)⁻¹ a k * connectionNumerator m q k i j)) p :=
    DifferentiableAt.fun_sum fun k _ =>
      ((hEntry _ hRaise a k).neg.mul (hNum hg k i j)).add
        ((hEntry _ hInv a k).mul (hNum hm k i j))
  simpa only [connectionVariation, Matrix.neg_apply, div_eq_mul_inv] using
    hsum.mul_const ((2 : ℝ)⁻¹)

private theorem palatiniRicci_eq_ricciVariation {S : Set Four} (hS : IsOpen S)
    {g m : Metric4} (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hdet : ∀ q ∈ S, IsUnit (g q).det) {p : Four} (hp : p ∈ S) :
    palatiniRicci g (connectionVariation g m) p = ricciVariation g m p := by
  let T : Set (ℝ × Four) := Prod.snd ⁻¹' S
  let G (z : ℝ × Four) := affineMetric g m z.1 z.2
  let O := T ∩ (fun z => (G z).det) ⁻¹' {d : ℝ | d ≠ 0}
  have hT : IsOpen T := hS.preimage continuous_snd
  have hmaps : MapsTo Prod.snd T S := fun _ hz => hz
  have hGT (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) T := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => g z.2 i j + z.1 * m z.2 i j) T
    exact ((hg i j).comp contDiff_snd.contDiffOn hmaps).add
      (contDiff_fst.contDiffOn.mul ((hm i j).comp contDiff_snd.contDiffOn hmaps))
  have hO : IsOpen O := (parameter_det_smooth hGT).continuousOn.isOpen_inter_preimage hT isOpen_ne
  have hOp : ((0 : ℝ),p) ∈ O := by
    refine ⟨hp, ?_⟩
    change (G (0,p)).det ≠ 0
    simpa only [G, affineMetric_zero] using (hdet p hp).ne_zero
  have hΓ₂ (a i j : Index) : ContDiffAt ℝ 2
      (fun z : ℝ × Four => connection (affineMetric g m z.1) z.2 a i j) (0,p) :=
    (((parameter_connection_smooth hO (fun i j => (hGT i j).mono inter_subset_left)
      (fun _ hz => hz.2) a i j).contDiffAt (hO.mem_nhds hOp)).of_le (by simp))
  have hg₂ (q : Four) (hq : q ∈ S) (i j : Index) : ContDiffAt ℝ 2 (fun q => g q i j) q :=
    ((hg i j).contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hm₂ (q : Four) (hq : q ∈ S) (i j : Index) : ContDiffAt ℝ 2 (fun q => m q i j) q :=
    ((hm i j).contDiffAt (hS.mem_nhds hq)).of_le (by simp)
  have hΓ (q : Four) (hq : q ∈ S) (a i j : Index) := hasDerivAt_connection_affine
    (fun i j => (hg₂ q hq i j).differentiableAt two_ne_zero)
    (fun i j => (hm₂ q hq i j).differentiableAt two_ne_zero) (hdet q hq) a i j
  have hD (k a i j : Index) := hasDerivAt_d4_of_family (hΓ₂ a i j)
    ((show ∀ᶠ q in 𝓝 p, q ∈ S from hS.mem_nhds hp).mono fun q hq => hΓ q hq a i j) k
  ext i j
  have h := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    ((hD a a j i).sub (hD j a a i)).fun_add
      (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
        ((hΓ p hp a a b).fun_mul (hΓ p hp b j i)).fun_sub ((hΓ p hp a j b).fun_mul (hΓ p hp b a i)))
  have hpala : HasDerivAt (fun t => ricci (affineMetric g m t) p i j)
      (palatiniRicci g (connectionVariation g m) p i j) 0 := by
    convert h using 1
    · funext t
      simp only [ricci, riemann, Matrix.of_apply, Pi.sub_apply]
    · simp only [palatiniRicci, Matrix.of_apply, affineMetric_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
  exact hpala.unique (hasDerivAt_ricci_affine (hg₂ p hp) (hm₂ p hp) (hdet p hp) i j)

/-- The first boundary flux uses the actual Ricci variation and scalar wave
operator for the unmodified coordinate fields. -/
theorem einsteinScalarBoundaryFlux_divergence {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hdet : ∀ q ∈ S, (g q).det < 0)
    {p : Four} (hp : p ∈ S) (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : DifferentiableAt ℝ u.2 p) :
    ∑ a, d4 (einsteinScalarBoundaryFlux c g φ u a) a p =
      massElement (g p) *
        (c.gamma⁻¹ * contract (g p)⁻¹ (ricciVariation g u.1 p) -
          (∑ i, ∑ j, (g p)⁻¹ i j * (d4 u.2 i p * d4 φ j p)) - u.2 p * box g φ p) := by
  let U := connectionVariation g u.1
  let W := densityInv g
  have hg₂ (i j : Index) : ContDiffAt ℝ 2 (fun q => g q i j) p :=
    ((hg i j).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hu₂ (i j : Index) : ContDiffAt ℝ 2 (fun q => u.1 q i j) p :=
    ((hu i j).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hG := (contDiffAt_metric_iff.mpr hg₂).differentiableAt two_ne_zero
  have hdp := hdet p hp
  have hU (a i j : Index) : DifferentiableAt ℝ (fun q => U q a i j) p :=
    palatiniConnectionVariation_differentiableAt hg₂ hu₂ (isUnit_iff_ne_zero.mpr hdp.ne) a i j
  have hW (i j : Index) : DifferentiableAt ℝ (fun q => W q i j) p :=
    densityInv_entry_differentiableAt hG hdp i j
  have hF (a : Index) : DifferentiableAt ℝ (palatiniFlux g U a) p := by
    unfold palatiniFlux
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((hW i j).mul (hU a j i)).sub ((hW i a).mul (hU j j i))
  have hflux (a : Index) : einsteinScalarBoundaryFlux c g φ u a =
      fun q => c.gamma⁻¹ * palatiniFlux g U a q - u.2 q * scalarCurrent g φ a q := by
    funext q
    simp only [einsteinScalarBoundaryFlux, palatiniFlux, U, scalarCurrent_eq, densityInv,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    ring
  have hD (a : Index) : d4 (einsteinScalarBoundaryFlux c g φ u a) a p =
      c.gamma⁻¹ * d4 (palatiniFlux g U a) a p -
        (d4 u.2 a p * scalarCurrent g φ a p + u.2 p * d4 (scalarCurrent g φ a) a p) := by
    have hJ := scalarCurrent_differentiableAt hG hdp hφ a
    rw [hflux]
    have hconst : d4 (fun q => c.gamma⁻¹ * palatiniFlux g U a q) a p =
        c.gamma⁻¹ * d4 (palatiniFlux g U a) a p := by
      unfold d4
      rw [fderiv_const_mul (hF a)]
      rfl
    calc
      _ = d4 (fun q => c.gamma⁻¹ * palatiniFlux g U a q) a p -
          d4 (fun q => u.2 q * scalarCurrent g φ a q) a p :=
        palatini_d4_sub ((hF a).const_mul c.gamma⁻¹) (hψ.mul hJ) a
      _ = _ := by rw [hconst, d4_mul hψ hJ]
  have hRicci : (∑ a, d4 (palatiniFlux g U a) a p) =
      massElement (g p) * contract (g p)⁻¹ (ricciVariation g u.1 p) := by
    rw [← palatini_contracted g U hG hdp hs hU,
      palatiniRicci_eq_ricciVariation hS hg hu (fun q hq => isUnit_iff_ne_zero.mpr (hdet q hq).ne) hp]
    simp only [contract, densityInv, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hgrad : (∑ a, d4 u.2 a p * scalarCurrent g φ a p) =
      massElement (g p) * (∑ i, ∑ j, (g p)⁻¹ i j * (d4 u.2 i p * d4 φ j p)) := by
    simp only [scalarCurrent_eq, densityInv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hD, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hRicci, hgrad, scalarCurrent_divergence hG hdp hs hφ]
  ring

/-- Parameter differentiation commutes with the spacetime divergence of the
explicit boundary flux on an open smooth slab. -/
theorem hasDerivAt_einsteinScalarBoundaryDivergence {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (huφ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvφ : ContDiffOn ℝ ∞ v.2 S)
    {p : Four} (hp : p ∈ S) :
    HasDerivAt (fun t : ℝ => ∑ a, d4 (einsteinScalarBoundaryFlux c
      (affineMetric g u.1 t) (affineScalar φ u.2 t) v a) a p)
      (∑ a, d4 (fun q => deriv (fun t : ℝ => einsteinScalarBoundaryFlux c
        (affineMetric g u.1 t) (affineScalar φ u.2 t) v a q) 0) a p) 0 := by
  apply HasDerivAt.fun_sum
  intro a _
  let B (z : ℝ × Four) := einsteinScalarBoundaryFlux c (affineMetric g u.1 z.1)
    (affineScalar φ u.2 z.1) v a z.2
  obtain ⟨O, hO, hzero, hB⟩ :=
    einsteinScalarBoundaryFlux_parameter_smooth hS hg hd hφ hu huφ hv hvφ a
  have hB₂ (q : Four) (hq : q ∈ S) : ContDiffAt ℝ 2 B (0,q) :=
    (hB.contDiffAt (hO.mem_nhds (hzero q hq))).of_le (by simp)
  have hV : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t : ℝ => B (t,q))
      (deriv (fun t : ℝ => B (t,q)) 0) 0 := by
    filter_upwards [hS.mem_nhds hp] with q hq
    have hpath : DifferentiableAt ℝ (fun t : ℝ => (t,q)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact ((hB₂ q hq).differentiableAt two_ne_zero).comp 0 hpath |>.hasDerivAt
  exact hasDerivAt_d4_of_family (hB₂ p hp) hV a

/-- The divergence of the antisymmetrized current is the difference of the
two variations of the flux divergence. -/
theorem einsteinScalarLagrangeCurrent_divergence_eq {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (huφ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvφ : ContDiffOn ℝ ∞ v.2 S)
    {p : Four} (hp : p ∈ S) :
    (∑ a, d4 (einsteinScalarLagrangeCurrent c g φ u v a) a p) =
      deriv (fun t : ℝ => ∑ a, d4 (einsteinScalarBoundaryFlux c
        (affineMetric g u.1 t) (affineScalar φ u.2 t) v a) a p) 0 -
      deriv (fun t : ℝ => ∑ a, d4 (einsteinScalarBoundaryFlux c
        (affineMetric g v.1 t) (affineScalar φ v.2 t) u a) a p) 0 := by
  rw [(hasDerivAt_einsteinScalarBoundaryDivergence hS hg hd hφ hu huφ hv hvφ hp).deriv,
    (hasDerivAt_einsteinScalarBoundaryDivergence hS hg hd hφ hv hvφ hu huφ hp).deriv,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact palatini_d4_sub
    (((einsteinScalarBoundaryFlux_parameterRate_smooth hS hg hd hφ hu huφ hv hvφ a).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp))
    (((einsteinScalarBoundaryFlux_parameterRate_smooth hS hg hd hφ hv hvφ hu huφ a).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)) a

end QG.Scalar.Fields
