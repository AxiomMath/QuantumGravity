import QG.Scalar.Geometry.Spacetime.MetricDifferential
import QG.ScalarModel.NullFace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Complete sources annihilate metric and scalar changes induced by the
same spacetime vector field. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_massElement massElement_differentiableAt)
open QG.Scalar.Geometry.Gauge (coordinate d4_mul d4_sum gamma matrixD gamma_apply linear_expansion gamma_compatible coordinate_apply)

set_option maxHeartbeats 1350000

local instance wardVolumeHaar : (volume : Measure Four).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

private theorem connection_compatible_local {g : Metric4} {p : Four}
    (hs : ∀ᶠ x in 𝓝 p, (g x).IsSymm) (hn : IsUnit (g p).det) (i : Index) :
    matrixD g i p = (gamma g i p)ᵀ * g p + g p * gamma g i p := by
  let G : Metric4 := fun q => (2 : ℝ)⁻¹ • (g q + (g q)ᵀ)
  have hG (q : Four) : (G q)ᵀ = G q := by
    simp only [G, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have he : G =ᶠ[𝓝 p] g := hs.mono fun q hq => by
    rw [show G q = (2 : ℝ)⁻¹ • (g q + (g q)ᵀ) from rfl, hq.eq, ← two_smul ℝ,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hd (a b j : Index) : d4 (fun q => G q a b) j p = d4 (fun q => g q a b) j p :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 j)) ((he.fun_comp fun A => A a b).fderiv_eq)
  have hmat : matrixD G i p = matrixD g i p := Matrix.ext fun a b => hd a b i
  have hconn : gamma G i p = gamma g i p := by
    ext a b
    simp only [gamma_apply, connection, he.eq_of_nhds, hd]
  simpa only [hmat,hconn,he.eq_of_nhds] using
    gamma_compatible hG i p (he.eq_of_nhds.symm ▸ hn)

private theorem source_connection_torsion (g : Metric4) (p : Four)
    (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (r i j : Index) :
    connection g p r i j = connection g p r j i := by
  simp only [connection]
  have h : (fun q => g q i j) =ᶠ[𝓝 p] (fun q => g q j i) :=
    hs.mono fun q hq => hq.apply j i
  have hEq (k : Index) := congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) h.fderiv_eq
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show d4 (fun q => g q i j) k p = d4 (fun q => g q j i) k p from hEq k]
  ring

private theorem volume_derivative_connection {g : Metric4} {p : Four}
    (hg : DifferentiableAt ℝ g p) (hd : (g p).det < 0)
    (hs : ∀ᶠ x in 𝓝 p, (g x).IsSymm) (i : Index) :
    d4 (fun q => massElement (g q)) i p =
      massElement (g p) * ∑ k, connection g p k i k := by
  have hu : IsUnit (g p).det := isUnit_iff_ne_zero.mpr hd.ne
  rw [d4_massElement hg hd,connection_compatible_local hs hu]
  have h : (((g p)⁻¹ * ((gamma g i p)ᵀ * g p + g p * gamma g i p))).trace =
      2 * (gamma g i p).trace := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc (g p)⁻¹ (g p) (gamma g i p),
      nonsing_inv_mul _ hu, one_mul, Matrix.trace_add, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((g p)⁻¹ * (gamma g i p)ᵀ) (g p), ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, one_mul, Matrix.trace_transpose]
    ring
  rw [h, Matrix.trace]
  simp only [Matrix.diag_apply, gamma_apply]
  ring

private def lowerSourceVector (g : Metric4) (X : Four → Four) (j : Index) (p : Four) : ℝ :=
  ∑ k, g p j k * at4 (X p) k

private theorem lowerSourceVector_diff {g : Metric4} {X : Four → Four} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hX : DifferentiableAt ℝ X p) (j : Index) :
    DifferentiableAt ℝ (lowerSourceVector g X j) p :=
  DifferentiableAt.fun_sum fun k _ => ((contDiffAt_metric_iff.mp hg j k).differentiableAt one_ne_zero).mul
    (by simpa only [Function.comp_def,coordinate_apply] using
      (coordinate k).differentiableAt.comp p hX)

private theorem lie_lowerSourceVector {g : Metric4} {X : Four → Four} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hX : DifferentiableAt ℝ X p)
    (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hd : (g p).det < 0) (i j : Index) :
    Null.lie g X p i j = d4 (lowerSourceVector g X j) i p +
      d4 (lowerSourceVector g X i) j p -
        2 * ∑ k, connection g p k i j * lowerSourceVector g X k p := by
  have hu : IsUnit (g p).det := isUnit_iff_ne_zero.mpr hd.ne
  have hcomp (k a b : Index) : d4 (fun q => g q a b) k p =
      ∑ l, (connection g p l k a * g p l b + g p a l * connection g p l k b) := by
    have he := congrArg (fun A : Tensor => A a b) (connection_compatible_local hs hu k)
    simpa only [matrixD, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      gamma_apply, Finset.sum_add_distrib] using he
  have hXd (k : Index) : DifferentiableAt ℝ (fun q => at4 (X q) k) p := by
    simpa only [Function.comp_def,coordinate_apply] using (coordinate k).differentiableAt.comp p hX
  have hder (a k : Index) : d4 (lowerSourceVector g X a) k p =
      ∑ l, (d4 (fun q => g q a l) k p * at4 (X p) l +
        g p a l * d4 (fun q => at4 (X q) l) k p) := by
    change d4 (fun q => ∑ l, g q a l * at4 (X q) l) k p = _
    rw [d4_sum Finset.univ (f := fun l q => g q a l * at4 (X q) l) (fun l _ =>
      ((contDiffAt_metric_iff.mp hg a l).differentiableAt one_ne_zero).mul (hXd l))]
    exact Finset.sum_congr rfl fun l _ =>
      d4_mul ((contDiffAt_metric_iff.mp hg a l).differentiableAt one_ne_zero)
        (hXd l) k
  have he (k : Index) : d4 (fun q => g q j k) i p + d4 (fun q => g q i k) j p -
      d4 (fun q => g q i j) k p =
        2 * ∑ l, connection g p l i j * g p l k := by
    simp only [hcomp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [source_connection_torsion g p hs l j i,source_connection_torsion g p hs l k i,
      source_connection_torsion g p hs l k j,hs.self_of_nhds.apply j l]
    ring
  have hswap : (∑ k, connection g p k i j * lowerSourceVector g X k p) =
      ∑ l, (∑ k, connection g p k i j * g p k l) * at4 (X p) l := by
    simp only [lowerSourceVector, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [Null.lie, Matrix.of_apply,hder,hswap,Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hs.self_of_nhds.apply k j]
  linear_combination -at4 (X p) k * he k


private def sourceFlux (g : Metric4) (J : Source) (X : Four → Four) (i : Index)
    (p : Four) : ℝ :=
  massElement (g p) * ∑ j, J.1 p i j * lowerSourceVector g X j p

private def sourceDivergence (g : Metric4) (J : Source) (p : Four) (j : Index) : ℝ :=
  ∑ i, (d4 (fun q => J.1 q i j) i p + ∑ k,
    (connection g p i i k * J.1 p k j + connection g p j i k * J.1 p i k))

private theorem sourceFlux_identity {g : Metric4} {J : Source} {X : Four → Four}
    {p : Four} (hg : ContDiffAt ℝ 1 g p) (hJ : ContDiffAt ℝ 1 J.1 p)
    (hX : DifferentiableAt ℝ X p) (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hd : (g p).det < 0) (hJs : (J.1 p).IsSymm) :
    2 * (∑ i, d4 (sourceFlux g J X i) i p) =
      massElement (g p) * (contract (J.1 p) (Null.lie g X p) +
        2 * ∑ j, sourceDivergence g J p j * lowerSourceVector g X j p) := by
  let L := lowerSourceVector g X
  let A := fun i j => J.1 p i j * d4 (L j) i p
  let B := fun i j => d4 (fun q => J.1 q i j) i p * L j p
  let T := fun i j => (∑ k, connection g p k i k) * (J.1 p i j * L j p)
  let C := fun i j => ∑ k, J.1 p i j * (connection g p k i j * L k p)
  have hjd (i j : Index) : DifferentiableAt ℝ (fun q => J.1 q i j) p :=
    ((contDiffAt_metric_iff.mp hJ) i j).differentiableAt one_ne_zero
  have hFlux (i : Index) : d4 (sourceFlux g J X i) i p =
      massElement (g p) * ∑ j, (A i j + B i j + T i j) := by
    have hf (j : Index) : DifferentiableAt ℝ (fun q => J.1 q i j * L j q) p :=
      (hjd i j).mul (lowerSourceVector_diff hg hX j)
    change d4 (fun q => massElement (g q) * ∑ j, J.1 q i j * L j q) i p = _
    rw [d4_mul (massElement_differentiableAt (hg.differentiableAt one_ne_zero) hd)
      (DifferentiableAt.fun_sum fun j _ => hf j), volume_derivative_connection
        (hg.differentiableAt one_ne_zero) hd hs, d4_sum _ (fun j _ => hf j)]
    let M := massElement (g p)
    let t := ∑ k, connection g p k i k
    calc
      _ = M * (t * (∑ j, J.1 p i j * L j p) +
          ∑ j, d4 (fun q => J.1 q i j * L j q) i p) := by ring
      _ = M * ∑ j, (t * (J.1 p i j * L j p) +
          d4 (fun q => J.1 q i j * L j q) i p) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [d4_mul (hjd i j) (lowerSourceVector_diff hg hX j)]
        dsimp [A,B,T,t,L]
        ring
  have hLie : contract (J.1 p) (Null.lie g X p) =
      2 * ((∑ i, ∑ j, A i j) - ∑ i, ∑ j, C i j) := by
    have hswap : (∑ i, ∑ j, J.1 p i j * d4 (L i) j p) = ∑ i, ∑ j, A i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hJs.apply i j]
    simp only [contract,lie_lowerSourceVector hg hX hs hd,mul_sub,mul_add,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    change (∑ i, ∑ j, A i j) + (∑ i, ∑ j, J.1 p i j * d4 (L i) j p) - _ = _
    rw [hswap]
    have hC : (∑ i, ∑ j, J.1 p i j * (2 * ∑ k, connection g p k i j * L k p)) =
        2 * ∑ i, ∑ j, C i j := by
      simp only [C,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hC]
    ring
  have hD : (∑ j, sourceDivergence g J p j * L j p) =
      (∑ i, ∑ j, B i j) + (∑ i, ∑ j, T i j) + ∑ i, ∑ j, C i j := by
    simp only [sourceDivergence,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
    have hb : (∑ j, ∑ i, d4 (fun q => J.1 q i j) i p * L j p) =
        ∑ i, ∑ j, B i j := Finset.sum_comm
    have ht : (∑ j, ∑ i, ∑ k, connection g p i i k * J.1 p k j * L j p) =
        ∑ i, ∑ j, T i j := by
      conv_lhs =>
        arg 2
        intro j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [T, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by
          rw [source_connection_torsion g p hs k k i]
          ring
    have hc : (∑ j, ∑ i, ∑ k, connection g p j i k * J.1 p i k * L j p) =
        ∑ i, ∑ j, C i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hb, ht, hc]
    ring
  rw [hLie]
  change _ = massElement (g p) * (_ + 2 * ∑ j, sourceDivergence g J p j * L j p)
  rw [hD]
  simp only [hFlux,← Finset.mul_sum,Finset.sum_add_distrib]
  ring


private theorem sourceRaisedPair {g : Metric4} {φ : Function4} {X : Four → Four}
    {p : Four} (hg : (g p).IsSymm) (hd : (g p).det < 0) :
    (∑ j, (∑ i, (g p)⁻¹ j i * d4 φ i p) * lowerSourceVector g X j p) =
      fderiv ℝ φ p (X p) := by
  have he (k i : Index) : (∑ j, g p j k * (g p)⁻¹ j i) = (1 : Tensor) k i := by
    have h := congrArg (fun M : Tensor => M k i) (mul_nonsing_inv (g p)
      (isUnit_iff_ne_zero.mpr hd.ne))
    rw [Matrix.mul_apply] at h
    exact (Finset.sum_congr rfl fun j _ => by rw [hg.apply k j]).trans h
  calc
    _ = ∑ j, ∑ i, ∑ k, (g p)⁻¹ j i * d4 φ i p * (g p j k * at4 (X p) k) := by
      simp only [lowerSourceVector, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ k, (∑ j, g p j k * (g p)⁻¹ j i) * d4 φ i p * at4 (X p) k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, d4 φ i p * at4 (X p) i := by
      simp only [he, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    _ = _ := by rw [linear_expansion (fderiv ℝ φ p) (X p)]; simp only [d4, smul_eq_mul, mul_comm]

private theorem integral_derivative_compact {f : Function4}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (i : Index) :
    (∫ p, d4 f i p) = 0 := by
  have hfd : Continuous (d4 f i) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hfdi : Integrable (d4 f i) :=
    hfd.integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ (unit4 i))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Four)) (v := unit4 i) (f := fun _ : Four => (1 : ℝ)) (g := f)
    (by simp) (by simp only [one_mul]; exact hfdi) (by simpa only [one_mul] using hfi)
    (fun _ _ => differentiableAt_const _) (fun p _ => hf.differentiable one_ne_zero p)
  simpa [d4] using h

/-- On an open regular slab, a complete compact source annihilates the pure
Lie variation of the metric and scalar together. All integrals use Lebesgue
measure with the metric mass element included in the integrand. -/
theorem completeSource_lie_zero {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}
    (hI : IsOpen I) (hJ : CompleteSource g φ I J)
    (hg : ContDiffOn ℝ 1 g (Prod.fst ⁻¹' I))
    (hreg : ∀ p, p.1 ∈ I → (g p).IsSymm ∧ (g p).det < 0)
    {X : Four → Four} (hX : ContDiffOn ℝ 1 X (Prod.fst ⁻¹' I)) :
    sourcePair g J (Null.lie g X, fun p => fderiv ℝ φ p (X p)) = 0 := by
  have hSlab : IsOpen (Prod.fst ⁻¹' I : Set Four) := hI.preimage continuous_fst
  have hAt {p : Four} (hp : p.1 ∈ I) : (Prod.fst ⁻¹' I : Set Four) ∈ 𝓝 p :=
    hSlab.mem_nhds hp
  have hne {p : Four} (hp : p.1 ∉ I) : p ∉ tsupport J.1 :=
    fun h => hp (hJ.2.2.2.1 ⟨p, Or.inl h, rfl⟩)
  have hJzero {p : Four} (hp : p.1 ∉ I) : J.1 =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport J.1).isOpen_compl.mem_nhds (hne hp)] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hFluxSupport (i : Index) : HasCompactSupport (sourceFlux g J X i) := by
    apply HasCompactSupport.intro hJ.1.1
    intro p hp
    simp [sourceFlux, image_eq_zero_of_notMem_tsupport hp]
  have hFluxDiff (i : Index) : ContDiff ℝ 1 (sourceFlux g J X i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ I
    · have hgp := hg.contDiffAt (hAt hp)
      have hXp := hX.contDiffAt (hAt hp)
      have hjp : ContDiffAt ℝ 1 J.1 p := (hJ.1.2.1 1).contDiffAt
      have hd : ContDiffAt ℝ 1 (fun q => -(g q).det) p := by
        simp only [Matrix.det_apply']
        apply ContDiffAt.neg
        apply ContDiffAt.sum
        intro σ _
        apply contDiffAt_const.mul
        have h (s : Finset Index) : ContDiffAt ℝ 1 (fun q => ∏ j ∈ s, g q (σ j) j) p := by
          induction s using Finset.induction_on with
          | empty => simpa using (contDiffAt_const (c := (1 : ℝ)) (x := p))
          | insert j s hj ih =>
            simp only [Finset.prod_insert hj]
            exact ((contDiffAt_metric_iff.mp hgp) (σ j) j).mul ih
        exact h Finset.univ
      have hv : ContDiffAt ℝ 1 (fun q => massElement (g q)) p :=
        hd.sqrt (show -(g p).det ≠ 0 from neg_ne_zero.mpr (hreg p hp).2.ne)
      apply hv.mul
      exact ContDiffAt.sum fun j _ => ((contDiffAt_metric_iff.mp hjp) i j).mul
        (ContDiffAt.sum fun k _ => ((contDiffAt_metric_iff.mp hgp) j k).mul
          (by simpa only [Function.comp_def, coordinate_apply] using
            (coordinate k).contDiff.contDiffAt.comp p hXp))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hJzero hp] with q hq
      change J.1 q = 0 at hq
      simp [sourceFlux,hq]
  have he (p : Four) : (contract (J.1 p) (Null.lie g X p) +
      J.2 p * fderiv ℝ φ p (X p)) * massElement (g p) =
      2 * ∑ i, d4 (sourceFlux g J X i) i p := by
    by_cases hp : p.1 ∈ I
    · have hsym : ∀ᶠ q in 𝓝 p, (g q).IsSymm := Filter.Eventually.mono (hAt hp) fun q hq => (hreg q hq).1
      rw [sourceFlux_identity (hg.contDiffAt (hAt hp)) (hJ.1.2.1 1).contDiffAt
        ((hX.contDiffAt (hAt hp)).differentiableAt one_ne_zero) hsym (hreg p hp).2 (hJ.1.2.2 p)]
      have hW (j : Index) : 2 * sourceDivergence g J p j =
          J.2 p * ∑ i, (g p)⁻¹ j i * d4 φ i p := hJ.2.2.2.2 p hp j
      have hW' : 2 * (∑ j, sourceDivergence g J p j * lowerSourceVector g X j p) =
          J.2 p * fderiv ℝ φ p (X p) := by
        rw [← sourceRaisedPair (hreg p hp).1 (hreg p hp).2, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hW, mul_assoc]
      rw [hW',mul_comm]
    · have hjz : J.1 p = 0 := (hJzero hp).eq_of_nhds
      have hsz : J.2 p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hp (hJ.2.2.2.1 ⟨p,Or.inr h,rfl⟩)
      have hs (i : Index) : sourceFlux g J X i =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hJzero hp] with q hq
        change J.1 q = 0 at hq
        simp [sourceFlux,hq]
      have hd (i : Index) : d4 (sourceFlux g J X i) i p = 0 := by
        simp [d4, (hs i).fderiv_eq]
      simp [hjz,hsz,contract,hd]
  change (∫ p, (contract (J.1 p) (Null.lie g X p) +
    J.2 p * fderiv ℝ φ p (X p)) * massElement (g p)) = 0
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_derivative_compact (hFluxDiff _) (hFluxSupport _), Finset.sum_const_zero,
      mul_zero]
  · intro i _
    exact (((hFluxDiff i).fderiv_right (m := 0) (by simp)).clm_apply
      contDiff_const).continuous.integrable_of_hasCompactSupport
        ((hFluxSupport i).fderiv_apply ℝ (unit4 i))


private theorem sourcePair_integrand_integrable {g : Metric4} {φ : Function4} {I : Set ℝ}
    {J v : Source} (hI : IsOpen I) (hJ : CompleteSource g φ I J)
    (hg : ContinuousOn g (Prod.fst ⁻¹' I))
    (hv : ContinuousOn v.1 (Prod.fst ⁻¹' I))
    (hw : ContinuousOn v.2 (Prod.fst ⁻¹' I)) :
    Integrable (fun p => (contract (J.1 p) (v.1 p) + J.2 p * v.2 p) * massElement (g p)) := by
  let f : Four → ℝ := fun p =>
    (contract (J.1 p) (v.1 p) + J.2 p * v.2 p) * massElement (g p)
  have hs : IsCompact (locus J) := hJ.1.1.union hJ.2.1
  have hz (p : Four) (hp : p ∉ locus J) : f p = 0 := by
    have h1 : J.1 p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (Or.inl h)
    have h2 : J.2 p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (Or.inr h)
    simp [f,h1,h2,contract]
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.intro hs hz)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1 ∈ I
  · have hU : (Prod.fst ⁻¹' I : Set Four) ∈ 𝓝 p := (hI.preimage continuous_fst).mem_nhds hp
    have hgc := hg.continuousAt hU
    have hwc := hw.continuousAt hU
    have hc : ContinuousOn (fun q => contract (J.1 q) (v.1 q)) (Prod.fst ⁻¹' I) := by
      unfold contract
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (((hJ.1.2.1 1).continuous.matrix_elem i j).continuousOn).mul
          (((continuous_id.matrix_elem i j).comp_continuousOn hv))
    have hd : ContinuousAt (fun q => massElement (g q)) p := by
      unfold massElement
      exact Real.continuous_sqrt.continuousAt.comp (((Continuous.matrix_det continuous_id).continuousAt).comp hgc).neg
    exact ((hc.continuousAt hU).add (((hJ.2.2.1 1).continuous.continuousAt).mul hwc)).mul hd
  · have houts : p ∉ locus J := fun h => hp (hJ.2.2.2.1 ⟨p,h,rfl⟩)
    apply continuousAt_const.congr
    exact Filter.Eventually.mono (hs.isClosed.isOpen_compl.mem_nhds houts)
      (fun q hq => (hz q hq).symm)

/-- Adding the same infinitesimal displacement of the metric and scalar
leaves the complete source pairing unchanged on the open slab. -/
theorem completeSource_movePoints {g : Metric4} {φ : Function4} {I : Set ℝ} {J v : Source}
    (hI : IsOpen I) (hJ : CompleteSource g φ I J)
    (hg : ContDiffOn ℝ 1 g (Prod.fst ⁻¹' I))
    (hφ : ContDiffOn ℝ 1 φ (Prod.fst ⁻¹' I))
    (hreg : ∀ p, p.1 ∈ I → (g p).IsSymm ∧ (g p).det < 0)
    (hv : ContinuousOn v.1 (Prod.fst ⁻¹' I))
    (hw : ContinuousOn v.2 (Prod.fst ⁻¹' I))
    {X : Four → Four} (hX : ContDiffOn ℝ 1 X (Prod.fst ⁻¹' I)) :
    sourcePair g J (Null.movePoints g φ v X) = sourcePair g J v := by
  let W : Source := (Null.lie g X, fun p => fderiv ℝ φ p (X p))
  have hI' : IsOpen (Prod.fst ⁻¹' I : Set Four) := hI.preimage continuous_fst
  have hs : ContinuousOn W.2 (Prod.fst ⁻¹' I) :=
    (hφ.continuousOn_fderiv_of_isOpen hI' le_rfl).clm_apply hX.continuousOn
  have hentry (f : Function4) (hf : ContDiffOn ℝ 1 f (Prod.fst ⁻¹' I)) (i : Index) :
      ContinuousOn (d4 f i) (Prod.fst ⁻¹' I) :=
    (hf.continuousOn_fderiv_of_isOpen hI' le_rfl).clm_apply continuousOn_const
  have hXentry (i : Index) : ContDiffOn ℝ 1 (fun q => at4 (X q) i) (Prod.fst ⁻¹' I) := by
    simpa only [Function.comp_def,coordinate_apply] using (coordinate i).contDiff.comp_contDiffOn hX
  have hgentry (i j : Index) : ContDiffOn ℝ 1 (fun q => g q i j) (Prod.fst ⁻¹' I) :=
    fun p hp => ((contDiffAt_metric_iff.mp (hg.contDiffAt (hI'.mem_nhds hp))) i j).contDiffWithinAt
  have hm : ContinuousOn W.1 (Prod.fst ⁻¹' I) := by
    intro p hp
    apply ((contDiffAt_metric_iff (n := 0)).mpr _).continuousAt.continuousWithinAt
    intro i j
    apply contDiffAt_zero.mpr
    refine ⟨_, hI'.mem_nhds hp, ?_⟩
    change ContinuousOn (fun q => ∑ k, (at4 (X q) k * d4 (fun z => g z i j) k q +
      g q k j * d4 (fun z => at4 (X z) k) i q + g q i k * d4 (fun z => at4 (X z) k) j q)) _
    apply continuousOn_finsetSum
    intro k _
    exact ((((hXentry k).continuousOn).mul
      (hentry _ (hgentry i j) k)).add
        (((hgentry k j).continuousOn).mul (hentry _ (hXentry k) i))).add
      (((hgentry i k).continuousOn).mul (hentry _ (hXentry k) j))
  have hi := sourcePair_integrand_integrable hI hJ hg.continuousOn hv hw
  have hj := sourcePair_integrand_integrable hI hJ hg.continuousOn hm hs
  calc
    _ = sourcePair g J v + sourcePair g J W := by
      unfold sourcePair
      rw [← integral_add hi hj]
      apply integral_congr_ae
      filter_upwards with p
      simp only [Null.movePoints,W,Pi.add_apply,Matrix.add_apply,contract,mul_add,
        Finset.sum_add_distrib]
      ring
    _ = _ := by rw [completeSource_lie_zero hI hJ hg hreg hX,add_zero]

end QG.Scalar.Fields
