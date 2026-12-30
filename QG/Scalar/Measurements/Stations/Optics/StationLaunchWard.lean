import QG.Scalar.Fields.Slices.SourceWard
import QG.Scalar.Fields.Slices.ADMWaitSupport
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The converse Ward implication for a pure metric source on an open slab. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel
open QG.Scalar.Fields (inv_contDiffOn_entries)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply matrixOf_apply matrixOf_id)
open private sourceFlux sourceDivergence lowerSourceVector sourceFlux_identity
  integral_derivative_compact from QG.Scalar.Fields.Slices.SourceWard
open private det_contDiffOn_entries from QG.Scalar.Fields.Slices.ADMWaitSupport

set_option autoImplicit false
set_option maxHeartbeats 1500000

local instance launchWardVolumeHaar : (volume : Measure Four).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

private theorem launchWard_d4_zero {f : Function4} {p : Four}
    (hf : f =ᶠ[𝓝 p] fun _ => 0) (i : Index) : d4 f i p = 0 := by
  simp [d4, hf.fderiv_eq]

/-- Annihilating smooth compactly supported Lie variations implies the
pointwise Ward equation for a pure metric source on the open slab. -/
theorem stationLaunchWard {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Metric4}
    (hI : IsOpen I) (hJ : MetricSource J) (hS : Prod.fst '' tsupport J ⊆ I)
    (hg : ContDiffOn ℝ 2 g (Prod.fst ⁻¹' I))
    (hreg : ∀ p, p.1 ∈ I → (g p).IsSymm ∧ (g p).det < 0)
    (hTest : ∀ X : Four → Four, ContDiff ℝ ∞ X → HasCompactSupport X →
      sourcePair g (J,0) (ScalarModel.Null.lie g X,0) = 0) :
    CompleteSource g φ I (J,0) := by
  let S : Set Four := Prod.fst ⁻¹' I
  have hSlab : IsOpen S := hI.preimage continuous_fst
  have hAt {p : Four} (hp : p ∈ S) : S ∈ 𝓝 p := hSlab.mem_nhds hp
  have hOutside {p : Four} (hp : p ∉ S) : p ∉ tsupport J :=
    fun hj => hp (hS ⟨p, hj, rfl⟩)
  have hJzero {p : Four} (hp : p ∉ tsupport J) : J =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport J).isOpen_compl.mem_nhds hp] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hDzero {p : Four} (hp : p ∉ tsupport J) (j : Index) :
      sourceDivergence g (J,0) p j = 0 := by
    have hentry (i : Index) : (fun q => J q i j) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hJzero hp] with q hq
      change J q = 0 at hq
      simp [hq]
    have hJp : J p = 0 := (hJzero hp).eq_of_nhds
    simp [sourceDivergence, hJp, fun i => launchWard_d4_zero (hentry i) i]
  have hgEntry (i j : Index) : ContDiffOn ℝ 2 (fun p => g p i j) S :=
    fun p hp => ((contDiffAt_metric_iff.mp (hg.contDiffAt (hAt hp))) i j).contDiffWithinAt
  have hJEntry (i j : Index) : ContDiff ℝ 1 (fun p => J p i j) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (contDiffAt_metric_iff.mp (hJ.2.1 1).contDiffAt) i j
  have hMass : ContDiffOn ℝ 2 (fun p => massElement (g p)) S :=
    (det_contDiffOn_entries hgEntry).neg.sqrt (fun p hp => neg_ne_zero.mpr (hreg p hp).2.ne)
  have hConnection (a i j : Index) : ContinuousOn (fun p => connection g p a i j) S := by
    have hInv := inv_contDiffOn_entries hgEntry (fun p hp => (hreg p hp).2.ne)
    have hDeriv (k b d : Index) : ContinuousOn (d4 (fun p => g p b d) k) S :=
      ((hgEntry b d).continuousOn_fderiv_of_isOpen hSlab (by norm_num)).clm_apply
        continuousOn_const
    unfold connection
    exact (continuousOn_finsetSum _ fun b _ => (hInv a b).continuousOn.mul
      (((hDeriv i b j).add (hDeriv j b i)).sub (hDeriv b i j))).div_const 2
  let F (k : Index) (p : Four) :=
    massElement (g p) * ∑ j, sourceDivergence g (J,0) p j * g p j k
  have hF (k : Index) : Continuous (F k) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ S
    · have hD (j : Index) : ContinuousOn (fun q => sourceDivergence g (J,0) q j) S := by
        unfold sourceDivergence
        exact continuousOn_finsetSum _ fun i _ =>
          (((hJEntry i j).fderiv_right (m := 0) (by simp)).clm_apply
            contDiff_const).continuous.continuousOn.add
            (continuousOn_finsetSum _ fun r _ =>
              ((hConnection i i r).mul (hJEntry r j).continuous.continuousOn).add
                ((hConnection j i r).mul (hJEntry i r).continuous.continuousOn))
      exact (hMass.continuousOn.mul (continuousOn_finsetSum _ fun j _ =>
        (hD j).mul (hgEntry j k).continuousOn)).continuousAt (hAt hp)
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport J).isOpen_compl.mem_nhds (hOutside hp)] with q hq
      simp [F, fun j => hDzero hq j]
  have hFluxZero {X : Four → Four} {p : Four} (hp : p ∉ tsupport J) (i : Index) :
      sourceFlux g (J,0) X i =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hJzero hp] with q hq
    change J q = 0 at hq
    simp [sourceFlux, hq]
  have hFluxSupport (X : Four → Four) (i : Index) :
      HasCompactSupport (sourceFlux g (J,0) X i) := by
    apply HasCompactSupport.intro hJ.1
    intro p hp
    exact (hFluxZero hp i).eq_of_nhds
  have hFluxDiff {X : Four → Four} (hX : ContDiff ℝ 1 X) (i : Index) :
      ContDiff ℝ 1 (sourceFlux g (J,0) X i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ S
    · have hMassAt : ContDiffAt ℝ 1 (fun q => massElement (g q)) p :=
        (hMass.contDiffAt (hAt hp)).of_le (by norm_num)
      have hMetricAt (j k : Index) : ContDiffAt ℝ 1 (fun q => g q j k) p :=
        ((hgEntry j k).contDiffAt (hAt hp)).of_le (by norm_num)
      apply hMassAt.mul
      exact ContDiffAt.sum fun j _ => (hJEntry i j).contDiffAt.mul
        (ContDiffAt.sum fun k _ => (hMetricAt j k).mul
          (by simpa only [Function.comp_def, coordinate_apply] using
            (coordinate k).contDiff.contDiffAt.comp p hX.contDiffAt))
    · exact contDiffAt_const.congr_of_eventuallyEq (hFluxZero (hOutside hp) i)
  have hTestF (k : Index) (η : Function4) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
      (∫ p, η p * F k p) = 0 := by
    let X : Four → Four := fun p => η p • unit4 k
    have hX : ContDiff ℝ ∞ X := hη.smul contDiff_const
    have hXc : HasCompactSupport X := by
      apply HasCompactSupport.intro hc
      intro p hp
      simp [X, image_eq_zero_of_notMem_tsupport hp]
    have hLower (j : Index) (p : Four) : lowerSourceVector g X j p = η p * g p j k := by
      have hUnit (i : Index) : at4 (unit4 k) i = if i = k then 1 else 0 := by
        simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply]
          using congrFun (congrFun matrixOf_id i) k
      have hCoord (i : Index) : at4 (X p) i = if i = k then η p else 0 := by
        change at4 (η p • unit4 k) i = _
        rw [← coordinate_apply, map_smul, coordinate_apply, hUnit]
        split <;> simp
      simpa only [lowerSourceVector, hCoord, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] using mul_comm (g p j k) (η p)
    let D (i : Index) := d4 (sourceFlux g (J,0) X i) i
    have hIdentity (p : Four) : contract (J p) (Null.lie g X p) * massElement (g p) =
        2 * (∑ i, D i p) - 2 * (η p * F k p) := by
      by_cases hp : p ∈ S
      · have hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm :=
          Filter.Eventually.mono (hAt hp) fun q hq => (hreg q hq).1
        have hid := sourceFlux_identity (J := (J,0)) (X := X)
          ((hg.contDiffAt (hAt hp)).of_le (by norm_num)) (hJ.2.1 1).contDiffAt
          (hX.differentiable (by simp) p) hs (hreg p hp).2 (hJ.2.2 p)
        have hsum : (∑ j, sourceDivergence g (J,0) p j * lowerSourceVector g X j p) =
            η p * ∑ j, sourceDivergence g (J,0) p j * g p j k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hLower]; ring
        rw [hsum] at hid
        dsimp [D, F] at hid ⊢
        linear_combination -hid
      · have hJn := hOutside hp
        have hjp : J p = 0 := (hJzero hJn).eq_of_nhds
        have hDp (i : Index) : D i p = 0 := launchWard_d4_zero (hFluxZero hJn i) i
        simp [contract, hjp, hDp, F, fun j => hDzero hJn j]
    have hFluxRegular (i : Index) : ContDiff ℝ 1 (sourceFlux g (J,0) X i) :=
      hFluxDiff (hX.of_le (by simp)) i
    have hDi (i : Index) : Integrable (D i) := by
      have hCont : ContDiff ℝ 0 (D i) :=
        ((hFluxRegular i).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const
      exact hCont.continuous.integrable_of_hasCompactSupport
        ((hFluxSupport X i).fderiv_apply ℝ (unit4 i))
    have hDint : (∫ p, ∑ i, D i p) = 0 := by
      rw [integral_finsetSum _ (fun i _ => hDi i)]
      simp only [D, integral_derivative_compact (hFluxRegular _)
        (hFluxSupport X _), Finset.sum_const_zero]
    have hηFi : Integrable (fun p => η p * F k p) :=
      (hη.continuous.mul (hF k)).integrable_of_hasCompactSupport (hc.mul_right)
    have h := hTest X hX hXc
    change (∫ p, (contract (J p) (Null.lie g X p) + (0 : ℝ) * 0) * massElement (g p)) = 0 at h
    simp only [zero_mul, add_zero, hIdentity] at h
    rw [integral_sub ((integrable_finsetSum _ (fun i _ => hDi i)).const_mul 2) (hηFi.const_mul 2),
      integral_const_mul, integral_const_mul, hDint] at h
    linarith
  have hFzero (k : Index) : F k = 0 := by
    have hAE : ∀ᵐ p ∂(volume : Measure Four), F k p = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF k).locallyIntegrable
      exact hTestF k
    exact Measure.eq_of_ae_eq hAE (hF k) continuous_zero
  refine ⟨hJ, HasCompactSupport.zero, fun _ => contDiff_const, ?_, ?_⟩
  · simpa [locus] using hS
  · intro p hp j
    let v := sourceDivergence g (J,0) p
    have hm : massElement (g p) ≠ 0 :=
      (Real.sqrt_pos_of_pos (neg_pos.mpr (hreg p hp).2)).ne'
    have hv : v ᵥ* g p = 0 := by
      funext k
      exact (mul_eq_zero.mp (congrFun (hFzero k) p)).resolve_left hm
    have hv0 : v = 0 := by
      rw [← Matrix.vecMul_one v, ← Matrix.mul_nonsing_inv (g p)
        (isUnit_iff_ne_zero.mpr (hreg p hp).2.ne), ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
    change 2 * v j = (0 : Function4) p * _
    rw [hv0]
    simp

end QG.Scalar.Measurements.Stations
