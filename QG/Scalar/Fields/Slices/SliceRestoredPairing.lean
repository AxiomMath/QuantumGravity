import QG.Scalar.Fields.Slices.SliceTransportTime
import QG.Scalar.Fields.Slices.WaitSourceWard
import Mathlib.MeasureTheory.Integral.Prod

/-! The complete-source pairing on the actual wait is the future-oriented
integral of its slice pairings and is invariant under the restoring gauge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson
open QG.Scalar.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- The local slice pairing of a spacetime variation, with the actual
background mass element. -/
def sourcePairAt (g : Metric4) (J v : Source) (t : ℝ) : ℝ :=
  ∫ r, (contract (J.1 (t,r)) (v.1 (t,r)) + J.2 (t,r) * v.2 (t,r)) * massElement (g (t,r))

/-- The spacetime pairing has the future orientation of the actual wait.
The compact support hypothesis supplies the zero extension at both endpoints. -/
theorem sourcePair_eq_future_integral {g : Metric4} {φ : Function4} {J v : Source}
    {a b : ℝ} (hJ : CompleteSource g φ (uIoo a b) J)
    (hg : ContinuousOn g (Prod.fst ⁻¹' uIoo a b))
    (hv : ContinuousOn v.1 (Prod.fst ⁻¹' uIoo a b))
    (hw : ContinuousOn v.2 (Prod.fst ⁻¹' uIoo a b)) :
    sourcePair g J v = ∫ t in min a b..max a b, sourcePairAt g J v t := by
  let I := uIoo a b
  let D := (Prod.fst : ScalarModel.Four → ℝ) ⁻¹' I
  let f (p : ScalarModel.Four) := (contract (J.1 p) (v.1 p) + J.2 p * v.2 p) * massElement (g p)
  have hD : IsOpen D := isOpen_Ioo.preimage continuous_fst
  have hk : IsCompact (locus J) := hJ.1.1.union hJ.2.1
  have hz (p : ScalarModel.Four) (hp : p ∉ locus J) : f p = 0 := by
    obtain ⟨h₁,h₂⟩ := source_off_locus hp
    simp [f,h₁,h₂,contract]
  have hcont : ContinuousOn f D := by
    have hj : Continuous J.1 := (hJ.1.2.1 1).continuous
    have hs : Continuous J.2 := (hJ.2.2.1 1).continuous
    have hc : ContinuousOn (fun p => contract (J.1 p) (v.1 p)) D := by
      unfold contract
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((hj.matrix_elem i j).continuousOn.mul ((continuous_id.matrix_elem i j).comp_continuousOn hv))
    have hdet : ContinuousOn (fun p => (g p).det) D :=
      (Continuous.matrix_det continuous_id).comp_continuousOn hg
    exact (hc.add (hs.continuousOn.mul hw)).mul (Real.continuous_sqrt.comp_continuousOn hdet.neg)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ D
    · exact (hcont p hp).continuousAt (hD.mem_nhds hp)
    · have hpK : p ∈ (locus J)ᶜ := fun h => hp (hJ.2.2.2.1 (mem_image_of_mem Prod.fst h))
      have hN : ∀ᶠ q in 𝓝 p, q ∉ locus J := hk.isClosed.isOpen_compl.mem_nhds hpK
      exact continuousAt_const.congr (hN.mono (fun q hq => (hz q hq).symm))
  have hint : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hk hz)
  have hprod : Integrable f ((volume : Measure ℝ).prod (volume : Measure Space3)) := by
    rw [← Measure.volume_eq_prod]
    exact hint
  have hsupport : Function.support (sourcePairAt g J v) ⊆ Ioc (min a b) (max a b) := by
    intro t ht
    have htI : t ∈ I := by
      by_contra ht'
      exact ht (integral_eq_zero_of_ae (.of_forall fun r => hz (t,r) (fun h =>
        ht' (hJ.2.2.2.1 (mem_image_of_mem Prod.fst h)))))
    exact ⟨htI.1,htI.2.le⟩
  have hpair : sourcePair g J v = ∫ t, sourcePairAt g J v t := by
    unfold sourcePair sourcePairAt
    change (∫ p, f p) = ∫ t, ∫ r, f (t,r)
    rw [Measure.volume_eq_prod]
    exact integral_prod f hprod
  rw [hpair]
  exact (intervalIntegral.integral_eq_integral_of_support_subset hsupport).symm

/-- Once the restored homogeneous variation agrees with the transported
slice pairings, the compact Ward source gives the incoming symplectic
pairing after the gauge correction on the actual signed wait. -/
theorem actualWait_restored_pairing_of_slices {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J v : Source} {X : ScalarModel.Four → ScalarModel.Four}
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hv : ContinuousOn v.1 (Prod.fst ⁻¹' interior d i))
    (hw : ContinuousOn v.2 (Prod.fst ⁻¹' interior d i))
    (hX : ContDiffOn ℝ 1 X (Prod.fst ⁻¹' interior d i))
    (R : ℝ → ScalarModel.Tangent) {K : ℝ} {u : Amp} (hu : Amplitude u) {f : ℝ → Amp}
    (hR : ∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t))
    (hstrong : ∀ a, Amplitude a →
      ContinuousOn (fun t => ampLp ((R t).inverse a)) (uIcc 0 (waitTime d i)))
    (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (f t)))
    (hzero : ∀ t ∉ Prod.fst '' locus J, f t = 0)
    (hSlice : ∀ t ∈ interior d i, sourcePairAt (Canonical.waitMetric e d i) J v t =
      2 * c.hbar * (pairAmp ((R t).direct u) (f t)).im) :
    sourcePair (Canonical.waitMetric e d i) J
      (Null.movePoints (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) v X) =
      sourceSymplectic c (ampLp u)
        (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (f t))) := by
  rw [actualWait_completeSource_movePoints hd hi hJ hv hw hX]
  have hg := (actualWait_metric_regularity (e := e) hd hi).1.continuousOn
  rw [sourcePair_eq_future_integral hJ hg hv hw]
  obtain ⟨_,_,_,_,hPair⟩ := compactSlice_transport_pairing (c := c) hJ R hR hstrong hf hc hzero
  rw [← (hPair u hu).2]
  apply intervalIntegral.integral_congr
  intro t ht
  by_cases hd' : t ∈ interior d i
  · exact hSlice t hd'
  · have hj (r : Space3) : (t,r) ∉ locus J := fun h =>
      hd' (hJ.2.2.2.1 (mem_image_of_mem Prod.fst h))
    have hz : sourcePairAt (Canonical.waitMetric e d i) J v t = 0 := by
      apply integral_eq_zero_of_ae
      apply Eventually.of_forall
      intro r
      obtain ⟨h₁,h₂⟩ := source_off_locus (hj r)
      simp [h₁,h₂,contract]
    change sourcePairAt (Canonical.waitMetric e d i) J v t =
      2 * c.hbar * (pairAmp ((R t).direct u) (f t)).im
    rw [hz, hzero t fun h => hd' (hJ.2.2.2.1 h)]
    simp [pairAmp]

end QG.Scalar.Fields
