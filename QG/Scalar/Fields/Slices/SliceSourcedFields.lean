import QG.Scalar.Fields.Slices.SliceRestoredChartPairing
import QG.Scalar.Fields.Slices.SliceReducedSolutions

/-! Reconstruction and pairing of the two signed responses on one canonical wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

/-- Restore the instantaneous auxiliary correction in the metric and scalar
obtained from the free response. The coefficients are those of the background. -/
def stationarySourcedSliceFields {c : Constants} (B : StationaryEnergy c)
    (y v : ℝ → Amp) (a : ℝ → Auxiliary 2) : Source :=
  let base := fun t => (coordinates 2 (y t), B.w (coordinates 2 (y t)))
  let V := fun t => stationarySliceChartDirection B (y t) (v t) + ((0,a t) : FieldInput)
  (fun p => sliceChartMetricTangent c (base p.1) (V p.1) p.2,
   fun p => sliceChartScalarTangent (V p.1) p.2)

/-- Continuity in strong slice coordinates is enough for the reconstructed
metric and scalar to define the actual spacetime source pair. -/
theorem stationarySourcedSliceFields_continuousOn {c : Constants} (B : StationaryEnergy c)
    {y v : ℝ → Amp} {a : ℝ → Auxiliary 2} {I : Set ℝ}
    (hy : ∀ t ∈ I, inBall B.radius (y t))
    (hY : ContinuousOn (coordinates 2 ∘ y) I)
    (hV : ContinuousOn (coordinates 2 ∘ v) I) (ha : ContinuousOn a I) :
    ContinuousOn (stationarySourcedSliceFields B y v a).1 (Prod.fst ⁻¹' I) ∧
      ContinuousOn (stationarySourcedSliceFields B y v a).2 (Prod.fst ⁻¹' I) := by
  let D := (Prod.fst : ScalarModel.Four → ℝ) ⁻¹' I
  let q := coordinates 2 ∘ y
  let w := coordinates 2 ∘ v
  have hB : ∀ t ∈ I, q t ∈ Metric.ball 0 B.radius :=
    fun t ht => reading_coordinates_ball B (hy t ht)
  have hW : ContinuousOn B.w (Metric.ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).continuousAt.continuousWithinAt
  have hDW : ContinuousOn (fderiv ℝ B.w) (Metric.ball 0 B.radius) := by
    intro z hz
    exact (((B.graph_analytic z hz).contDiffAt : ContDiffAt ℝ 1 B.w z).fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  let P (t : ℝ) : FieldInput := (q t, B.w (q t))
  let V (t : ℝ) : FieldInput := (w t, fderiv ℝ B.w (q t) (w t) + a t)
  have hP : ContinuousOn P I := hY.prodMk (hW.comp hY hB)
  have hU : ContinuousOn V I := hV.prodMk (((hDW.comp hY hB).clm_apply hV).add ha)
  have hP' : ContinuousOn (fun p : ScalarModel.Four => P p.1) D :=
    hP.comp continuous_fst.continuousOn (fun _ hp => hp)
  have hU' : ContinuousOn (fun p : ScalarModel.Four => V p.1) D :=
    hU.comp continuous_fst.continuousOn (fun _ hp => hp)
  have he (t : ℝ) : stationarySliceChartDirection B (y t) (v t) + ((0,a t) : FieldInput) = V t := by
    apply Prod.ext
    · simp [stationarySliceChartDirection, V, w]
    · rfl
  refine ⟨?_, ?_⟩
  · apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    have hA := ((assembledSlice_contDiff c i j).fderiv_right (m := 0) (by simp)).continuous
    have hF := (hA.comp_continuousOn hP').clm_apply hU'
    simpa only [stationarySourcedSliceFields, he, sliceChartMetricTangent, Matrix.of_apply, P, q, Function.comp_def] using
      (continuous_eval.comp_continuousOn (hF.prodMk continuous_snd.continuousOn))
  · have hF := strongReadingScalar.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hU')
    simpa only [stationarySourcedSliceFields, he, sliceChartScalarTangent, Function.comp_def] using
      (continuous_eval.comp_continuousOn (hF.prodMk continuous_snd.continuousOn))

private theorem stationarySliceChartDirection_sub {c : Constants} (B : StationaryEnergy c)
    (y : Amp) {v w : Amp} (hv : SmoothEnergy v) (hw : SmoothEnergy w) :
    stationarySliceChartDirection B y (v - w) =
      stationarySliceChartDirection B y v - stationarySliceChartDirection B y w := by
  simp only [stationarySliceChartDirection, coordinates_sub (hv 2) (hw 2), map_sub]
  rfl

/-- The same correction is used at either endpoint. In the difference the
metric and scalar are exactly the homogeneous reconstructed slice fields. -/
theorem stationarySourcedSliceFields_sub {c : Constants} (B : StationaryEnergy c)
    (y v w : ℝ → Amp) (a : ℝ → Auxiliary 2) (p : ScalarModel.Four)
    (hv : SmoothEnergy (v p.1)) (hw : SmoothEnergy (w p.1)) :
    let P : FieldInput := (coordinates 2 (y p.1), B.w (coordinates 2 (y p.1)))
    let V := stationarySliceChartDirection B (y p.1) (v p.1 - w p.1)
    ((stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y w a).1 p,
      (stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y w a).2 p) =
      (sliceChartMetricTangent c P V p.2, sliceChartScalarTangent V p.2) := by
  dsimp only
  rw [stationarySliceChartDirection_sub B _ hv hw]
  apply Prod.ext
  · ext i j
    simp only [stationarySourcedSliceFields, Prod.fst_sub, Pi.sub_apply,
      sliceChartMetricTangent, Matrix.sub_apply, Matrix.of_apply, map_sub, map_add,
      BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply]
    abel
  · simp only [stationarySourcedSliceFields, Prod.snd_sub, Pi.sub_apply,
      sliceChartScalarTangent, Prod.fst_add, Prod.fst_sub, map_sub, map_add,
      BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply]
    abel

/-- On the actual wait, the source pair against the reconstructed difference
is the pairing with the physical difference in the very same slice dual. -/
theorem actualWait_sourcedSliceFields_sub_pair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) {f : ℝ → Amp} (hf : Canonical.SliceDual e d i J f)
    (v w : ℝ → Amp) (a : ℝ → Auxiliary 2) {t : ℝ} (ht : t ∈ interior d i)
    (hv : SmoothEnergy (v t)) (hw : SmoothEnergy (w t)) :
    let y := Canonical.segment e d i
    sourcePairAt (Canonical.waitMetric e d i) J
      (stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y w a) t =
      2 * c.hbar * (pairAmp (toAmp c (v t - w t)) (f t)).im := by
  dsimp only
  let y := Canonical.segment e d i
  let P : FieldInput := (coordinates 2 (y t), B.w (coordinates 2 (y t)))
  let V := stationarySliceChartDirection B (y t) (v t - w t)
  let u : Source := (fun p => sliceChartMetricTangent c P V p.2,
    fun p => sliceChartScalarTangent V p.2)
  calc
    _ = sourcePairAt (Canonical.waitMetric e d i) J u t := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro r
      have he := stationarySourcedSliceFields_sub B y v w a (t,r) hv hw
      change (contract (J.1 (t,r))
          ((stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y w a).1 (t,r)) +
          J.2 (t,r) * (stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y w a).2 (t,r)) * _ =
        (contract (J.1 (t,r)) (sliceChartMetricTangent c P V r) +
          J.2 (t,r) * sliceChartScalarTangent V r) * _
      have hm := congrArg Prod.fst he
      have hs := congrArg Prod.snd he
      dsimp only at hm hs
      rw [hm, hs]
    _ = _ := actualWait_slicePair_of_chart_tangent e B hr hmatch hd hi hfields hcoords hJ hf ht
      (fun m => x_sub (hv m) (hw m))


private theorem sourced_toAmp_sub (c : Constants) (v w : Amp) :
    toAmp c (v - w) = toAmp c v - toAmp c w := by
  funext k
  exact smul_sub _ _ _

/-- The spacetime source pair of the reconstructed endpoint difference equals
its symplectic pairing at the opening of the very same canonical evolution.
The primitive and propagation hypotheses are supplied by
`EinsteinFlow.compactSlice_reduced_solutions`. The second compact source is
read with its own weighted slice dual against this fixed evolution. -/
theorem actualWait_sourcedFields_future_pair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) {f j : ℝ → Amp} (hj : Canonical.SliceDual e d i J j)
    (hjAmp : ∀ t, Amplitude (j t)) (hjCont : Continuous (fun t => ampLp (j t)))
    (hjZero : ∀ t ∉ Prod.fst '' locus J, j t = 0)
    (R : ℝ → Tangent) {M : ℝ}
    (hR : ∀ t ∈ uIcc 0 (waitTime d i), TangentBound M (R t))
    (hRCont : ∀ b, Amplitude b →
      ContinuousOn (fun t => ampLp ((R t).inverse b)) (uIcc 0 (waitTime d i)))
    (b b' v v' : ℝ → Amp) (a : ℝ → Auxiliary 2) (ha : ContinuousOn a (interior d i))
    (hV : ContinuousOn (coordinates 2 ∘ v) (interior d i))
    (hV' : ContinuousOn (coordinates 2 ∘ v') (interior d i))
    (hb : ∀ t ∈ uIcc 0 (waitTime d i), AmpCore c (b t) ∧ AmpCore c (b' t))
    (hv : ∀ t ∈ uIcc 0 (waitTime d i), AmpCore c (v t) ∧ AmpCore c (v' t))
    (htransport : ∀ t ∈ uIcc 0 (waitTime d i),
      ampLp (toAmp c (v t)) = ampLp ((R t).direct (toAmp c (b t))) ∧
      ampLp (toAmp c (v' t)) = ampLp ((R t).direct (toAmp c (b' t))))
    (hprim : ∀ t ∈ uIcc 0 (waitTime d i),
      ampLp (toAmp c (b t)) - ampLp (toAmp c (b' t)) =
        ∫ s in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R s).inverse (f s))) :
    let y := Canonical.segment e d i
    sourcePair (Canonical.waitMetric e d i) J
      (stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y v' a) =
      sourceSymplectic c
        (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (f t)))
        (∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (j t))) := by
  dsimp only
  let y := Canonical.segment e d i
  let I := uIcc 0 (waitTime d i)
  let V := stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y v' a
  let u := toAmp c (b 0) - toAmp c (b' 0)
  have h0 : (0 : ℝ) ∈ I := left_mem_uIcc
  have hu := amplitude_sub (hb 0 h0).1.2 (hb 0 h0).2.2
  have hbg (t : ℝ) (ht : t ∈ interior d i) : inBall B.radius (y t) := by
    have H := segment_branch e hd hi ht
    exact ⟨H.ball.1,H.ball.2.trans_le hr⟩
  have hVc := stationarySourcedSliceFields_continuousOn B hbg (hcoords 2).continuousOn hV ha
  have hVc' := stationarySourcedSliceFields_continuousOn B hbg (hcoords 2).continuousOn hV' ha
  have hg := (actualWait_metric_regularity (e := e) hd hi).1.continuousOn
  rw [show stationarySourcedSliceFields B y v a - stationarySourcedSliceFields B y v' a = V from rfl,
    sourcePair_eq_future_integral hJ hg (hVc.1.sub hVc'.1) (hVc.2.sub hVc'.2)]
  obtain ⟨_,_,_,_,hPair⟩ := compactSlice_transport_pairing (c := c) hJ R hR hRCont hjAmp hjCont hjZero
  have hU : ampLp u = ∫ s in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R s).inverse (f s)) := by
    rw [show ampLp u = ampLp (toAmp c (b 0)) - ampLp (toAmp c (b' 0)) from
      ampLp_sub (hb 0 h0).1.2 (hb 0 h0).2.2]
    exact hprim 0 h0
  rw [← hU, ← (hPair u hu).2]
  apply intervalIntegral.integral_congr
  intro t ht
  by_cases hti : t ∈ interior d i
  · have htI : t ∈ I := uIoo_subset_uIcc_self hti
    have hvAmp : Amplitude (toAmp c (v t - v' t)) := by
      rw [sourced_toAmp_sub]
      exact amplitude_sub (hv t htI).1.2 (hv t htI).2.2
    let q := toAmp c (b t) - toAmp c (b' t)
    have hq : Amplitude q := amplitude_sub (hb t htI).1.2 (hb t htI).2.2
    have hqLp : ampLp q = ampLp u := by
      rw [show ampLp q = ampLp (toAmp c (b t)) - ampLp (toAmp c (b' t)) from
        ampLp_sub (hb t htI).1.2 (hb t htI).2.2, hprim t htI, hU]
    have hqu : q =ᵐ[volume] u := (frameRep_ampLp hq).symm.trans (hqLp ▸ frameRep_ampLp hu)
    have hA := (R t).continuous.1
    have hEq : ampLp (toAmp c (v t - v' t)) = ampLp ((R t).direct q) := by
      rw [sourced_toAmp_sub, ampLp_sub (hv t htI).1.2 (hv t htI).2.2,
        (htransport t htI).1, (htransport t htI).2,
        ← ampLp_sub (mapValid hA (hb t htI).1.2) (mapValid hA (hb t htI).2.2)]
      exact ampLp_congr (amplitude_sub (mapValid hA (hb t htI).1.2) (mapValid hA (hb t htI).2.2))
        (mapValid hA hq) (mapSub hA (hb t htI).1.2 (hb t htI).2.2).symm
    have hEq' : toAmp c (v t - v' t) =ᵐ[volume] (R t).direct q :=
      (frameRep_ampLp hvAmp).symm.trans (hEq ▸ frameRep_ampLp (mapValid hA hq))
    rw [actualWait_sourcedSliceFields_sub_pair e B hr hmatch hd hi hfields hcoords hJ hj v v' a
      hti (hv t htI).1.1 (hv t htI).2.1,
      realFrame_pair_congr (hEq'.trans (boundedReal_congr hA hq hu hqu)) EventuallyEq.rfl]
  · have hzero (r : Space3) : (t,r) ∉ locus J :=
      fun h => hti (hJ.2.2.2.1 (mem_image_of_mem Prod.fst h))
    have hz : sourcePairAt (Canonical.waitMetric e d i) J V t = 0 := by
      apply integral_eq_zero_of_ae
      apply Eventually.of_forall
      intro r
      obtain ⟨h₁,h₂⟩ := source_off_locus (hzero r)
      simp [h₁,h₂,contract]
    change sourcePairAt (Canonical.waitMetric e d i) J V t =
      2 * c.hbar * (pairAmp ((R t).direct u) (j t)).im
    rw [hz, hjZero t (fun h => hti (hJ.2.2.2.1 h))]
    simp [pairAmp]

end QG.Scalar.Fields
