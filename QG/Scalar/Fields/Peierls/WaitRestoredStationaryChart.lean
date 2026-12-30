import QG.Scalar.Fields.Peierls.WaitRestoredStrongHessian
import QG.Scalar.Fields.Slices.SliceAuxiliaryUniqueness
import QG.Scalar.Fields.Slices.SliceSourcedSpacetime

/-! The signed restored Green difference is a tangent of the actual stationary chart. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open private assembled_slice_chart_value from QG.Scalar.Fields.Slices.SliceSourcedSpacetime
open private direction_ext from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048

private theorem wait_restored_reading_slots {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {t : ℝ} (ht : t ∈ interior d i) {W : Source}
    {a w : Auxiliary 2} {v : Amp} (hv : SmoothEnergy v)
    (ha : e.lift (Canonical.segment e d i t) = realizeAux a) :
    let y := Canonical.segment e d i t
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let h := waitSpatialMetric e d i
    let N := waitLapse e d i
    let V := fun j q => waitShift e d i q j
    let Z (r : Space3) := boundaryLegendreDirection c g φ W (t,r)
    (∀ r, (W.1 (t,r)).IsSymm) →
    (∀ r, candidateRayMetricRate c v w r = (Z r).metric) →
    (∀ r, candidateRayMomentumRate c v w r = (Z r).momentum) →
    (∀ r, (Z r).phi = position v sc r) →
    (∀ r, (Z r).pi = velocity v sc r) →
    (∀ r, (realizeAux w).2.1 r = boundaryLapseVariation N V W.1 (t,r)) →
    (∀ j r, (realizeAux w).2.2 j r = boundaryShiftVariation h V W.1 j (t,r)) →
    ∀ r : Space3, W.1 (t,r) = sliceChartMetricTangent c (coordinates 2 y,a) (coordinates 2 v,w) r ∧
      W.2 (t,r) = sliceChartScalarTangent (coordinates 2 v,w) r := by
  intro y g φ h N V Z hSym hM hP hφ hπ hN hV r
  have hy : SmoothEnergy y := (segment_branch e hd hi ht).smooth
  have hSlots := (wait_restored_chartRay_slots (W := W) (w := w) e hd hi ht hv ha
    hM hP hφ hπ hN hV).1
  have hPos := wait_ADM_positive e hd hi (p := (t,r)) ht
  let H (s : ℝ) := h (t,r) + s • boundarySpatialVariation W.1 (t,r)
  let L (s : ℝ) := N (t,r) + s * boundaryLapseVariation N V W.1 (t,r)
  let X (s : ℝ) (k : Axis) := V k (t,r) + s * boundaryShiftVariation h V W.1 k (t,r)
  let P (s : ℝ) : FieldInput := (coordinates 2 (y + s • v),a + s • w)
  have hRead (s : ℝ) (j k : Index) :
      assembledSlice c (P s) j k r = assemble (H s) (L s) (X s) j k := by
    have hy' : SmoothEnergy (y + s • v) := fun m => x_add (hy m) (x_smul s (hv m))
    obtain ⟨hm,hn,hs,_⟩ := hSlots s
    have hMetric : spatialMetric c (y + s • v) (realizeAux (a + s • w)) r = H s :=
      (congrFun hm r).symm
    have hLapse : 1 + (realizeAux (a + s • w)).2.1 r = L s := (congrFun hn r).symm
    have hShift : (fun j => (realizeAux (a + s • w)).2.2 j r) = X s :=
      funext fun j => (congrFun (hs j) r).symm
    change assembledSlice c (coordinates 2 (y + s • v),a + s • w) j k r = _
    rw [assembled_slice_chart_value c hy']
    change assemble (spatialMetric c (y + s • v) (realizeAux (a + s • w)) r)
      (1 + (realizeAux (a + s • w)).2.1 r) (fun j => (realizeAux (a + s • w)).2.2 j r) j k = _
    rw [hMetric,hLapse,hShift]
  refine ⟨?_,?_⟩
  · ext j k
    have hP0 : P 0 = (coordinates 2 y,a) := by simp [P]
    have hD := (sliceChartMetric_hasFDerivAt c (coordinates 2 y,a) r j k).comp_hasDerivAt_of_eq
      0 (candidateRay_coordinate_deriv (hy 2) (hv 2) a w) hP0.symm
    have hA := hasDerivAt_assemble_boundaryVariations (q := (t,r)) (h := h) (N := N)
      (V := V) hPos.1 hPos.2.1.ne' (hSym r) j k
    exact hA.unique (hD.congr_of_eventuallyEq (.of_forall fun s => (hRead s j k).symm))
  · change W.2 (t,r) = strongReadingScalar (coordinates 2 v) r
    exact (hφ r).trans (strongReadingScalar_eq hv r).symm

/-- The signed Green difference lies in the derivative of the stationary
graph on a single source-independent entrance ball. Its canonical data
and complete slice probes use the same free amplitude at each date. -/
theorem EinsteinFlow.wait_causalDifference_stationary_chart {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let y := Canonical.segment e d i
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
              ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                (I ×ˢ univ) ∧
              let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
              let Z (t : ℝ) (r : Space3) := boundaryLegendreDirection c g φ W (t,r)
              (∀ p : Four, p.1 ∈ I → HasDerivAt
                (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
              ∀ t ∈ I, ∃ (hZ : CanonicalDirectionL2 (Z t)) (v : Amp)
                (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
                AmpCore c v ∧
                canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
                canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                  (boundaryMomentumSpectrum v) Y ∧
                let P : FieldInput := (coordinates 2 (y t), F.base.w (coordinates 2 (y t)))
                let V := stationarySliceChartDirection F.base (y t) v
                (∀ r : Space3, Z t r = candidateRayVelocity c v V.2 r ∧
                  W.1 (t,r) = sliceChartMetricTangent c P V r ∧
                  W.2 (t,r) = sliceChartScalarTangent V r) ∧
                ∀ {K : Source} {f : ℝ → Amp}, CompleteSource g φ I K → Canonical.SliceDual e d i K f →
                  sourcePairAt g K W t = 2 * c.hbar * (pairAmp (toAmp c v) (f t)).im := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_strongHessian F
  obtain ⟨s,hs,_,hUnique⟩ := stationarySlice_chartDirection_eq_of_auxiliary F.base
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hSmall hTime d i hd hi I g φ y J hJ
  obtain ⟨δ,hδ,hsize,_,hI,hreg,_⟩ := e.regularOpening hd hi
  let y₀ := Canonical.restart e d i
  have hy₀ : SmoothEnergy y₀ := (hd ⟨i,hi⟩).1
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans (hSmall.trans hρF)⟩
  have hWindow : I ⊆ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) := by
    have h := (div_le_div_of_nonneg_right hTime hδ.1.le).trans (F.public_time hδ.1).le
    exact hI.trans (Ioo_subset_Ioo (neg_le_neg h) h)
  have hcoords (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ y) I := by
    change ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) I
    rw [show Canonical.segment e d i = F.flow y₀ from congrFun hf y₀]
    exact (F.smooth_time hy₀ hsize hδF m).mono hWindow
  obtain ⟨B,_,hDates,hB⟩ := hreg.smooth
  have hSub : I ×ˢ (univ : Set Space3) ⊆ B ×ˢ univ :=
    prod_mono (hI.trans (Ioo_subset_Icc_self.trans hDates)) subset_rfl
  have hfields : Canonical.RegularSlices.SmoothFields F.base.lift y I := by
    rw [← hl]
    exact ⟨fun j => (hB.position j).mono hSub,fun j => (hB.velocity j).mono hSub,
      hB.conformal.mono hSub,fun j => (hB.longitudinal j).mono hSub,
      hB.lapse.mono hSub,fun j => (hB.shift j).mono hSub⟩
  obtain ⟨ret,adv,hret,hadv,hrCarrier,haCarrier,u,hu,hOrbit,hHom,hChart⟩ :=
    hSolve e (he.trans (min_le_left ..)) hf hl hSmall hTime hd hi J hJ
  let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
  let Z (t : ℝ) (r : Space3) := boundaryLegendreDirection c g φ W (t,r)
  obtain ⟨_,_,hSym⟩ := wait_restoredVariation_smooth e hd hi hret hadv hOrbit
  refine ⟨ret,adv,hret,hadv,hrCarrier,haCarrier,u,hu,hOrbit,hHom,?_⟩
  intro t ht
  obtain ⟨hZ,v,a,Y,w,hv,hvA,hQ,hP,hM,hMom,hφ,hπ,hN,hShift,_,_,hAux⟩ := hChart t ht
  let A := F.base.w (coordinates 2 (y t))
  let V := stationarySliceChartDirection F.base (y t) v
  have hBr := segment_branch e hd hi ht
  have hBall : inBall s (y t) := ⟨hBr.ball.1, hBr.ball.2.trans_le (he.trans (min_le_right ..))⟩
  have hEq : ((coordinates 2 v,w) : FieldInput) = V := by
    simpa only [Prod.mk_zero_zero,add_zero] using hUnique hBall hBr.smooth hv
      0 0 (coordinates 2 v,w) rfl (fun b => by
        rw [show ((0 : Phase),(0 : Auxiliary 2)) = (0 : FieldInput) from rfl]
        simp) hAux
  have hw : w = V.2 := congrArg Prod.snd hEq
  have hLift : e.lift (y t) = realizeAux A := congrFun hl (y t)
  have hRead := wait_restored_reading_slots e hd hi ht (W := W) hv hLift
    (fun r => hSym (t,r) ⟨ht,mem_univ _⟩) hM hMom hφ hπ hN hShift
  refine ⟨hZ,v,a,Y,⟨hv,hvA⟩,hQ,hP,?_⟩
  intro P V'
  have hProbe (r : Space3) : W.1 (t,r) = sliceChartMetricTangent c P V r ∧
      W.2 (t,r) = sliceChartScalarTangent V r := by
    simpa only [hEq] using hRead r
  refine ⟨fun r => ⟨?_,hProbe r⟩,?_⟩
  · have hCan : Z t r = candidateRayVelocity c v w r :=
      direction_ext (hM r).symm (hMom r).symm (hφ r) (hπ r)
    exact hCan.trans (congrArg (fun w => candidateRayVelocity c v w r) hw)
  · intro K f hK hDual
    have hPair : sourcePairAt g K W t = sourcePairAt g K
        (fun q => sliceChartMetricTangent c P V q.2,fun q => sliceChartScalarTangent V q.2) t := by
      apply integral_congr_ae
      exact .of_forall fun r => by
        change (contract (K.1 (t,r)) (W.1 (t,r)) + K.2 (t,r) * W.2 (t,r)) * massElement (g (t,r)) =
          (contract (K.1 (t,r)) (sliceChartMetricTangent c P V r) +
            K.2 (t,r) * sliceChartScalarTangent V r) * massElement (g (t,r))
        rw [(hProbe r).1,(hProbe r).2]
    exact hPair.trans (actualWait_slicePair_of_chart_tangent e F.base
      ((he.trans (min_le_left ..)).trans hrB) hl hd hi hfields hcoords hK hDual ht hv)

end QG.Scalar.Fields
