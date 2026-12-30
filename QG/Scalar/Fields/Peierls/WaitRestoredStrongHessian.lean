import QG.Scalar.Fields.Peierls.WaitRestoredCompactADM
import QG.Scalar.Fields.Peierls.WaitCompactAuxiliaryHessian

/-! The actual restored Green chart lies in the homogeneous auxiliary Hessian kernel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048

/-- On a source-independent entrance ball, the same signed Green
solutions and the same screened chart representatives satisfy the
homogeneous strong auxiliary Hessian equation on each interior date. -/
theorem EinsteinFlow.wait_causalDifference_restored_strongHessian {c : Constants}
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
        let H := waitSpatialMetric e d i
        let N := waitLapse e d i
        let V := fun k q => waitShift e d i q k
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
                (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ) (w : Auxiliary 2),
                SmoothEnergy v ∧ Amplitude (toAmp c v) ∧
                canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
                canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                  (boundaryMomentumSpectrum v) Y ∧
                (∀ r, candidateRayMetricRate c v w r = (Z t r).metric) ∧
                (∀ r, candidateRayMomentumRate c v w r = (Z t r).momentum) ∧
                (∀ r, (Z t r).phi = position v sc r) ∧ (∀ r, (Z t r).pi = velocity v sc r) ∧
                (∀ r, (realizeAux w).2.1 r = boundaryLapseVariation N V W.1 (t,r)) ∧
                (∀ j r, (realizeAux w).2.2 j r = boundaryShiftVariation H V W.1 j (t,r)) ∧
                (∀ f ∈ auxFields (realizeAux w), ContDiff ℝ ∞ f) ∧
                (∀ j r, (realizeAux w).1.2 j r = inverseReal (Y j) r) ∧
                ∀ U : Auxiliary 2, fderiv ℝ (fderiv ℝ F.base.A)
                  (coordinates 2 (y t), F.base.w (coordinates 2 (y t))) (coordinates 2 v,w) (0,U) = 0 := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_smoothChart F
  obtain ⟨δ,hδ,hCompact⟩ := wait_restored_compactADM_of_chart c
  obtain ⟨K,hK,hQuad⟩ := F.base.graph_quadratic
  let R := min r (min (1/K) (δ/2))
  have hRr : R ≤ r := min_le_left ..
  have hRB := hRr.trans hrB
  have hRK : R ≤ 1/K := (min_le_right ..).trans (min_le_left ..)
  have hRδ : R ≤ δ/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨R,lt_min hr (lt_min (one_div_pos.mpr hK) (half_pos hδ)),hRB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hSmall hTime d i hd hi I g φ y H N V J hJ
  obtain ⟨ret,adv,hret,hadv,hrCarrier,haCarrier,u,hu,hOrbit,hHom,hChart⟩ :=
    hSolve e (he.trans hRr) hf hl hSmall hTime hd hi J hJ
  let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
  let Z (t : ℝ) (r : Space3) := boundaryLegendreDirection c g φ W (t,r)
  let A (t : ℝ) := F.base.w (coordinates 2 (y t))
  have hPick (t : ℝ) : ∃ (v : Amp) (w : Auxiliary 2), ∀ ht : t ∈ I,
      ∃ (hZ : CanonicalDirectionL2 (Z t)) (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
        SmoothEnergy v ∧ Amplitude (toAmp c v) ∧
        canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
        canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y ∧
        (∀ r, candidateRayMetricRate c v w r = (Z t r).metric) ∧
        (∀ r, candidateRayMomentumRate c v w r = (Z t r).momentum) ∧
        (∀ r, (Z t r).phi = position v sc r) ∧ (∀ r, (Z t r).pi = velocity v sc r) ∧
        (∀ r, (realizeAux w).2.1 r = boundaryLapseVariation N V W.1 (t,r)) ∧
        (∀ j r, (realizeAux w).2.2 j r = boundaryShiftVariation H V W.1 j (t,r)) ∧
        (∀ f ∈ auxFields (realizeAux w), ContDiff ℝ ∞ f) ∧
        ∀ j r, (realizeAux w).1.2 j r = inverseReal (Y j) r := by
    by_cases ht : t ∈ I
    · obtain ⟨hZ,v,a,Y,w,h⟩ := hChart t ht
      exact ⟨v,w,fun _ => ⟨hZ,a,Y,h⟩⟩
    · exact ⟨0,0,fun h => (ht h).elim⟩
  choose v w hw using hPick
  have hCan (t : ℝ) (ht : t ∈ I) :
      SmoothEnergy (v t) ∧
      (∀ r, candidateRayMetricRate c (v t) (w t) r = (Z t r).metric) ∧
      (∀ r, candidateRayMomentumRate c (v t) (w t) r = (Z t r).momentum) ∧
      (∀ r, (Z t r).phi = position (v t) sc r) ∧
      (∀ r, (Z t r).pi = velocity (v t) sc r) ∧
      (∀ r, (realizeAux (w t)).2.1 r = boundaryLapseVariation N V W.1 (t,r)) ∧
      (∀ j r, (realizeAux (w t)).2.2 j r = boundaryShiftVariation H V W.1 j (t,r)) ∧
      (∀ f ∈ auxFields (realizeAux (w t)), ContDiff ℝ ∞ f) := by
    obtain ⟨_,_,_,hv,_,_,_,hH,hP,hφ,hπ,hN,hV,hw,_⟩ := hw t ht
    exact ⟨hv,hH,hP,hφ,hπ,hN,hV,hw⟩
  have hA (t : ℝ) : e.lift (y t) = realizeAux (A t) := congrFun hl (y t)
  have hCompactSlice := hCompact e hd hi hret hadv hOrbit A w v (fun t _ => hA t) hCan hHom
  refine ⟨ret,adv,hret,hadv,hrCarrier,haCarrier,u,hu,hOrbit,hHom,fun t ht => ?_⟩
  obtain ⟨hZ,a,Y,hv,hvA,hQ,hP,hWq,hWp,hφ,hπ,hN,hV,hwSmooth,hY⟩ := hw t ht
  have hBr := segment_branch e hd hi ht
  have hBall : inBall R (y t) := ⟨hBr.ball.1,hBr.ball.2.trans_le he⟩
  have hq : ‖coordinates 2 (y t)‖ < R := (coordinates_norm_le_xNorm hBall.1).trans_lt hBall.2
  have hQB : coordinates 2 (y t) ∈ Metric.ball 0 F.base.radius := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hq.trans_le hRB
  have hKq : K * ‖coordinates 2 (y t)‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hq.le.trans hRK)
  have ha : ‖A t‖ ≤ ‖coordinates 2 (y t)‖ :=
    (hQuad _ hQB).trans (by nlinarith [norm_nonneg (coordinates 2 (y t))])
  have htSize : xNorm 2 (y t) + ‖A t‖ < δ := by
    have h := add_lt_add hBall.2 (ha.trans_lt hq)
    linarith
  have hBase : inBall F.base.radius (y t) := ⟨hBall.1,hBall.2.trans_le hRB⟩
  refine ⟨hZ,v t,a,Y,w t,hv,hvA,hQ,hP,hWq,hWp,hφ,hπ,hN,hV,hwSmooth,hY,?_⟩
  apply stationarySlice_auxiliary_hessian_of_compact_homogeneous F.base hBase hBr.smooth hv (w t)
    (fun f hf => contDiff_infty.mp (hwSmooth f hf)) t
  intro b hb
  exact ⟨_,_,_,hCompactSlice t ht htSize b hb⟩

end QG.Scalar.Fields
