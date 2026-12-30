import QG.Scalar.Fields.Peierls.WaitSmoothChartSlots

/-! Spatial smoothness of the strong auxiliary chart for the actual Green difference. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1700000

/-- The full restored chart on the source-independent entrance ball has
smooth representatives for all of its auxiliary slots at each signed
interior date. The longitudinal slot is the exact angular inverse on
the same Green witnesses and screened amplitude. -/
theorem EinsteinFlow.wait_causalDifference_restored_smoothChart {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let H := waitSpatialMetric e d i
        let N := waitLapse e d i
        let V := fun j p => waitShift e d i p j
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
              ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                (I ×ˢ univ) ∧
              let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
              let Z (t : ℝ) (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
              (∀ p : ScalarModel.Four, p.1 ∈ I → HasDerivAt
                (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
              ∀ t ∈ I, ∃ (hZ : CanonicalDirectionL2 (Z t)) (v : Amp)
                (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ) (w : Auxiliary 2),
                SmoothEnergy v ∧ Amplitude (toAmp c v) ∧
                canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
                canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                  (boundaryMomentumSpectrum v) Y ∧
                (∀ x, candidateRayMetricRate c v w x = (Z t x).metric) ∧
                (∀ x, candidateRayMomentumRate c v w x = (Z t x).momentum) ∧
                (∀ x, (Z t x).phi = position v sc x) ∧ (∀ x, (Z t x).pi = velocity v sc x) ∧
                (∀ x, (realizeAux w).2.1 x = boundaryLapseVariation N V W.1 (t,x)) ∧
                (∀ j x, (realizeAux w).2.2 j x = boundaryShiftVariation H V W.1 j (t,x)) ∧
                (∀ f ∈ auxFields (realizeAux w), ContDiff ℝ ∞ f) ∧
                ∀ j x, (realizeAux w).1.2 j x = inverseReal (Y j) x := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_fullChart F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hsmall htime d i hd hi I g φ H N V J hJ
  obtain ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hAmp⟩ :=
    hSolve e (he.trans (min_le_left ..)) hf hl hsmall htime hd hi J hJ
  refine ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,?_⟩
  intro t ht
  obtain ⟨hL,v,a,Y,w,hv,hvA,hQ,hP,hWq,hWp,hWφ,hWπ,hWn,hWv,hSn,hSv⟩ := hAmp t ht
  have hBounds := hRate e (he.trans (min_le_right ..)) hl hd hi ht
  have hDet : ∃ ε > 0, ∀ x, ε ≤ (spatialMetric c (Canonical.segment e d i t)
      (e.lift (Canonical.segment e d i t)) x).det := by
    simpa only [Energy.metric_data] using hBounds.determinant
  let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
  let Z (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
  have hJets (n : ℕ) : CanonicalDirectionJets Z n := by
    obtain ⟨hm,hp,hs,hπ⟩ := wait_causalDifferenceRestored_orderedJets F.base e
      (he.trans ((min_le_left ..).trans hrB)) hl hd hi hrg hag hrc hac hOrbit ht hDet n
    exact ⟨hm,hp,hs,hπ⟩
  obtain ⟨hY,hSY⟩ := canonicalDirection_chartLongitudinal hL hJets hv hP hWp
  have heU : (realizeAux w).1.1 = fun x => (Z x).metric 0 0 -
      c.kappa * position v (tt 0 0) x := by
    funext x
    have h := congrArg (fun A : Mat3 => A 0 0) (hWq x)
    have he : (realizeAux w).1.1 x * kr 0 0 + c.kappa * position v (tt 0 0) x =
        (Z x).metric 0 0 := h
    simp only [kr, ite_true, mul_one] at he
    linarith
  have hSU : ContDiff ℝ ∞ (realizeAux w).1.1 := by
    rw [heU]
    exact contDiff_infty.mpr fun n => ((hJets 0).metric 0 0).smooth n |>.sub
      (contDiff_const.mul (position_smooth_order hv (tt 0 0) n))
  refine ⟨hL,v,a,Y,w,hv,hvA,hQ,hP,hWq,hWp,hWφ,hWπ,hWn,hWv,?_,hY⟩
  intro f hf
  obtain ⟨⟨tag,entry⟩,rfl⟩ := mem_auxFields_iff.mp hf
  cases tag <;> cases entry
  · exact hSU
  · exact hSY _
  · exact hSn
  · exact hSv _

end QG.Scalar.Fields
