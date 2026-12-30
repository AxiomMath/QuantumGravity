import QG.Scalar.Fields.Peierls.WaitRestoredMultiplierSlots

/-! All ADM slots of the exact on-shell restored causal variation. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1700000

/-- A single chart direction on the strong order-two auxiliary completion
realizes the metric, lapse, shift, tensor momentum and scalar canonical data
of the exact restored causal solution at every signed interior date. -/
theorem EinsteinFlow.wait_causalDifference_restored_fullChart {c : Constants}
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
                ContDiff ℝ ∞ (realizeAux w).2.1 ∧ ∀ j, ContDiff ℝ ∞ ((realizeAux w).2.2 j) := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_spatialAuxiliary F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hsmall ht d i hd hi I g φ H N V J hJ
  obtain ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hAmp⟩ :=
    hSolve e (he.trans (min_le_left ..)) hf hl hsmall ht hd hi J hJ
  refine ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,?_⟩
  intro t ht
  obtain ⟨hL,v,a,Y,hv,hvA,hQ,hP,hChart⟩ := hAmp t ht
  have hBounds := hRate e (he.trans (min_le_right ..)) hl hd hi ht
  have hDet : ∃ ε > 0, ∀ x, ε ≤ (H (t,x)).det := by
    simpa only [H, waitSpatialMetric, Energy.metric_data] using hBounds.determinant
  obtain ⟨b,hB₀,hBi,hS₀,hSi⟩ := wait_restored_multiplierSlots F.base e
    (he.trans ((min_le_left ..).trans hrB)) hl hd hi hrg hag hrc hac hu hOrbit ht hDet
  obtain ⟨w,hw,hWq,hWp,hWφ,hWπ⟩ := hChart b.2.1 b.2.2
  have hLapse : (realizeAux w).2.1 = (realizeAux b).2.1 := by
    change (fun x => scalarValue x w.2.1) = fun x => scalarValue x b.2.1
    rw [congrArg Prod.fst hw]
  have hShift (j : Axis) : (realizeAux w).2.2 j = (realizeAux b).2.2 j := by
    change (fun x => scalarValue x (vectorComponent j w.2.2)) =
      fun x => scalarValue x (vectorComponent j b.2.2)
    rw [congrArg Prod.snd hw]
  refine ⟨hL,v,a,Y,w,hv,hvA,hQ,hP,hWq,hWp,hWφ,hWπ,?_,?_,?_,?_⟩
  · rw [hLapse]
    exact hB₀
  · intro j
    rw [hShift j]
    exact hBi j
  · exact hLapse.symm ▸ hS₀
  · intro j
    exact (hShift j).symm ▸ hSi j

end QG.Scalar.Fields
