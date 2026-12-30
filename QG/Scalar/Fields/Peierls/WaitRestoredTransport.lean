import QG.Scalar.Fields.Peierls.WaitCausalLegendreConservation
import QG.Scalar.Fields.Peierls.WaitRestoredStationaryChart
import QG.Scalar.Fields.Peierls.WaitStationaryLabelBoundary
import QG.Scalar.Fields.Peierls.WaitLabelSourcePair
import QG.Scalar.Fields.Slices.SliceActualWeight

/-! Transport of the restored free Green amplitude on the entire signed wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof

set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048

/-- The restored Green difference has the stationary chart reading and
the inverse-transported free amplitude at every signed interior date.
The Bochner integral uses increasing time even on a negative wait. The
entrance radius and signed time bounds are chosen before the source, and
the same Green witnesses and restoration are used at every date. -/
theorem EinsteinFlow.wait_causalDifference_stationary_transport {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ δ > 0, δ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∃ K : ℝ, 1 ≤ K ∧
        ∀ {x : Realized c} (e : Canonical.Background x),
          e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift → e.small ≤ δ → e.time ≤ τ →
          ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
          let I := interior d i
          let g := Canonical.waitMetric e d i
          let φ := Canonical.waitScalar e d i
          let y := Canonical.segment e d i
          ∃ R : ℝ → Tangent,
            (∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t)) ∧
            (∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).inverse a))
              (uIcc 0 (waitTime d i))) ∧
            (∀ (S : History → Tangent), Canonical.Linearizes e S →
              ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
                (S (atDate d i t)).inverse f =ᵐ[volume]
                  (S (d.take i)).inverse ((R t).inverse f)) ∧
            ∀ J, CompleteSource g φ I J →
              ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
                WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
                ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
                  ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                    (I ×ˢ univ) ∧
                  let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
                  let Z (t : ℝ) (z : Space3) := boundaryLegendreDirection c g φ W (t,z)
                  (∀ p : Four, p.1 ∈ I → HasDerivAt
                    (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
                  ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧ (∀ t, Probe c (f t)) ∧
                    (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
                    (∀ t ∉ Prod.fst '' locus J, f t = 0) ∧
                    let J₀ := ∫ s in min 0 (waitTime d i)..max 0 (waitTime d i),
                      ampLp ((R s).inverse (f s))
                    J₀ ∈ screenSpace ∧
                    ∀ t ∈ I, ∃ (hZ : CanonicalDirectionL2 (Z t)) (v : Amp)
                      (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
                      AmpCore c v ∧
                      canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c
                        (boundaryPositionSpectrum v) a ∧
                      canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                        (boundaryMomentumSpectrum v) Y ∧
                      J₀ = -ampLp ((R t).inverse (toAmp c v)) ∧
                      let P : FieldInput := (coordinates 2 (y t), F.base.w (coordinates 2 (y t)))
                      let V := stationarySliceChartDirection F.base (y t) v
                      (∀ z : Space3, Z t z = candidateRayVelocity c v V.2 z ∧
                        W.1 (t,z) = sliceChartMetricTangent c P V z ∧
                        W.2 (t,z) = sliceChartScalarTangent V z) ∧
                      ∀ {Q : Source} {h : ℝ → Amp}, CompleteSource g φ I Q →
                        Canonical.SliceDual e d i Q h →
                        sourcePairAt g Q W t = 2 * c.hbar * (pairAmp (toAmp c v) (h t)).im := by
  obtain ⟨r,hr,hrB,ρ,hρ,_,hSolve⟩ := EinsteinFlow.wait_causalDifference_stationary_chart F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  obtain ⟨δ,hδ,hδF,τ,hτ,hτF,K,hK,hTransport⟩ := EinsteinFlow.wait_homogeneous_label_sourcePair F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,min ρ δ,lt_min hρ hδ,
    (min_le_right ..).trans hδF,τ,hτ,hτF,K,hK,?_⟩
  intro x e he hFlow hl hSmall hTime d i hd hi I g φ y
  have hrE : e.radius ≤ r := he.trans (min_le_left ..)
  have hsE : e.radius ≤ s := he.trans (min_le_right ..)
  have hBase : e.radius ≤ F.base.radius := hrE.trans hrB
  obtain ⟨R,hR,hStrong,hFactor,hLabel⟩ := hTransport e hFlow hl hBase
    (hSmall.trans (min_le_right ..)) hTime hd hi
  refine ⟨R,hR,hStrong,hFactor,?_⟩
  intro J hJ
  obtain ⟨ret,adv,hret,hadv,hrC,haC,u,hu,hOrbit,hHom,hChart⟩ :=
    hSolve e hrE hFlow hl (hSmall.trans (min_le_left ..)) (hTime.trans hτF) hd hi J hJ
  obtain ⟨f,hf,hProbe,hWeight,hSupport⟩ := EinsteinFlow.physicalSliceDual_weighted F e hBase hFlow hl
    (hSmall.trans ((min_le_right ..).trans hδF)) (hTime.trans hτF) hd hi hJ
  have hfA (t : ℝ) := (hProbe t).1
  have hfC := (ampLp_contDiff_of_probe_zero (fun t => (hProbe t).2 0) (hWeight 0)).continuous
  have hfTrans := (compactSlice_transport_pairing (c := c) hJ R hR hStrong hfA hfC hSupport).1
  refine ⟨ret,adv,hret,hadv,hrC,haC,u,hu,hOrbit,hHom,f,hf,hProbe,hWeight,hSupport,?_⟩
  intro J₀
  have hJ₀ : J₀ ∈ screenSpace := screenSpace_intervalIntegral hfTrans
    (fun t => ampLp_mem_screenSpace (mapValid (R t).continuous.2 (hfA t))) _ _
  refine ⟨hJ₀,?_⟩
  intro t ht
  obtain ⟨hZ,v,a,Y,hv,hQ,hP,hSlots,hPair⟩ := hChart t ht
  refine ⟨hZ,v,a,Y,hv,hQ,hP,?_,hSlots,hPair⟩
  have hBounds := hRate e hsE hl hd hi ht
  have hBoundary := wait_causalDifference_stationaryLabelBoundary F.base e hl hBase hd hi
    hret hadv hrC haC hOrbit ht hBounds hv hZ hQ hP (fun z => (hSlots z).1)
  have hInverse : Amplitude ((R t).inverse (toAmp c v)) := mapValid (R t).continuous.2 hv.2
  refine sourceSymplectic_eq_neg_of_dense c (screenSpace_subset_closure_labels c) hJ₀
    (ampLp_mem_screenSpace hInverse) ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨U,hSmooth,hEq,hDir,hSource⟩ := hLabel z
  obtain ⟨w,hw,hwR,hwSlots⟩ := hDir t ht
  have hFlux := wait_causalDifferenceLegendre_allSlices e hd hi hJ hret hadv hrC haC hSmooth hEq t ht
  rw [funext hwSlots, hBoundary w hw] at hFlux
  have hz := amplitude_valid c.quantum z
  have hAmp := ampLp_congr (mapValid (R t).continuous.1 hz) hw.2 hwR
  have hBack : sourceSymplectic c (ampLp ((R t).direct (amplitude c.hbar z))) (ampLp (toAmp c v)) =
      sourceSymplectic c (ampLp (amplitude c.hbar z)) (ampLp ((R t).inverse (toAmp c v))) := by
    rw [sourceSymplectic_apply,sourceSymplectic_apply,
      ampLp_inner (mapValid (R t).continuous.1 hz) hv.2,
      ampLp_inner hz hInverse,transportedSlice_pair (R t) hz hv.2]
  rw [hAmp] at hBack
  exact (hSource hJ hf hfA hfC hSupport).2.symm.trans (hFlux.trans (congrArg Neg.neg hBack))

end QG.Scalar.Fields
