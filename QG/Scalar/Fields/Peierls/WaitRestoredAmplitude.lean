import QG.Scalar.Fields.Peierls.WaitCanonicalAmplitude
import QG.Scalar.Fields.Peierls.WaitGaugeRestoredSpectrum
import QG.Scalar.Fields.Peierls.WaitRestoredScalarSpectrum
import QG.Scalar.Fields.Peierls.WaitRestoredSymmetry
import QG.Scalar.Fields.Peierls.WaitRestoredOrderedJets

/-! The physical amplitude of the actual on-shell restored causal slice. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open QG.Geometry (traceFree)

set_option maxHeartbeats 2500000 in
/-- On a source-independent entrance ball, the restored causal solution has
screened physical amplitudes at every signed interior date. Their angular
spectra reproduce the full spatial Legendre data with the conformal and
longitudinal terms of the boundary chart. -/
theorem EinsteinFlow.wait_causalDifference_restored_boundarySpectra {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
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
                (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
                SmoothEnergy v ∧ Amplitude (toAmp c v) ∧
                canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
                canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                  (boundaryMomentumSpectrum v) Y ∧
                (∀ b, MemLp (fun k => ‖k‖⁻¹ • canonicalMomentumFourier hZ k b) 2 volume) ∧
                (∀ j k, ContDiff ℝ 1 (fun x => (Z t x).metric j k)) ∧
                (∀ x, (Z t x).momentum.trace = 0) ∧
                (∀ j x, ∑ k, partialD (fun z => traceFree (Z t z).metric j k) k x = 0) := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_momentumSpectrum F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hsmall ht d i hd hi I g φ J hJ
  obtain ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hTr,hDiv,hJets,hP,_⟩ :=
    hSolve e (he.trans (min_le_left ..)) hf hl hsmall ht hd hi J hJ
  refine ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,?_⟩
  intro t ht
  let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
  let Z (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
  obtain ⟨hM,hPJet,hφ,hπ⟩ := hJets t ht
  let hL : CanonicalDirectionL2 Z :=
    ⟨fun i j => (hM i j).value,fun i j => (hPJet i j).value,hφ.value,hπ.value⟩
  have hSym (x : Space3) : (Z x).metric.IsSymm ∧ (Z x).momentum.IsSymm :=
    wait_restoredLegendreDirection_symm e hd hi hrg hag u ht x
  have hBounds := hRate e (he.trans (min_le_right ..)) hl hd hi ht
  obtain ⟨hπ₀,hπInv,hπHalf⟩ := wait_restoredScalarMomentumSpectrum e hd hi hrg hag hrc hac hOrbit ht
    hBounds
  have hInv (b : Component) :
      MemLp (fun k => (Real.sqrt ‖k‖)⁻¹ • canonicalMomentumFourier hL k b) 2 volume := by
    rcases b with ⟨i,j⟩ | ⟨⟩
    · obtain ⟨hP₀,_,hHalf⟩ := hP t ht i j
      exact hHalf
    · exact hπHalf
  have hDet : ∃ ε > 0, ∀ x, ε ≤ (spatialMetric c (Canonical.segment e d i t)
      (e.lift (Canonical.segment e d i t)) x).det := by
    simpa only [Energy.metric_data] using hBounds.determinant
  have hAll (n : ℕ) : CanonicalDirectionJets Z n := by
    obtain ⟨hm,hp,hs,hπ⟩ := wait_causalDifferenceRestored_orderedJets F.base e
      (he.trans ((min_le_left ..).trans hrB)) hl hd hi hrg hag hrc hac hOrbit ht hDet n
    exact ⟨hm,hp,hs,hπ⟩
  obtain ⟨v,a,Y,_,hv,hq,hp,hSmooth⟩ := canonicalDirection_amplitude c hL (fun i j => (hM i j).lower (by decide))
    (hφ.lower (by decide)) (fun i j => (hPJet i j).lower (by decide)) hπ
    (fun x => (hSym x).1) (fun x => (hSym x).2) (hDiv t ht) (hTr t ht) hInv
  refine ⟨hL,v,a,Y,hSmooth hAll,hv,hq,hp,?_,fun i j => (hM i j).smooth 1,hTr t ht,hDiv t ht⟩
  intro b
  rcases b with ⟨i,j⟩ | ⟨⟩
  · obtain ⟨hP₀,hInv,_⟩ := hP t ht i j
    exact hInv
  · exact hπInv

/-- On a source-independent entrance ball, the restored causal solution has
screened physical amplitudes at every signed interior date. Their angular
spectra reproduce the full spatial Legendre data with the conformal and
longitudinal terms of the boundary chart. -/
theorem EinsteinFlow.wait_causalDifference_restored_amplitude {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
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
                (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
                SmoothEnergy v ∧ Amplitude (toAmp c v) ∧
                canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
                canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                  (boundaryMomentumSpectrum v) Y := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_boundarySpectra F
  refine ⟨r,hr,hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hsmall ht d i hd hi I g φ J hJ
  obtain ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hSpectra⟩ :=
    hSolve e he hf hl hsmall ht hd hi J hJ
  refine ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,?_⟩
  intro t ht
  obtain ⟨hZ,v,a,Y,hv,hvA,hq,hp,_⟩ := hSpectra t ht
  exact ⟨hZ,v,a,Y,hv,hvA,hq,hp⟩

end QG.Scalar.Fields
