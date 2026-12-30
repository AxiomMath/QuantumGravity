import QG.Scalar.Fields.Peierls.WaitRestoredAmplitude
import QG.Scalar.Fields.Peierls.WaitRestoredTensorSlots

/-! Strong spatial chart reconstruction on the exact causal slice. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 2500000 in
/-- At every interior date the exact restored causal slice has its
strong conformal and longitudinal representatives on the same physical
amplitude. Supplied lapse and shift slots are carried unchanged. -/
theorem EinsteinFlow.wait_causalDifference_restored_spatialAuxiliary {c : Constants}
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
                ∀ (lapse : ScalarCompletion 2) (shift : VectorField 2), ∃ w : Auxiliary 2,
                  w.2 = (lapse,shift) ∧
                  (∀ x, candidateRayMetricRate c v w x = (Z t x).metric) ∧
                  (∀ x, candidateRayMomentumRate c v w x = (Z t x).momentum) ∧
                  (∀ x, (Z t x).phi = position v sc x) ∧ (∀ x, (Z t x).pi = velocity v sc x) := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_amplitude F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hsmall ht d i hd hi I g φ J hJ
  obtain ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,hAmp⟩ :=
    hSolve e (he.trans (min_le_left ..)) hf hl hsmall ht hd hi J hJ
  refine ⟨ret,adv,hrg,hag,hrc,hac,u,hu,hOrbit,hHom,?_⟩
  intro t ht
  obtain ⟨hL,v,a,Y,hv,hvA,hQ,hP⟩ := hAmp t ht
  refine ⟨hL,v,a,Y,hv,hvA,hQ,hP,?_⟩
  intro lapse shift
  have hBounds := hRate e (he.trans (min_le_right ..)) hl hd hi ht
  have hDet : ∃ ε > 0, ∀ x, ε ≤ (spatialMetric c (Canonical.segment e d i t)
      (e.lift (Canonical.segment e d i t)) x).det := by
    simpa only [Energy.metric_data] using hBounds.determinant
  have hAll (n : ℕ) := wait_causalDifferenceRestored_orderedJets F.base e
    (he.trans ((min_le_left ..).trans hrB)) hl hd hi hrg hag hrc hac hOrbit ht hDet n
  let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
  let Z (x : Space3) := boundaryLegendreDirection c g φ W (t,x)
  have hJ (n : ℕ) : CanonicalDirectionJets Z n := by
    obtain ⟨hm,hp,hs,hπ⟩ := hAll n
    exact ⟨hm,hp,hs,hπ⟩
  have hSym (z : Space3) : (Z z).momentum.IsSymm :=
    (wait_restoredLegendreDirection_symm e hd hi hrg hag u ht z).2
  have hAmp₀ : Amplitude v := by
    have he : xWeight 0 v = v := by
      funext k
      simp only [xWeight,weightedAmp,pow_zero,one_smul]
    simpa only [X,he] using hv 0
  exact canonicalDirection_spatialAuxiliary hL (hJ 2) hSym
    (canonicalDirection_momentumTrace_zero hL (hJ 1) hAmp₀ Y hP) hv a Y hQ hP lapse shift

end QG.Scalar.Fields
