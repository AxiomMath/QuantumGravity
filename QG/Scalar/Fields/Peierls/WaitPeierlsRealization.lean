import QG.Scalar.Fields.Peierls.WaitLabelBoundary
import QG.Scalar.Fields.Peierls.WaitPeierlsTransport
import QG.Scalar.Fields.Peierls.WaitRestoredAmplitude

/-! The physical phase with the two constructed retarded and advanced
solutions and their late canonical representatives. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Geometry.Hamiltonian (Direction)

set_option maxHeartbeats 2500000 in
/-- On one source-independent entrance ball and signed time interval,
the matched Einstein flow supplies the two Green solutions for each
complete source and their actual physical phase. The characteristic functions use the same field, background and tangent
as the measured phase. -/
theorem EinsteinFlow.wait_phase_of_characteristics {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ δ > 0, δ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {x : Realized c} (w : Field x) (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.radius ≤ r → e.small ≤ δ → e.time ≤ τ →
        ∀ S : History → Tangent, Canonical.Linearizes e S → MarkedCharacteristics w e S →
          ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
          let g := Canonical.waitMetric e d i
          let φ := Canonical.waitScalar e d i
          let I := interior d i
          ∀ J K, CompleteSource g φ I J → CompleteSource g φ I K → I.Nonempty →
            ∃ jr ja kr ka : Source,
              Green c g φ I J jr true ∧ Green c g φ I J ja false ∧
              Green c g φ I K kr true ∧ Green c g φ I K ka false ∧
              WaitSpatialCarrier d i jr ∧ WaitSpatialCarrier d i ja ∧
              WaitSpatialCarrier d i kr ∧ WaitSpatialCarrier d i ka ∧
              ∃ f h, Canonical.SliceDual e d i J f ∧ Canonical.SliceDual e d i K h ∧
                PhaseTest w d i f h (sourcePair g J (kr - ka)) ∧
                ((∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
                  sourcePair g J (kr - ka) = 0) := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_restored_boundarySpectra F
  obtain ⟨s,hs,_,hRate⟩ := EinsteinFlow.wait_hamiltonianRateJetBounds F
  obtain ⟨δ,hδ,hδF,τ,hτ,hτF,hPhase⟩ := EinsteinFlow.wait_phase_of_canonical_representatives F
  refine ⟨min r s,lt_min hr hs,(min_le_left ..).trans hrB,min ρ δ,lt_min hρ hδ,
    (min_le_right ..).trans hδF,τ,hτ,hτF,?_⟩
  intro x w e hFlow hl hrad hsmall htime S hS hTraj d i hd hi g φ I J K hJ hK hI
  have hre : e.radius ≤ r := hrad.trans (min_le_left ..)
  have hse : e.radius ≤ s := hrad.trans (min_le_right ..)
  have hρe : e.small ≤ ρ := hsmall.trans (min_le_left ..)
  have hδe : e.small ≤ δ := hsmall.trans (min_le_right ..)
  obtain ⟨jr,ja,hjr,hja,hjrc,hjac,u,_,hu,_,hJs⟩ :=
    hSolve e hre hFlow hl hρe (htime.trans hτF) hd hi J hJ
  obtain ⟨kr,ka,hkr,hka,hkrc,hkac,v,_,hv,_,hKs⟩ :=
    hSolve e hre hFlow hl hρe (htime.trans hτF) hd hi K hK
  refine ⟨jr,ja,kr,ka,hjr,hja,hkr,hka,hjrc,hjac,hkrc,hkac,?_⟩
  apply hPhase w e hFlow hl (hre.trans hrB) hδe htime S hS hTraj hd hi J K hJ hK
    hjr hja hkr hka hjrc hjac hkrc hkac hI
  intro t ht U V
  obtain ⟨hZ,j,a,Y,hj,hjA,hq,hp,hZ₀,hZm,hZt,hZd⟩ := hJs t ht
  obtain ⟨hW,k,b,X,hk,hkA,hQ,hP,hW₀,hWm,hWt,hWd⟩ := hKs t ht
  have hBounds := hRate e hse hl hd hi ht
  have hPair := wait_causalDifferences_eq_restoredCanonicalForm e hd hi ht hBounds
    hjr hja hkr hka hjrc hjac hkrc hkac hu hv
  refine ⟨toAmp c j,toAmp c k,hjA,hkA,
    hPair.trans (fullCanonicalForm_of_chartFourier hZ hW (amplitude_norm_of_X (hj 2)).1
      (amplitude_norm_of_X (hk 2)).1 hjA hkA a b Y X hq hp hQ hP), ?_⟩
  intro f hf A
  exact ⟨wait_causalDifference_labelBoundary F.base e hl (hre.trans hrB)
    hd hi hjr hja hjrc hjac hu ht hBounds ⟨hj,hjA⟩ hZ hZ₀ hZm hZt hZd hq hp f hf,
    wait_causalDifference_labelBoundary F.base e hl (hre.trans hrB)
    hd hi hkr hka hkrc hkac hv ht hBounds ⟨hk,hkA⟩ hW hW₀ hWm hWt hWd hQ hP f hf⟩

end QG.Scalar.Fields
