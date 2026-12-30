import QG.Scalar.Fields.Slices.SliceCompactLoad
import QG.Scalar.Fields.Slices.SliceAdjointInverse
import QG.Scalar.Fields.Slices.SliceMixedLoad

/-! The compact source reading has an ordinary one-particle dual on the matched
near-vacuum stationary chart. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- A common positive radius works for all smooth complete sources and all
interior dates. The constant of the ordinary label bound may depend on the
source and the selected slice. -/
theorem stationarySlice_adjoint_near_vacuum {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y : Amp}, inBall r y → SmoothEnergy y →
      ∀ {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}, CompleteSource g φ I J →
      ∀ (t : ℝ)
        (hm : ∀ i j, Integrable (sliceWeight J t
          (fun x => massElement (liftMetric c y (B.lift y) x)) i j))
        (hs : Integrable (sliceScalarWeight J t
          (fun x => massElement (liftMetric c y (B.lift y) x)))),
        SliceAuxiliaryAdjoint B (coordinates 2 y) (strongSliceLoad B J t
          (fun x => massElement (liftMetric c y (B.lift y) x)) hm hs (coordinates 2 y)) := by
  obtain ⟨ra, hra, hraB, hA⟩ := stationarySlice_aux_adjoint_near_vacuum B
  obtain ⟨rm, hrm, _, hM⟩ := stationarySlice_mixed_energy_pair_near_vacuum B
  refine ⟨min ra rm, lt_min hra hrm, (min_le_left ..).trans hraB, ?_⟩
  intro y hy hys g φ I J hJ t hm hs
  have hya : inBall ra y := ⟨hy.1, hy.2.trans_le (min_le_left ..)⟩
  have hym : inBall rm y := ⟨hy.1, hy.2.trans_le (min_le_right ..)⟩
  have hyB : inBall B.radius y := ⟨hy.1, hya.2.trans_le hraB⟩
  obtain ⟨a, ha⟩ := hA hya hys _ (strongSliceLoad_elliptic B hJ t hyB hys hm hs)
  obtain ⟨u, hu, hpair⟩ := hM hym hys a
  exact ⟨a, ha, ordinarySliceBound_of_energy_pair c hu hpair⟩

/-- On a matched near-vacuum background the canonical slice derivative has an
ordinary one-particle representative at each interior signed-wait date. -/
theorem physicalSliceDual_near_vacuum {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {x : Realized c} (e : Canonical.Background x), e.radius ≤ r →
      (∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y) →
      ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
      ∀ {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}, CompleteSource g φ I J →
        ∃ f, Canonical.SliceDual e d i J f := by
  obtain ⟨r, hr, hrB, hA⟩ := stationarySlice_adjoint_near_vacuum B
  refine ⟨r, hr, hrB, ?_⟩
  intro x e he hlift d i hd hi g φ I J hJ
  apply physicalSliceDual_of_adjoint e B (he.trans hrB) hlift hd hi hJ
  intro t ht y ρ hm hs
  have hy := segment_branch e hd hi ht
  exact hA ⟨hy.ball.1, hy.ball.2.trans_le he⟩ hy.smooth hJ t hm hs

end QG.Scalar.Fields
