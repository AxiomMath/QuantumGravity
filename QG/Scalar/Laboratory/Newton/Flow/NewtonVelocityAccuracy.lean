import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Laboratory.Newton.Flow.NewtonInteraction
import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialChain

/-! Interpolation of the physical gradient error before applying
the unbounded Hamiltonian multiplier. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add lower_X x_add xNorm_le_coordinates)
open private vectorField_sub from QG.Scalar.Geometry.Flow.ForcedRelative
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

theorem newton_point_add {y z : Amp} (hy : X 2 y) (hz : X 2 z) :
    newtonPoint (y + z) = newtonPoint y + newtonPoint z := by
  simp only [newtonPoint,coordinates_add hy hz,map_add]

theorem newton_point_sub {y z : Amp} (hy : X 2 y) (hz : X 2 z) :
    newtonPoint (y - z) = newtonPoint y - newtonPoint z := by
  simp only [newtonPoint,coordinates_sub hy hz,map_sub]

theorem newton_vector_smooth {g : Amp} (hg : SmoothEnergy g) :
    SmoothEnergy (vectorField g) :=
  fun m => (vectorField_bound_of_spatial m (fun i => (spatialAxis_bound m i (hg _)).1)).1

theorem NewtonInteraction.smooth_rep {f : E → ℝ} {r D : ℝ} {k : ℕ}
    (h : NewtonInteraction f r D k) (hr : 0 ≤ r) {y : Amp} (hy : SmoothEnergy y) :
    ∃ g : Amp, SmoothEnergy g ∧ newtonPoint g = newtonGradient f (newtonPoint y) := by
  have smooth := (h.jets 0 (by rwa [norm_zero])).2.gradient.smooth
  obtain ⟨g,hg,he⟩ := newton_gradient_smooth_rep h.pair smooth h.translate hy
  exact ⟨g,hg,by rw [newton_point_eq (hg 2),newton_point_eq (hy 2),he]⟩

/-- A single interpolation scale works for every difference with this
higher norm bound. -/
theorem newton_split_accuracy (m : ℕ) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {y : Amp}, X (m+1) y → xNorm (m+1) y ≤ D →
      normAmp y ≤ η → xNorm m y ≤ ε := by
  let A := 1 + 2 * D / ε
  have hA : 0 < A := by unfold A; positivity
  have hTail : A⁻¹ * D ≤ ε/2 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hA]
    have he : ε/2 * A = ε/2 + D := by unfold A; field_simp
    rw [he]
    exact le_add_of_nonneg_left (half_pos hε).le
  refine ⟨ε/2/A^m,by positivity,?_⟩
  intro y hy hB hN
  have hHead : A^m * normAmp y ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hA _)).mp hN
  exact (xNorm_split_bound hA hy).trans ((add_le_add hHead
    ((mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hA.le)).trans hTail)).trans_eq
      (add_halves ε))

theorem newton_velocity_accuracy {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {g h : Amp}, X 2 g → X 2 h → X 2 (vectorField g) →
      X 2 (vectorField h) → ‖newtonPoint g - newtonPoint h‖ ≤ D →
      weakNorm (newtonPoint g - newtonPoint h) ≤ η →
      weakNorm (newtonPoint (vectorField g) - newtonPoint (vectorField h)) ≤ ε := by
  let C := Real.sqrt (Fintype.card Component)
  obtain ⟨η,hη,small⟩ := newton_split_accuracy 1
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card Component)) hD) (show 0 < ε/3 by positivity)
  refine ⟨η,hη,?_⟩
  intro g h hg hh hv hw hBound hWeak
  have hX := x_sub hg hh
  rw [newton_point_distance hg hh] at hWeak
  rw [← newton_point_sub hg hh,newton_point_eq hX] at hBound
  have hStrong : xNorm 2 (g-h) ≤ C * D :=
    (xNorm_le_coordinates hX).trans (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _))
  have hOne := small hX hStrong hWeak
  have h₁ := (lower_X (by decide : 1 ≤ 2) hX).1
  have hAxis (i : Axis) := spatialAxis_bound 0 i h₁
  rw [newton_point_distance hv hw,← vectorField_sub,← xNorm_zero_eq_normAmp]
  refine (vectorField_bound_of_spatial 0 (fun i => (hAxis i).1)).2.trans ?_
  calc
    _ ≤ ∑ _ : Axis, ε/3 := Finset.sum_le_sum fun i _ => (hAxis i).2.trans hOne
    _ = ε := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Axis = 3 by rfl]
      push_cast
      ring

/-- A uniform gradient tolerance for the physical velocity along
the reference. Only the strong bound on the *uncut* interaction is
needed in addition to the finite jet price. -/
theorem newton_velocity_test {D M ε : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {f : E → ℝ} {r : ℝ} {k : ℕ}, NewtonInteraction f r D k →
      ∀ {y g : Amp} {G : E}, SmoothEnergy y → ‖newtonPoint y‖ ≤ r → X 2 g →
        newtonPoint g = G + newtonPoint y → ‖G‖ ≤ M → X 2 (vectorField g) →
        let F := fun z => strongFree z + f z
        weakNorm (newtonGradient F (newtonPoint y) - newtonPoint g) ≤ η →
        ∃ h : Amp, X 2 h ∧ X 2 (vectorField h) ∧
          HasFDerivAt F (trialWeakPhasePair (newtonPoint h)) (newtonPoint y) ∧
          weakNorm (newtonPoint (vectorField h) - newtonPoint (vectorField g)) ≤ ε := by
  obtain ⟨η,hη,test⟩ := newton_velocity_accuracy (add_nonneg hD hM) hε
  refine ⟨η,hη,?_⟩
  intro f r k hf y g G hy hY hg he hG hv F hWeak
  obtain ⟨u,hu,rep⟩ := hf.smooth_rep ((norm_nonneg _).trans hY) hy
  have hS : SmoothEnergy (y+u) := fun m => x_add (hy m) (hu m)
  have hDeriv : HasFDerivAt F (trialWeakPhasePair (newtonPoint (y+u))) (newtonPoint y) := by
    rw [newton_point_add (hy 2) (hu 2),rep]
    exact hf.gradient _
  have hw := newton_vector_smooth hS 2
  rw [newton_gradient_eq hDeriv] at hWeak
  refine ⟨y+u,hS 2,hw,hDeriv,test (hS 2) hg hw hv ?_ hWeak⟩
  rw [newton_point_add (hy 2) (hu 2),rep,he,add_comm G,add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hf.jets _ hY).2.gradient.value hG)

end QG.Scalar.Laboratory
