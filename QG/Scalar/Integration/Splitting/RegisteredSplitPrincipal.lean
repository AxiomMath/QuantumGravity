import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Integration.Splitting.RegisteredSplittingVacancy
import QG.Scalar.Integration.Placement.RegisteredFixedExtraction
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOuter

/-! Install the inner and outer regular maps in chronological order. The test on the outer
map is the one used by the gap comparison. The placement estimate uses the loss in
`sp:I:lem:power`. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open QG.Approximation
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingVacancyBanks (assignedVacancy)
open RegisteredHead (OnStrips strips_of_eventually)
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders
open private particleCut_fixed_of_wave from QG.Scalar.Fields.Returns.Gap.RareReturnGapOuter

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    (D : Choice c C q ε j₀ W) (Q V : FactorMap (elementaryBoundary c))

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy

/-- Every assigned head at every later strip is protected, with the
same floor for all rows. -/
theorem Choice.regular_strips
    (hQ : ∀ᶠ i : ℕ in atTop, ∀ m v,
      (assignedVacancy (base c) i m 0).reads v → Q.map v = v) :
    ∀ᶠ j in atTop, OnStrips (base c) j (D.regular Q).map := by
  apply strips_of_eventually
  filter_upwards [fixes_vacancy D.rotation, hQ] with i hZ hi m v hv
  change Q.map (D.inner.map v) = v
  exact (congrArg (fun u : completedHilbert.E => Q.map u)
    (hZ (assignedVacancy (base c) i m 0) v hv)).trans (hi m v hv)

theorem outer_fixes_one
    (hQ : ∀ v, Q.map (particleCut completedSectors 4 v) = particleCut completedSectors 4 v)
    (v : completedHilbert.E) (hv : finiteCount (base c) 1 v) : Q.map v = v := by
  have h := hQ v
  have h₄ := particleCut_fixed_of_wave completedSectors (N := 4) (v := v)
    (fun n hn => (finiteCount_iff (x := base c) 1 v).mp hv n (by omega))
  rwa [h₄] at h

theorem Choice.regularPowers {A B : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hf : ∀ d ≥ (0:ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (A * (1+d)) (Q.map v))
    (hi : ∀ d ≥ (0:ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (B * (1+d)) (Q.map.symm v)) :
    ∀ p, 0 ≤ p → PowerOrderOn E (D.regular Q).map univ p p ∧
      PowerOrderOn E (D.regular Q).map.symm univ p p := by
  intro p hp
  exact ⟨powerOrder_trans (D.orders hp).1 (affine (x := base c) (U := Q.map) ha hf hp),
    D.reverse Q hp (affine (x := base c) (U := Q.map.symm) hb hi hp)⟩

/-- At positive order take the input loss 2p/3. At zero order use
unitarity on the full Hilbert space. -/
theorem placementPowers
    (hf : ∀ p, 0 < p → PowerOrderOn E V.map univ p p)
    (hi : ∀ p η, 0 < p → 0 < η → PowerOrderOn E V.map.symm univ (p+η) p) :
    ∀ p, 0 ≤ p → PowerOrderOn E V.map univ p p ∧
      PowerOrderOn E V.map.symm univ (lateInverseOrder p) p := by
  intro p hp
  rcases hp.eq_or_lt with rfl | hp
  · have hz (T : Unitary completedHilbert completedHilbert) : PowerOrderOn E T univ 0 0 := by
      refine ⟨1, zero_le_one, fun v _ w hw => ⟨T v, (Spectral.powerZero _ _ _).mpr rfl, ?_⟩⟩
      rw [← (Spectral.powerZero _ _ _).mp hw, one_mul]
      exact (T.norm_map v).le
    rw [show lateInverseOrder 0 = 0 by unfold lateInverseOrder; norm_num]
    exact ⟨hz _, hz _⟩
  rw [show lateInverseOrder p = p + 2*p/3 by unfold lateInverseOrder; ring]
  exact ⟨hf p hp, hi p _ hp (by positivity)⟩

end QG.Scalar.Integration.RegisteredSplitting
