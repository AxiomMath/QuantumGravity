import QG.Scalar.Integration.Emission.HardPriceForm
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

/-! Multiplication by the all-species hard-leg event in symmetric
Fock space. This is the same event used for the old fixed exclusion. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Boson
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open Scattering (wave_extensionality)
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ε : ℝ}

def legEvent (c : Constants) (ε : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | ∃ i, ε * Body.energy c k ≤ frequency c (k i)}

private theorem measurable_legEvent (c : Constants) (ε : ℝ) (n : ℕ) :
    MeasurableSet (legEvent c ε n) := by
  have hf (i : Fin n) : Measurable (fun k : Shell n => frequency c (k i)) := by
    unfold frequency
    fun_prop
  have he : Measurable (fun k : Shell n => Body.energy c k) :=
    Finset.measurable_sum _ (fun i _ => hf i)
  rw [legEvent, ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_le (measurable_const.mul he) (hf i)

private def hardLeg (c : Constants) (ε : ℝ) : ShellObservable ℝ where
  value n k := if k ∈ legEvent c ε n then 1 else 0
  measurable n := Measurable.ite (measurable_legEvent c ε n) measurable_const measurable_const
  perm n π k := by
    have he : Body.energy c (k ∘ π) = Body.energy c k :=
      Equiv.sum_comp π fun i => frequency c (k i)
    have h : k ∘ π ∈ legEvent c ε n ↔ k ∈ legEvent c ε n := by
      simp only [legEvent, mem_ofPred_eq, he, Function.comp_apply]
      symm
      exact π.surjective.exists
    simp only [h]

def legProjection (x : Realized c) (ε : ℝ) : Op x.H :=
  ((hardLeg c ε).spectral (formSectors x)).P (Ioi 0)

theorem legProjection_wave (x : Realized c) (ε : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (legProjection x ε v) k =
      if k ∈ legEvent c ε n then x.F.wave n v k else 0 := by
  filter_upwards [(hardLeg c ε).spectral_event (formSectors x) (Ioi 0)
    measurableSet_Ioi n v] with k hk
  refine hk.trans ?_
  by_cases h : k ∈ legEvent c ε n <;> simp [hardLeg, h, formSectors]

theorem legProjection_fixed {v : x.H.E} (h : HardFraction x ε v) : legProjection x ε v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [legProjection_wave x ε n v, h n] with k hk hv
  rw [hk]
  split_ifs with he
  · rfl
  · exact funext fun σ => (not_ne_iff.mp fun hσ => he (hv σ hσ)).symm

theorem legProjection_apart {v w : x.H.E}
    (hv : legProjection x ε v = 0) (hw : HardFraction x ε w) : ⟪w, v⟫_ℂ = 0 := by
  have hs : IsSelfAdjoint (legProjection x ε) :=
    ((hardLeg c ε).spectral (formSectors x)).symm _ measurableSet_Ioi
  rw [← legProjection_fixed hw, ← (legProjection x ε).adjoint_inner_right,
    hs.adjoint_eq, hv, inner_zero_right]

end QG.Scalar.Integration.RegisteredEmission
