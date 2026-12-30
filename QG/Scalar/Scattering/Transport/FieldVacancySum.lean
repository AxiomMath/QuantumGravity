import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.Scattering.Transport.FieldCutDisjoint
import QG.Scalar.Scattering.Transport.FieldVacancyTest

/-! Vacancies with disjoint shape patches assemble their scalar cut tests. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.BindingRanges

namespace QG.Scalar.Scattering

open QG.Scalar.Binding

open private patchShapes_measurable from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
open private BindingFrameBankInsert.Plan.real_slot_reads from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem fieldCutTest_of_vacancyPatches {ι : Type*} [Countable ι] {g k : ℕ}
    {I : ι → Set ℝ} (P : ι → Patch k) (ha : Pairwise fun i l => Disjoint (P i).shapes (P l).shapes)
    {u : ι → ℕ → x.H.E} {v : ℕ → x.H.E} (hsum : ∀ j, HasSum (fun i => u i j) (v j))
    (hbound : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) (hread : ∀ i j, (P i).wave x (I i) (u i j))
    (h : ∀ i, FieldCutSequence x (u i)) (s : Spins k) :
    FieldCutTest c g (fun j q => x.F.wave k (v j) q s) := by
  let D (i : ι) := shape ⁻¹' (P i).shapes
  refine FieldCutTest.of_disjoint s D (fun i => vacancyShape_measurable k
    (patchShapes_measurable (P i))) (fun _ _ hil => (ha hil).preimage shape)
    hsum hbound ?_ (fun i => h i g k s)
  intro i j
  filter_upwards [hread i j] with q hq hnot
  by_contra hnz
  exact hnot (hq s hnz).2.2.1

/-- A uniformly bounded physical sum of tested sequences on apart vacancies
satisfies every occupation and spin test. -/
theorem FieldCutSequence.of_vacancies {ι : Type*} [Countable ι] {I : ι → Set ℝ}
    (V : ∀ i, Vacancy x (I i)) (ha : Pairwise fun i l => (V i).apart (V l))
    {u : ι → ℕ → x.H.E} {v : ℕ → x.H.E} (hsum : ∀ j, HasSum (fun i => u i j) (v j))
    (hbound : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) (hreads : ∀ i j, (V i).reads (u i j))
    (h : ∀ i, FieldCutSequence x (u i)) : FieldCutSequence x v := by
  intro g k s
  by_cases h5 : k = 5
  · subst k
    exact fieldCutTest_of_vacancyPatches (fun i => (V i).five) (fun _ _ hil => (ha hil).1)
      hsum hbound (fun i j => (hreads i j).2.1) h s
  by_cases h6 : k = 6
  · subst k
    exact fieldCutTest_of_vacancyPatches (fun i => (V i).six) (fun _ _ hil => (ha hil).2)
      hsum hbound (fun i j => (hreads i j).2.2) h s
  refine FieldCutTest.of_disjoint s (fun _ : ι => ∅) (fun _ => MeasurableSet.empty)
    (fun _ _ _ => by simp) hsum hbound ?_ (fun i => h i g k s)
  intro i j
  filter_upwards [(hreads i j).1 k h5 h6] with q hq _
  exact congrFun hq s

/-- The entire real vacancy bank insertion satisfies the scalar cut tests on
every norm-bounded sequence of source vectors. -/
theorem FieldCutSequence.of_vacancyInsert {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (P : BindingFrameBankInsert.Plan ι) (x : Realized c)
    (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
    (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 P.radius) 2)
    (v : ℕ → K) (hv : ∃ M : ℝ, ∀ j, ‖v j‖ ≤ M) :
    FieldCutSequence x (fun j => P.insert x J C (v j)) := by
  have : Countable ι := P.label.injective.countable
  let V (i : ι) := vacancyFramePatch x P.window (P.label i)
  have hApart : Pairwise fun i l => (V i).apart (V l) :=
    fun _ _ hil => vacancyFramePatch_apart x P.window P.window
      (fun h => hil (P.label.injective h))
  have hBound : ∃ M : ℝ, ∀ j, ‖P.insert x J C (v j)‖ ≤ M := by
    simpa only [LinearIsometry.norm_map] using hv
  refine FieldCutSequence.of_vacancies V hApart (fun j => P.insert_hasSum x J C (v j))
    hBound (fun i j => BindingFrameBankInsert.Plan.real_slot_reads P x i (C (v j) i)
      (C (J (v j)) i)) ?_
  intro i
  have hSide : ∃ M : ℝ, ∀ j, ‖C (v j) i‖ ≤ M := by
    obtain ⟨M, hM⟩ := hv
    refine ⟨M, fun j => (lp.norm_apply_le_norm (by simp) (C (v j)) i).trans ?_⟩
    simpa only [LinearIsometry.norm_map] using hM j
  have hReflected : ∃ M : ℝ, ∀ j, ‖C (J (v j)) i‖ ≤ M := by
    obtain ⟨M, hM⟩ := hv
    refine ⟨M, fun j => (lp.norm_apply_le_norm (by simp) (C (J (v j))) i).trans ?_⟩
    simpa only [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map] using hM j
  have hS : FieldCutSequence x (fun j => P.side x i (C (v j) i)) :=
    fun _ _ s => FieldCutTest.of_vacancySide P x i (fun j => C (v j) i) hSide s
  have hR : FieldCutSequence x (fun j => P.reflected x i (C (J (v j)) i)) :=
    fun _ _ s => FieldCutTest.of_vacancyReflected P x i (fun j => C (J (v j)) i) hReflected s
  exact (hS.add hR).smul bindingRealWeight

end QG.Scalar.Scattering
