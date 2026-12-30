import QG.Scalar.Scattering.Products.FieldPhase

/-! Finite sums on the same set of phase labels. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {g n : ℕ} {u v : ℝ → Sector n} {P : SignedPhasePartition n → Prop}

theorem FieldPhaseOn.zero (c : Constants) (P : SignedPhasePartition n → Prop) :
    FieldPhaseOn c P (0 : ℝ → Sector n) := by
  refine ⟨0, fun _ _ => by simp, fun _ _ => rfl, fun t => ?_⟩
  exact Eventually.of_forall fun k => funext fun i => by simp [signedPhaseSector]

theorem FieldPhaseOn.congr (hu : FieldPhaseOn c P u) (h : ∀ t, u t =ᵐ[volume] v t) :
    FieldPhaseOn c P v := by
  obtain ⟨f, hf, hs, hw⟩ := hu
  exact ⟨f, hf, hs, fun t => (h t).symm.trans (hw t)⟩

theorem FieldPhaseOn.add (hu : FieldPhaseOn c P u) (hv : FieldPhaseOn c P v) :
    FieldPhaseOn c P (u + v) := by
  obtain ⟨f, hf, hs, hw⟩ := hu
  obtain ⟨a, ha, hb, hq⟩ := hv
  refine ⟨f+a, fun p i => (hf p i).add (ha p i), ?_, fun t => ?_⟩
  · intro p hp
    rw [Pi.add_apply, hs p hp, hb p hp, add_zero]
  · filter_upwards [hw t, hq t] with k hk hl
    funext i
    simp only [Pi.add_apply, hk, hl, signedPhaseSector, mul_add, Finset.sum_add_distrib]

theorem FieldPhaseOn.smul (hu : FieldPhaseOn c P u) (a : ℂ) :
    FieldPhaseOn c P (a • u) := by
  obtain ⟨f, hf, hs, hw⟩ := hu
  refine ⟨a • f, fun p i => (hf p i).const_smul a, ?_, fun t => ?_⟩
  · intro p hp
    rw [Pi.smul_apply, hs p hp, smul_zero]
  · filter_upwards [hw t] with k hk
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, hk, signedPhaseSector, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

theorem FieldPhaseOn.sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → Sector n)
    (h : ∀ i ∈ s, FieldPhaseOn c P (u i)) : FieldPhaseOn c P (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using FieldPhaseOn.zero c P
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem FieldPhase.zero (c : Constants) (g : ℕ) : FieldPhase c g (0 : ℝ → Sector n) :=
  FieldPhaseOn.zero c (FieldBlocks g)

theorem FieldPhase.congr (hu : FieldPhase c g u) (h : ∀ t, u t =ᵐ[volume] v t) :
    FieldPhase c g v :=
  FieldPhaseOn.congr hu h

theorem FieldPhase.add (hu : FieldPhase c g u) (hv : FieldPhase c g v) :
    FieldPhase c g (u + v) :=
  FieldPhaseOn.add hu hv

theorem FieldPhase.smul (hu : FieldPhase c g u) (a : ℂ) :
    FieldPhase c g (a • u) :=
  FieldPhaseOn.smul hu a

theorem FieldPhase.sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → Sector n)
    (h : ∀ i ∈ s, FieldPhase c g (u i)) : FieldPhase c g (∑ i ∈ s, u i) :=
  FieldPhaseOn.sum s u h

end QG.Scalar.Scattering
