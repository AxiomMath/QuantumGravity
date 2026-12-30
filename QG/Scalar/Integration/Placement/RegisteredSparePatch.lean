import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
import QG.Scalar.BlackHoles.Microscopic.Emission.EmissionBanks

/-! Spare framed vacancies for five- and six-particle copies. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Binding Canonical.BindingRanges
open QG.Scalar.Binding.BindingVacancyBanks (emissionLabel firstVacancy assignedVacancy
  firstEmissionApart assignedEmissionApart)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves inner_eq_zero_of_noScalarVacancy)
open QG.Scalar.Binding.VacancyPatchBanks (bank five_shapes six_shapes inner_eq_zero_of_apart)

set_option autoImplicit false

/-- The tag `2` allocates spare labels outside both emission sides. -/
def spareLabel : (ℕ × ℕ) ↪ ℕ where
  toFun a := emissionLabel (Nat.pair (Nat.pair 2 a.1) a.2)
  inj' a b h := by
    have hp : Nat.pair (Nat.pair 2 a.1) a.2 = Nat.pair (Nat.pair 2 b.1) b.2 :=
      emissionLabel.injective h
    obtain ⟨hleft, hright⟩ := Nat.pair_eq_pair.mp hp
    exact Prod.ext (Nat.pair_eq_pair.mp hleft).2 hright

private theorem emission_label_ne_spare (i : QG.Scalar.Microscopic.EmissionBanks.Key) (slot a : ℕ × ℕ) :
    QG.Scalar.Microscopic.EmissionBanks.label (i, slot) ≠ spareLabel a := by
  intro h
  have hp : Nat.pair (Nat.pair i.1.toNat i.2) (Nat.pair slot.1 slot.2) =
      Nat.pair (Nat.pair 2 a.1) a.2 := emissionLabel.injective h
  have hTag := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hp).1).1
  have hSide : i.1.toNat < 2 := by cases i.1 <;> decide
  exact (Nat.ne_of_lt hSide) hTag

variable {c : Constants} (x : Realized c)

theorem first_spare_apart (m d : ℕ) (interval : Set ℝ) (a : ℕ × ℕ) :
    (firstVacancy x m d).apart (vacancyFramePatch x interval (spareLabel a)) :=
  firstEmissionApart x m d interval (Nat.pair (Nat.pair 2 a.1) a.2)

theorem assigned_spare_apart (i m d : ℕ) (interval : Set ℝ) (a : ℕ × ℕ) :
    (assignedVacancy x i m d).apart (vacancyFramePatch x interval (spareLabel a)) :=
  assignedEmissionApart x i m d interval (Nat.pair (Nat.pair 2 a.1) a.2)

/-- All depths and coefficient slots of either emission side are apart
from a spare patch, even if the energy windows intersect. -/
theorem emission_spare_apart (i : QG.Scalar.Microscopic.EmissionBanks.Key) (interval : Set ℝ) (a : ℕ × ℕ) :
    (QG.Scalar.Microscopic.EmissionBanks.patch x i).apart (vacancyFramePatch x interval (spareLabel a)) := by
  let E := bank x QG.Scalar.Microscopic.EmissionBanks.price QG.Scalar.Microscopic.EmissionBanks.label i
  have h (slot : ℕ × ℕ) :=
    vacancyFramePatch_apart x (stripWindow (QG.Scalar.Microscopic.EmissionBanks.price i)) interval
      (emission_label_ne_spare i slot a)
  constructor
  · change Disjoint E.five.shapes (vacancyFramePatch x interval (spareLabel a)).five.shapes
    rw [show E.five.shapes = _ from five_shapes x _ _ i, Set.disjoint_iUnion_left]
    exact fun slot => (h slot).1
  · change Disjoint E.six.shapes (vacancyFramePatch x interval (spareLabel a)).six.shapes
    rw [show E.six.shapes = _ from six_shapes x _ _ i, Set.disjoint_iUnion_left]
    exact fun slot => (h slot).2

private theorem spare_inner {S : Set ℝ} (P : Vacancy x S)
    (hApart : ∀ interval a, P.apart (vacancyFramePatch x interval (spareLabel a)))
    {u v : x.H.E}
    (hu : NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (vacancyFramePatch x interval (spareLabel a)).reads u)
    (hv : P.reads v) : ⟪v,u⟫_ℂ = 0 := by
  rcases hu with hNo | ⟨interval, a, hRead⟩
  · exact inner_eq_zero_of_noScalarVacancy P hv hNo
  · exact inner_eq_zero_of_apart x P _ (hApart interval a) hv hRead

variable {x} {u v : x.H.E}

theorem first_spare_inner (m d : ℕ)
    (hu : NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (vacancyFramePatch x interval (spareLabel a)).reads u)
    (hv : (firstVacancy x m d).reads v) : ⟪v,u⟫_ℂ = 0 :=
  spare_inner x _ (first_spare_apart x m d) hu hv

theorem assigned_spare_inner (i m d : ℕ)
    (hu : NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (vacancyFramePatch x interval (spareLabel a)).reads u)
    (hv : (assignedVacancy x i m d).reads v) : ⟪v,u⟫_ℂ = 0 :=
  spare_inner x _ (assigned_spare_apart x i m d) hu hv

theorem emission_spare_inner (i : QG.Scalar.Microscopic.EmissionBanks.Key)
    (hu : NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (vacancyFramePatch x interval (spareLabel a)).reads u)
    (hv : (QG.Scalar.Microscopic.EmissionBanks.patch x i).reads v) : ⟪v,u⟫_ℂ = 0 :=
  spare_inner x _ (emission_spare_apart x i) hu hv

theorem emission_depth_spare_inner (i : QG.Scalar.Microscopic.EmissionBanks.Key) (d : ℕ)
    (hu : NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (vacancyFramePatch x interval (spareLabel a)).reads u)
    (hv : (QG.Scalar.Microscopic.EmissionBanks.depthPatch x i d).reads v) : ⟪v,u⟫_ℂ = 0 :=
  emission_spare_inner i hu (QG.Scalar.Microscopic.EmissionBanks.patch_reads_of_depth x i d hv)

/-- The assigned depth-zero and output depth-zero tests hold on the same vector. -/
theorem spare_patch_orthogonal
    (hu : NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (vacancyFramePatch x interval (spareLabel a)).reads u) :
    (∀ i m v, (assignedVacancy x i m 0).reads v → ⟪v,u⟫_ℂ = 0) ∧
      (∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch x (true,j) 0).reads v → ⟪v,u⟫_ℂ = 0) :=
  ⟨fun i m _ hv => assigned_spare_inner i m 0 hu hv,
   fun j _ hv => emission_depth_spare_inner (true,j) 0 hu hv⟩

end QG.Scalar.Integration
