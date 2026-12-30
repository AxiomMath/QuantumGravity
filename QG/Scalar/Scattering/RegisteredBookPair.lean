import QG.Scalar.Scattering.PairReading

/-! Volume II, `sp:II:pair`. Use the physical six outer maps of the first experiment also
in the independent prescription with the original scalar mark. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson Canonical QG.Approximation

/-- The auxiliary site has no additional schedule tests. Its two stage
indices, delay profiles, fit and rotation are chosen by the pair selector. -/
private def pairSchedule : QG.Scalar.Integration.ScheduleInputs where
  bandwidth := Nat.floor
  bandwidthTop := tendsto_nat_floor_atTop
  bandwidthFloor := fun _ => 0
  startFloor := fun _ => 1
  test := fun _ _ => True
  overlap := fun _ _ => True
  cost := fun _ _ => 0
  testEventually _ := Eventually.of_forall fun _ => trivial
  overlapEventually _ := Eventually.of_forall fun _ => trivial
  costSubpower _ := by
    intro ε _
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [abs_zero]
    exact Real.rpow_nonneg hr _

variable {c : Constants} {A : CollisionData} {τ : ℝ}

set_option maxHeartbeats 2000000 in
/-- A single verified tail suffices for the auxiliary existential.
The independent fit installs the false generator at the same adjusted
datum before the last six factors and operating records are supplied. -/
theorem FieldTail.bookPair {Q V B K O E : FactorMap (elementaryBoundary c)}
    (h : FieldTail Q V B K O E) (D : SmoothMixedCollision c A τ) (h₀ : A.adjust = 0)
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    BookPair c (adjusted A D.adjustment) := by
  have hExtra : ∀ _ : ℕ, AnnularFrame.PrecompactUnitaryFamily
      (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  have hpair := exists_pairReading D h₀ 1 1 1 one_pos one_pos (fun _ _ => 1)
    pairSchedule (fun _ => 1) (fun _ => 0) (Eventually.of_forall fun _ => one_pos)
    (fun j => j + 1) (fun j => by positivity) one_pos
    (δ := 1/2) (by constructor <;> norm_num) one_pos 0 1 Nat.one_pos 16 16
    (fun _ _ n => (2 : ℝ)^(-(n : ℝ))) (fun _ _ n => (2 : ℝ)^(4*n))
    (fun _ _ n => ⟨by positivity,le_rfl⟩) (fun _ _ _ => le_rfl)
    1 25 one_pos (fun _ => 1) (fun _ => ∅) (fun _ => 1) (fun _ => 1) (fun _ => 1) hExtra
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := hpair
  exact (read h m k o s).2

end QG.Scalar.Scattering.RadialRegistration
