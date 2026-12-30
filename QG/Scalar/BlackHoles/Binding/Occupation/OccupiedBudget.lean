import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourier
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh

/-! Finite budgets for both parities of the occupied coefficient weights. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Binding.OccupiedBudget

open OccupiedFourier
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open private retain retain_coe from QG.Canonical.BlackHoles.ResidualSlots

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)

private def parityBase (a : Cell) : Cell := {a with parity := false}

private theorem parity_sum_le (g : Cell → ℝ) (s : Finset Cell) :
    ∑ a ∈ s, (g a) ^ 2 ≤
      ∑ a ∈ s.image parityBase, ((g {a with parity := false}) ^ 2 + (g {a with parity := true}) ^ 2) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun a ha => Finset.mem_image_of_mem parityBase ha : ∀ a ∈ s, parityBase a ∈ s.image parityBase)
    (fun a => (g a) ^ 2)]
  apply Finset.sum_le_sum
  intro a _
  let b₀ : Cell := {a with parity := false}
  let b₁ : Cell := {a with parity := true}
  have hne : b₀ ≠ b₁ := by
    intro he
    have hp : false = true := congrArg Cell.parity he
    cases hp
  have hsub : s.filter (fun b => parityBase b = a) ⊆ {b₀, b₁} := by
    intro b hb
    have he := (Finset.mem_filter.mp hb).2
    have hread : b = {a with parity := b.parity} := by
      rw [← he]
      cases b
      rfl
    cases hp : b.parity with
    | false =>
      have hb₀ : b = b₀ := by simpa only [hp] using hread
      exact hb₀.symm ▸ Finset.mem_insert_self b₀ {b₁}
    | true =>
      have hb₁ : b = b₁ := by simpa only [hp] using hread
      exact hb₁.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => sq_nonneg (g b))
  rwa [Finset.sum_pair hne] at h

private theorem weights_le_masks (u : Bool → Carrier I j) (g : Cell → ℝ) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j)
    (hg : ∀ a : Cell, a.dyad = j →
      (g {a with parity := false}) ^ 2 + (g {a with parity := true}) ^ 2 ≤
        ‖mask I j a (u a.positive)‖ ^ 2) :
    ∑ a ∈ s, (g a) ^ 2 ≤ ∑ a ∈ s.image parityBase, ‖mask I j a (u a.positive)‖ ^ 2 := by
  refine (parity_sum_le g s).trans (Finset.sum_le_sum ?_)
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  exact hg (parityBase b) (hs b hb)

private def highEvent (t : ℝ) : Set JointIndex := {e | t < e.2.2.1}

private theorem highEvent_measurable (t : ℝ) : MeasurableSet (highEvent t) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_Ioi

/-- Retain precisely the stored frequencies above the threshold in the original joint measure. -/
def high (t : ℝ) : Carrier I j →L[ℂ] Carrier I j :=
  retain (x := x) (JointMeasure I j) (highEvent_measurable t)

theorem high_ae (t : ℝ) (u : Carrier I j) :
    high I j t u =ᵐ[JointMeasure I j] fun e : JointIndex => if t < e.2.2.1 then u e else 0 := by
  filter_upwards [retain_coe (x := x) (highEvent_measurable t) u] with e he
  change high I j t u e = (highEvent t).indicator u e at he
  rw [he]
  by_cases ht : t < e.2.2.1
  · rw [indicator_of_mem (show e ∈ highEvent t from ht), ite_eq_left ht]
  · rw [indicator_of_notMem (show e ∉ highEvent t from ht), ite_eq_right ht]

private theorem maskEvent_subset_high {t : ℝ} {a : Cell} (hmid : t + 1 ≤ a.mid) :
    maskEvent a ⊆ highEvent t := by
  intro e he
  have hη := (abs_le.mp (MovingMesh.abs_sub_mid_le he.2.1)).1
  have hrad : 1 ≤ r a.dyad := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hmesh := Real.rpow_le_one_of_one_le_of_nonpos hrad (by norm_num : (-2 : ℝ) ≤ 0)
  change t < e.2.2.1
  linarith only [hη, hmesh, hmid]

private theorem mask_high {t : ℝ} {a : Cell} (hmid : t + 1 ≤ a.mid) (u : Carrier I j) :
    mask I j a (high I j t u) = mask I j a u := by
  apply Lp.ext
  filter_upwards [mask_ae I j a (high I j t u), mask_ae I j a u, high_ae I j t u]
    with e hh hm ht
  by_cases he : e ∈ maskEvent a
  · have hη : t < e.2.2.1 := maskEvent_subset_high hmid he
    simp only [hh, hm, indicator_of_mem he, ht, ite_eq_left hη]
  · simp only [hh, hm, indicator_of_notMem he]

private theorem mask_high_budget (t : ℝ) (u : Bool → Carrier I j) (s : Finset Cell)
    (hs : ∀ a ∈ s, a.dyad = j ∧ a.parity = false ∧ t + 1 ≤ a.mid) :
    ∑ a ∈ s, ‖mask I j a (u a.positive)‖ ^ 2 ≤
      ‖high I j t (u true)‖ ^ 2 + ‖high I j t (u false)‖ ^ 2 := by
  have hside (side : Bool) :
      ∑ a ∈ s.filter (fun a => a.positive = side), ‖mask I j a (u a.positive)‖ ^ 2 ≤
        ‖high I j t (u side)‖ ^ 2 := by
    calc
      _ = ∑ a ∈ s.filter (fun a => a.positive = side),
          ‖mask I j a (high I j t (u side))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha, hside⟩ := Finset.mem_filter.mp ha
        rw [hside, mask_high I j (hs a ha).2.2]
      _ ≤ _ := mask_budget I j side false _ (fun a ha => by
        obtain ⟨ha, hside⟩ := Finset.mem_filter.mp ha
        exact ⟨(hs a ha).1, hside, (hs a ha).2.1⟩) _
  calc
    _ = ∑ side : Bool, ∑ a ∈ s.filter (fun a => a.positive = side), ‖mask I j a (u a.positive)‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ ≤ ∑ side : Bool, ‖high I j t (u side)‖ ^ 2 := Finset.sum_le_sum fun side _ => hside side
    _ = _ := by rw [Fintype.univ_bool, Finset.sum_pair (by decide)]

variable (rows : StoppedRows I) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side) (v : (B.clock.H j).E) (g : Cell → ℝ)
    (hg : ∀ a : Cell, a.dyad = j →
      (g {a with parity := false}) ^ 2 + (g {a with parity := true}) ^ 2 ≤
        ‖mask I j a (signedTransform I j rows hj hr hm a.positive v)‖ ^ 2)

include hg

/-- Both parity weights share the original clock-block budget. -/
theorem budget (s : Finset Cell) :
    ∑ a ∈ s, (if a.dyad = j then (g a) ^ 2 else 0) ≤ ‖v‖ ^ 2 := by
  rw [← Finset.sum_filter]
  let U := fun side => signedTransform I j rows hj hr hm side v
  refine (weights_le_masks I j U g _ (fun a ha => (Finset.mem_filter.mp ha).2) hg).trans ?_
  apply bothSigns_budget I j rows hj hr hm false _ _ v
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨(Finset.mem_filter.mp hb).2, rfl⟩

/-- High-midpoint cells pay for both parity weights from the two signed high-frequency tails. -/
theorem high_budget (t : ℝ) (s : Finset Cell) :
    ∑ a ∈ s, (if a.dyad = j ∧ t + 1 ≤ a.mid then (g a) ^ 2 else 0) ≤
      ‖high I j t (signedTransform I j rows hj hr hm true v)‖ ^ 2 +
        ‖high I j t (signedTransform I j rows hj hr hm false v)‖ ^ 2 := by
  rw [← Finset.sum_filter]
  let U := fun side => signedTransform I j rows hj hr hm side v
  refine (weights_le_masks I j U g _ (fun a ha => (Finset.mem_filter.mp ha).2.1) hg).trans ?_
  apply mask_high_budget I j t
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have h := (Finset.mem_filter.mp hb).2
  exact ⟨h.1, rfl, h.2⟩

end QG.Scalar.Binding.OccupiedBudget
