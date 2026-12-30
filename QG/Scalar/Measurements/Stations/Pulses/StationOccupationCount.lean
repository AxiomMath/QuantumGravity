import QG.Scalar.Measurements.Stations.Pulses.StationOccupationFinite
import QG.Scalar.BlackHoles.Binding.Pressure.FillingCount

/-! A tunable logarithmic bound on the number and flag labels, using the
one-mode geometric series from the Bose filling count. -/

noncomputable section
open Set
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Canonical.FlagStock QG.Scalar.Binding

set_option autoImplicit false

variable {ι Key Group : Type} [Fintype ι] [Fintype Group]

theorem stationOccupation_total_le {groups : Group → Finset ι} {cap : Group → ℕ}
    (hCover : ∀ i, ∃ g, i ∈ groups g)
    (hDisjoint : Pairwise fun g l => Disjoint (groups g) (groups l))
    {n : ι → ℕ} (hn : StationOccupation groups cap n) : (∑ i, n i) ≤ ∑ g, cap g := by
  have hUnion : Finset.univ.biUnion groups = Finset.univ := by
    ext i
    simpa using hCover i
  rw [← hUnion, Finset.sum_biUnion (fun g _ l _ hne => hDisjoint hne)]
  exact Finset.sum_le_sum fun g _ => hn g

private def stationFlagRestriction (key : Group → Key)
    (y : {y : Key → Bool // Valid key y}) (g : Group) : Bool :=
  y.val (key g)

private theorem stationFlagRestriction_injective (key : Group → Key) :
    Function.Injective (stationFlagRestriction key) := by
  intro a b h
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ range key
  · obtain ⟨g, rfl⟩ := hk
    exact congrFun h g
  · exact (a.property k hk).trans (b.property k hk).symm

theorem stationValidFlags_card_le (key : Group → Key) :
    Nat.card {y : Key → Bool // Valid key y} ≤ 2 ^ Fintype.card Group := by
  simpa only [Nat.card_eq_fintype_card (α := Group → Bool), Fintype.card_fun, Fintype.card_bool]
    using Nat.card_le_card_of_injective _ (stationFlagRestriction_injective key)

theorem stationOccupation_logCard_le (groups : Group → Finset ι) (cap : Group → ℕ)
    (key : Group → Key) (hCover : ∀ i, ∃ g, i ∈ groups g)
    (hDisjoint : Pairwise fun g l => Disjoint (groups g) (groups l))
    {β : ℝ} (hβ : 0 < β) :
    log2 (Nat.card (StationOccupationLabels groups cap key)) ≤
      Fintype.card Group +
        (β*(∑ g, cap g : ℕ) + Fintype.card ι * (-Real.log (1-Real.exp (-β)))) / Real.log 2 := by
  let n := fun x : {n : ι → ℕ // StationOccupation groups cap n} =>
    (⟨x.val, (mem_affordableOccupations (fun _ => zero_lt_one)).mpr (show
      occupationPrice (fun _ => 1) x.val ≤ ((∑ g, cap g : ℕ) : ℝ) from by
        simpa only [occupationPrice, one_mul, ← Nat.cast_sum] using
         (show ((∑ i, x.val i : ℕ) : ℝ) ≤ ((∑ g, cap g : ℕ) : ℝ) by
          exact_mod_cast stationOccupation_total_le hCover hDisjoint x.property))⟩ :
      ↥(affordableOccupations (ι := ι) (fun _ => 1) (∑ g, cap g : ℕ)))
  have hInj : Function.Injective n := by
    intro a b h
    exact Subtype.ext (show (n a).val = (n b).val from congrArg Subtype.val h)
  have hNum := Nat.card_le_card_of_injective n hInj
  rw [Nat.card_eq_fintype_card (α := ↥(affordableOccupations (ι := ι) (fun _ => 1)
    (∑ g, cap g : ℕ))), Fintype.card_coe] at hNum
  let : Finite {n : ι → ℕ // StationOccupation groups cap n} := Finite.of_injective n hInj
  let : Finite {y : Key → Bool // Valid key y} :=
    Finite.of_injective _ (stationFlagRestriction_injective key)
  let : Nonempty (StationOccupationLabels groups cap key) :=
    ⟨(⟨0, stationOccupation_zero groups cap⟩, ⟨fun _ => true, fun _ _ => rfl⟩)⟩
  have hPos : 0 < Nat.card (StationOccupationLabels groups cap key) := Finite.card_pos
  have hCard : Nat.card (StationOccupationLabels groups cap key) ≤
      (affordableOccupations (ι := ι) (fun _ => 1) (∑ g, cap g : ℕ)).card * 2 ^ Fintype.card Group := by
    rw [StationOccupationLabels, Nat.card_prod]
    exact Nat.mul_le_mul hNum (stationValidFlags_card_le key)
  have hAffordable : 0 < (affordableOccupations (ι := ι) (fun _ => 1) (∑ g, cap g : ℕ)).card := by
    apply Finset.card_pos.mpr
    exact ⟨(fun _ => 0), (mem_affordableOccupations (fun _ => zero_lt_one)).mpr
      (show occupationPrice (fun _ => 1) (fun _ : ι => 0) ≤ ((∑ g, cap g : ℕ) : ℝ) from by
        simpa only [occupationPrice, Nat.cast_zero, mul_zero, Finset.sum_const_zero] using
          (Nat.cast_nonneg (α := ℝ) (∑ g, cap g)))⟩
  apply le_trans (stationSpace_log_mono hPos hCard)
  have hLog := affordableOccupations_log_card_le (ι := ι) (price := fun _ => 1)
    (W := ((∑ g, cap g : ℕ) : ℝ)) (fun _ => zero_lt_one) hβ (by positivity)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hLog
  unfold log2
  push_cast
  rw [Real.log_mul (by exact_mod_cast hAffordable.ne') (by positivity), Real.log_pow, add_div, mul_div_assoc,
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one, add_comm]
  push_cast at hLog
  exact add_le_add_right (div_le_div_of_nonneg_right hLog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) _

end QG.Scalar.Measurements.Stations
