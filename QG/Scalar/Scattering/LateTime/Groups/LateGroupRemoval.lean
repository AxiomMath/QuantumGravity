import QG.Scalar.Scattering.LateTime.Groups.LateGroupSpectator
import QG.Scalar.Scattering.LateTime.Groups.LateGroupDrift
import QG.Scalar.Scattering.LateTime.Groups.LateGroupStrip

/-! Before applying a radial transform, discard the small group sums,
parallel directions and small nonconstant radial speeds in input norm.
There is no loss from an angular aperture in this estimate. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {n : ℕ}

/-- If all active legs lie in a single block, the phase is constant
on the entire log-mass line and no slope test applies. -/
def LateGroupGood (I : Finset (Fin n)) (π : SignedPhasePartition n) (η : ℝ)
    (k : Shell n) : Prop :=
  LateGroupRegular η k ∧ ((∀ a ∈ π, ¬ I ⊆ a.1) → η^4/4 ≤ |lateGroupRate I π k|)

theorem late_group_removal (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1, ∀ {π : SignedPhasePartition n},
      FieldMany π → ∀ I : Finset (Fin n), I.Nonempty →
        (volume : Measure (Shell n)) {k | ‖k‖ ≤ 1 ∧ ¬ LateGroupGood I π η k}
          ≤ ENNReal.ofReal (C*η) := by
  obtain ⟨A,hA,hstrip⟩ := late_group_strip n
  obtain ⟨B,hB,hspec⟩ := late_group_spectator n
  obtain ⟨V,hV,hslice⟩ := late_group_slice n
  refine ⟨A+V*B,by positivity,?_⟩
  rintro η hη π ⟨g,hg,_,_⟩ I hI
  let S := {k : Shell n | ‖k‖ ≤ 1 ∧ LateGroupRegular η k ∧ |lateGroupRate I π k| < η^4/4 ∧
      (∀ a ∈ π, ¬ I ⊆ a.1)}
  have hm : MeasurableSet S :=
    (measurableSet_le measurable_norm measurable_const).inter
      ((measurableSet_lateGroupRegular η n).inter
        ((measurableSet_lt (measurable_lateGroupRate I π).abs measurable_const).inter
          (MeasurableSet.const _)))
  have hS : volume S ≤ ENNReal.ofReal (V * (B*η)) := by
    rcases S.eq_empty_or_nonempty with he | ⟨k,hk,hreg,hlt,hsep⟩
    · rw [he,measure_empty]
      exact bot_le
    have hex : ∃ a ∈ π, (a.1 ∩ I).Nonempty ∧ ¬ a.1 ⊆ I := by
      by_contra! hall
      have hp := late_group_rate_positive hη.1 hreg hg I hI hsep hall
      have hle := le_abs_self (lateGroupRate I π k)
      linarith only [hp,hle,hlt,pow_pos hη.1 4]
    obtain ⟨a,ha,hmeet,hout⟩ := hex
    obtain ⟨i,hi,hout'⟩ := Finset.not_subset.mp hout
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp (hsep a ha)
    have hd : (I \ a.1).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨hj,hj'⟩⟩
    apply hslice i S _ hm (mul_nonneg hB hη.1.le) (fun _ h => h.1)
    intro z
    refine (measure_mono ?_).trans (hspec hg ha hi hout' hη.1 z)
    rintro v ⟨hz,hr,ht,_⟩
    exact ⟨hz,late_group_drift hη.1 hr I a.1 hmeet hd,ht.le⟩
  have hsub : {k : Shell n | ‖k‖ ≤ 1 ∧ ¬ LateGroupGood I π η k} ⊆
      {k | ‖k‖ ≤ 1 ∧ ¬ LateGroupRegular η k} ∪ S := by
    rintro k ⟨hk,hbad⟩
    by_cases hr : LateGroupRegular η k
    · have h := mt (And.intro hr) hbad
      obtain ⟨hsep,hl⟩ := not_imp.mp h
      exact Or.inr ⟨hk,hr,lt_of_not_ge hl,hsep⟩
    exact Or.inl ⟨hk,hr⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hstrip η hη) hS).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity [hη.1]) (by positivity [hη.1]),add_mul,mul_assoc]

end QG.Scalar.Scattering
