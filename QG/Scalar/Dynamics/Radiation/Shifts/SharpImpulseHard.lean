import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBandRetained

/-! Exact hard legs of an old retained row, read above a frequency threshold. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private hardEnergy update_tt_scalar_iff from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private measurable_frequencyAt from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceWindow

variable {c : Constants}

/-- The indices strictly above the separating frequency threshold. -/
def impulseHardLegs (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) : Finset (Fin n) :=
  Finset.univ.filter fun i => T < frequency c (k i)

private theorem impulseHardLegs_mem (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) (i : Fin n) :
    i ∈ impulseHardLegs c T k ↔ T < frequency c (k i) :=
  Finset.mem_filter_univ i

private def hardPattern (c : Constants) {n : ℕ} (I : Finset (Fin n)) (k : Shell n) (σ : Spins n) : Prop :=
  (I.card = 5 ∨ I.card = 6) ∧ ∀ i ∈ I, σ i = sc ∧ frequency c (k i) ∈
    Ioo ((1/10 : ℝ)*hardEnergy c I k) ((6/25 : ℝ)*hardEnergy c I k)

/-- The group consists of exactly five or six scalar legs, each in its
original open frequency interval relative to the hard-group sum. -/
def impulseHardGroup (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) (σ : Spins n) : Prop :=
  hardPattern c (impulseHardLegs c T k) k σ

/-- The count, scalar test, and frequency fractions of the threshold-selected legs. -/
theorem impulseHardGroup_iff (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) (σ : Spins n) :
    let I := impulseHardLegs c T k
    let e := ∑ i ∈ I, frequency c (k i)
    impulseHardGroup c T k σ ↔ (I.card = 5 ∨ I.card = 6) ∧
      ∀ i ∈ I, σ i = sc ∧ frequency c (k i) ∈ Ioo ((1/10 : ℝ)*e) ((6/25 : ℝ)*e) := Iff.rfl

private theorem hardPattern_map (c : Constants) {m n : ℕ} (e : Fin m ↪ Fin n) (I : Finset (Fin m))
    (k : Shell n) (σ : Spins n) :
    hardPattern c (I.map e) k σ ↔ hardPattern c I (k ∘ e) (σ ∘ e) := by
  have hSum : hardEnergy c (I.map e) k = hardEnergy c I (k ∘ e) := Finset.sum_map _ _ _
  simp only [hardPattern, Finset.card_map, hSum]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i hi
    exact h (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact h j hj

private theorem impulseHardLegs_map (c : Constants) (T : ℝ) {m n : ℕ} (e : Fin m ↪ Fin n)
    (k : Shell n) (hCover : ∀ i, T < frequency c (k i) → ∃ j, e j = i) :
    (impulseHardLegs c T (k ∘ e)).map e = impulseHardLegs c T k := by
  ext i
  rw [Finset.mem_map, impulseHardLegs_mem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (impulseHardLegs_mem c T (k ∘ e) j).mp hj
  · intro hi
    obtain ⟨j, rfl⟩ := hCover i hi
    exact ⟨j, (impulseHardLegs_mem c T (k ∘ e) j).mpr hi, rfl⟩

private theorem impulseHardGroup_equiv (c : Constants) (T : ℝ) {m n : ℕ} (e : Fin m ↪ Fin n)
    (k : Shell n) (σ : Spins n) (hCover : ∀ i, T < frequency c (k i) → ∃ j, e j = i) :
    impulseHardGroup c T k σ ↔ impulseHardGroup c T (k ∘ e) (σ ∘ e) := by
  unfold impulseHardGroup
  rw [← impulseHardLegs_map c T e k hCover]
  exact hardPattern_map c e _ k σ

private theorem hardPattern_measurable (c : Constants) {n : ℕ} (I : Finset (Fin n)) (σ : Spins n) :
    Measurable (fun k : Shell n => hardPattern c I k σ) := by
  have hSum : Measurable (hardEnergy c I) := Finset.measurable_sum _ (fun i _ => measurable_frequencyAt c i)
  let A (i : Fin n) := {k : Shell n | σ i = sc ∧ frequency c (k i) ∈
    Ioo ((1/10 : ℝ)*hardEnergy c I k) ((6/25 : ℝ)*hardEnergy c I k)}
  have hEach (i : Fin n) : MeasurableSet (A i) :=
    (MeasurableSet.const (σ i = sc)).inter
      ((measurableSet_lt (hSum.const_mul (1/10)) (measurable_frequencyAt c i)).inter
        (measurableSet_lt (measurable_frequencyAt c i) (hSum.const_mul (6/25))))
  have hEq : {k : Shell n | hardPattern c I k σ} =
      {k : Shell n | I.card = 5 ∨ I.card = 6} ∩ ⋂ i ∈ I, A i := by
    ext k
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, hardPattern, A]
  apply MeasurableSet.mem
  change MeasurableSet {k : Shell n | hardPattern c I k σ}
  rw [hEq]
  exact (MeasurableSet.const (I.card = 5 ∨ I.card = 6)).inter
    (I.measurableSet_biInter (fun i _ => hEach i))

private theorem impulseHardGroup_measurable (c : Constants) (T : ℝ) {n : ℕ} (σ : Spins n) :
    Measurable (fun k : Shell n => impulseHardGroup c T k σ) := by
  have hLegs : Measurable (fun k : Shell n => impulseHardLegs c T k) := by
    rw [measurable_finset_iff]
    intro i
    simpa only [propext (impulseHardLegs_mem c T _ _)] using (measurable_const.lt (measurable_frequencyAt c i))
  have hEq : {k : Shell n | impulseHardGroup c T k σ} =
      ⋃ I : Finset (Fin n), ({k | impulseHardLegs c T k = I} ∩ {k | hardPattern c I k σ}) := by
    ext k
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, impulseHardGroup]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  apply MeasurableSet.mem
  change MeasurableSet {k : Shell n | impulseHardGroup c T k σ}
  rw [hEq]
  exact MeasurableSet.iUnion fun I => (hLegs (measurableSet_singleton I)).inter
    (hardPattern_measurable c I σ).setOf

/-- A measurable diagonal event for the hard scalar group. -/
def impulseHardGroupObservable (c : Constants) (T : ℝ) : SpinShellObservable Prop where
  value := impulseHardGroup c T
  measurable := impulseHardGroup_measurable c T
  perm := fun π k σ => propext (impulseHardGroup_equiv c T π.toEmbedding k σ
    (fun i _ => ⟨π.symm i, π.apply_symm_apply i⟩)).symm
  tt := fun k σ i p q => by
    apply propext
    unfold impulseHardGroup hardPattern
    simp_rw [update_tt_scalar_iff σ i _ p q]

/-- The hard group reads only the legs strictly above its separating threshold. -/
theorem impulseHardGroup_ignoresLow (c : Constants) (T : ℝ) :
    (impulseHardGroupObservable c T).ignoresActive {k | frequency c k ≤ T} := by
  intro n m l e k σ _ hLow
  let j : Fin m ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  change impulseHardGroup c T k σ = impulseHardGroup c T (k ∘ j) (σ ∘ j)
  apply propext (impulseHardGroup_equiv c T j k σ ?_)
  intro i hi
  cases h : e.symm i with
  | inl a => exact ⟨a, (congrArg e h).symm.trans (e.apply_symm_apply i)⟩
  | inr a =>
    have he : e (.inr a) = i := (congrArg e h).symm.trans (e.apply_symm_apply i)
    exact (not_le_of_gt hi (he ▸ hLow a)).elim

private theorem hardEnergy_compl (c : Constants) {n : ℕ} (I : Finset (Fin n)) (k : Shell n) :
    hardEnergy c Iᶜ k = Body.energy c k - hardEnergy c I k := by
  have h := Finset.sum_add_sum_compl I (fun i => frequency c (k i))
  exact eq_sub_of_add_eq' h

/-- Outside the high band, the frequency sum is exactly the complementary energy. -/
theorem impulseHardGroup_outsideSum (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) :
    (responseBandSums c (Ioi T) k).1 = Body.energy c k - hardEnergy c (impulseHardLegs c T k) k := by
  rw [← hardEnergy_compl]
  change (∑ i, if frequency c (k i) ∈ Ioi T then 0 else frequency c (k i)) = _
  rw [hardEnergy, impulseHardLegs, Finset.compl_filter, Finset.sum_filter]
  simp only [mem_Ioi, ite_not]

/-- An old hard witness is exactly the threshold-selected group when the
threshold lies between the complement cap and the hard fractions. -/
theorem responseOldHard_impulseHardGroup {C d T : ℝ} {n : ℕ} {k : Shell n} {σ : Spins n}
    (hEnergy : d/C ≤ Body.energy c k) (hHard : responseOldHardTest c C d k σ)
    (hLow : C*d^(2/5 : ℝ) ≤ T) (hHigh : T ≤ (1/10 : ℝ)*(d/C-C*d^(2/5 : ℝ))) :
    impulseHardGroup c T k σ ∧ (responseBandSums c (Ioi T) k).1 ≤ C*d^(2/5 : ℝ) := by
  obtain ⟨I, hCount, hLegs, hRest⟩ := hHard
  have hI : impulseHardLegs c T k = I := by
    ext i
    rw [impulseHardLegs_mem]
    constructor
    · intro hi
      by_contra hNot
      have hi' : i ∈ Iᶜ := Finset.mem_compl.mpr hNot
      have hOne : frequency c (k i) ≤ hardEnergy c Iᶜ k :=
        Finset.single_le_sum (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k j))) hi'
      rw [hardEnergy_compl] at hOne
      exact (not_le_of_gt hi) ((hOne.trans hRest).trans hLow)
    · intro hi
      exact (hHigh.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))).trans_lt (hLegs i hi).2.1
  constructor
  · rw [impulseHardGroup, hI]
    exact ⟨hCount, hLegs⟩
  · rw [impulseHardGroup_outsideSum, hI]
    exact hRest

end QG.Scalar.Dynamics.Radiation
