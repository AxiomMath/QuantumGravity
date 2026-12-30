import QG.Scalar.BlackHoles.Binding.Occupation.NativeAmbient

/-! The fine-label row reference on a schedule before choosing a placement. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (massRange)

namespace QG.Scalar.Integration.RegisteredLineReference

open QG.Scalar.Binding.NativeAmbient (Row encode)

set_option autoImplicit false

variable (s : Schedule)

private def grid (j : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (∃ k : ℤ, p.1 = (k : ℝ) * weight s j) ∧
    ∃ n : ℕ, p.2 = (n : ℝ) * s.ζ j ∧ p.2 ≤ 1/8}

private theorem grid_countable (j : ℕ) : (grid s j).Countable := by
  apply (Set.countable_range (fun a : ℤ × ℕ =>
    ((a.1 : ℝ) * weight s j, (a.2 : ℝ) * s.ζ j))).mono
  rintro ⟨b, z⟩ ⟨_, ⟨k, hk⟩, n, hn, _⟩
  exact ⟨(k, n), Prod.ext hk.symm hn.symm⟩

/-- The tag cut checks the key on the dyad printed on the tag. -/
def tags : Set Tag := {l | (BH.total l, l.2.2.1) ∈ grid s l.1}

theorem tags_measurable : MeasurableSet (tags s) := by
  let key : Tag → ℝ × ℝ := fun l => (BH.total l, l.2.2.1)
  have hm : Measurable key := by unfold key BH.total; fun_prop
  have h : tags s = ⋃ j : ℕ, {l : Tag | l.1 = j} ∩ key ⁻¹' grid s j := by
    ext l
    simp only [tags, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨l.1, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  rw [h]
  exact MeasurableSet.iUnion fun j =>
    (measurable_fst (measurableSet_singleton j)).inter (hm (grid_countable s j).measurableSet)

/-- Positive lattice mass and capped lattice delay, with the aperture on high dyads. -/
def Eligible (j : ℕ) (b z : ℝ) : Prop :=
  (b, z) ∈ grid s j ∧ (10 ≤ j → b ∈ massRange j)

theorem eligible_iff (l : Tag) :
    Eligible s l.1 (BH.total l) l.2.2.1 ↔ l ∈ tags s ∧ l ∈ QG.Scalar.Binding.NativeWindow.window :=
  Iff.rfl

theorem eligible_of_massRange {j : ℕ} {b z : ℝ}
    (hb : b ∈ massRange j) (hm : ∃ k : ℤ, b = (k : ℝ) * weight s j ∧ 0 < b)
    (hz : ∃ n : ℕ, z = (n : ℝ) * s.ζ j ∧ z ≤ 1/8) : Eligible s j b z := by
  obtain ⟨k, hk, hpos⟩ := hm
  exact ⟨⟨hpos, ⟨k, hk⟩, hz⟩, fun _ => hb⟩

private abbrev Key := Σ j : ℕ, {p : ℝ × ℝ // Eligible s j p.1 p.2}

private instance key_countable : Countable (Key s) := by
  let (j : ℕ) : Countable {p : ℝ × ℝ // Eligible s j p.1 p.2} :=
    ((grid_countable s j).mono (show {p | Eligible s j p.1 p.2} ⊆ grid s j
      from fun _ hp => hp.1)).to_subtype
  infer_instance

variable (σ : ℕ → ℝ → ℝ → Measure Row)

private def rowSum : Measure Front.Fine :=
  Measure.sum fun k : Key s => (σ k.1 k.2.val.1 k.2.val.2).map (encode k.1 k.2.val.1 k.2.val.2)

private theorem rowSum_sfinite (hσ : ∀ j b z, Eligible s j b z → SFinite (σ j b z)) :
    SFinite (rowSum s σ) := by
  let (k : Key s) : SFinite (σ k.1 k.2.val.1 k.2.val.2) := hσ _ _ _ k.2.property
  unfold rowSum
  infer_instance

variable (hσ : ∀ j b z, Eligible s j b z → SFinite (σ j b z))

/-- A finite measure equivalent to the sum of all eligible encoded rows. -/
def ambient : Measure Front.Fine :=
  letI := rowSum_sfinite s σ hσ
  (exists_isFiniteMeasure_absolutelyContinuous (rowSum s σ)).choose

private theorem ambient_spec :
    IsFiniteMeasure (ambient s σ hσ) ∧ rowSum s σ ≪ ambient s σ hσ ∧
      ambient s σ hσ ≪ rowSum s σ := by
  let := rowSum_sfinite s σ hσ
  exact (exists_isFiniteMeasure_absolutelyContinuous (rowSum s σ)).choose_spec

instance ambient_finite : IsFiniteMeasure (ambient s σ hσ) := (ambient_spec s σ hσ).1

theorem ambient_row_dominated {j : ℕ} {b z : ℝ} (hk : Eligible s j b z) :
    (σ j b z).map (encode j b z) ≪ ambient s σ hσ := by
  have h : (σ j b z).map (encode j b z) ≤ rowSum s σ :=
    Measure.le_sum
      (fun k : Key s => (σ k.1 k.2.val.1 k.2.val.2).map (encode k.1 k.2.val.1 k.2.val.2))
      ⟨j, ⟨(b, z), hk⟩⟩
  exact (Measure.absolutelyContinuous_of_le h).trans (ambient_spec s σ hσ).2.1

/-- Round up to the mass lattice on each dyad, using zero delay. -/
theorem exists_eligible_on_dyad (j : ℕ) : ∃ b ∈ Icc (r j) (2 * r j), Eligible s j b 0 := by
  have hr : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hr' : 0 < r j := zero_lt_one.trans_le hr
  have hw : 0 < weight s j := by unfold BH.weight gain; positivity
  have hwle : weight s j ≤ r j := by
    unfold BH.weight gain
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr'.le]
    calc
      _ ≤ r j ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by
        push_cast
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (s.m j)]))
      _ = r j := Real.rpow_one _
  let k : ℤ := ⌈r j / weight s j⌉
  let b : ℝ := (k : ℝ) * weight s j
  have hlo : r j ≤ b := (div_le_iff₀ hw).mp (Int.le_ceil _)
  have hhi : b ≤ 2 * r j := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (r j / weight s j)) hw
    rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
    change b < r j + weight s j at h
    linarith
  have hb : b ∈ massRange j := by
    change 0.45 * r j ≤ b ∧ b ≤ 2.1 * r j
    constructor <;> linarith
  exact ⟨b, ⟨hlo, hhi⟩, eligible_of_massRange s hb ⟨k, rfl, hr'.trans_le hlo⟩
    ⟨0, by simp, by norm_num⟩⟩

end QG.Scalar.Integration.RegisteredLineReference
