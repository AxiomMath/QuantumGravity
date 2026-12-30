import QG.Scalar.BlackHoles.Binding.Occupation.NativeWindow

/-! An ambient measure for all native incidence rows, chosen before any placement. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (massRange)
open QG.Scalar.Barriers (incidentFrontMeasure)

namespace QG.Scalar.Binding.NativeAmbient

open private clockKeys clockKeys_countable from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} (B : QG.Canonical.BH.System w f J F)

/-- Origin shift, centre, permanent flag, sample flag, and signed prompt. -/
abbrev Row := ℝ × Space3 × Bool × Bool × Front.Readout

/-- The two tag flags agree for the unreversed physical spatial row. -/
def encode (j : ℕ) (b z : ℝ) (u : Row) : Front.Fine :=
  ((j, b, z, u.1, u.2.1, u.2.2.1, u.2.2.1), u.2.2.2)

theorem encode_measurable (j : ℕ) (b z : ℝ) : Measurable (encode j b z) := by
  unfold encode
  fun_prop

/-- A key on the native grid within the window. The window keeps all low dyads. -/
def Eligible (j : ℕ) (b z : ℝ) : Prop :=
  (0 < b ∧ (∃ k : ℤ, b = (k : ℝ) * weight B.clock.s j) ∧
    (∃ n : ℕ, z = (n : ℝ) * B.clock.s.ζ j ∧ z ≤ 1/8)) ∧
  (10 ≤ j → b ∈ massRange j)

theorem eligible_of_massRange {j : ℕ} {b z : ℝ}
    (hb : b ∈ massRange j) (hm : ∃ k : ℤ, b = (k : ℝ) * weight B.clock.s j ∧ 0 < b)
    (hz : ∃ n : ℕ, z = (n : ℝ) * B.clock.s.ζ j ∧ z ≤ 1/8) : Eligible B j b z := by
  obtain ⟨k, hk, hpos⟩ := hm
  exact ⟨⟨hpos, ⟨k, hk⟩, hz⟩, fun _ => hb⟩

theorem eligible_iff {j : ℕ} {b z : ℝ} (u : Row) :
    Eligible B j b z ↔ (encode j b z u).1 ∈ NativeFront.tags B ∧
      (encode j b z u).1 ∈ NativeWindow.window := Iff.rfl

private abbrev Key := Σ j : ℕ, {p : ℝ × ℝ // Eligible B j p.1 p.2}

private instance key_countable : Countable (Key B) := by
  let (j : ℕ) : Countable {p : ℝ × ℝ // Eligible B j p.1 p.2} :=
    ((clockKeys_countable B j).mono (show {p | Eligible B j p.1 p.2} ⊆ clockKeys B j
      from fun _ hp => hp.1)).to_subtype
  infer_instance

variable (σ : ℕ → ℝ → ℝ → Measure Row)

/-- Add the pushforwards of all admissible rows on their original fine tags. -/
def rowSum : Measure Front.Fine :=
  Measure.sum fun k : Key B => (σ k.1 k.2.val.1 k.2.val.2).map (encode k.1 k.2.val.1 k.2.val.2)

private theorem row_le_sum {j : ℕ} {b z : ℝ} (hk : Eligible B j b z) :
    (σ j b z).map (encode j b z) ≤ rowSum B σ := by
  unfold rowSum
  exact Measure.le_sum
    (fun k : Key B => (σ k.1 k.2.val.1 k.2.val.2).map (encode k.1 k.2.val.1 k.2.val.2))
    ⟨j, ⟨(b, z), hk⟩⟩

private theorem rowSum_sfinite (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z)) :
    SFinite (rowSum B σ) := by
  let (k : Key B) : SFinite (σ k.1 k.2.val.1 k.2.val.2) := hσ _ _ _ k.2.property
  unfold rowSum
  infer_instance

variable (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))

/-- A finite reference measure equivalent to the sum, for any s-finite eligible row laws. -/
def ambient : Measure Front.Fine :=
  letI := rowSum_sfinite B σ hσ
  (exists_isFiniteMeasure_absolutelyContinuous (rowSum B σ)).choose

theorem ambient_spec :
    IsFiniteMeasure (ambient B σ hσ) ∧ rowSum B σ ≪ ambient B σ hσ ∧
      ambient B σ hσ ≪ rowSum B σ := by
  let := rowSum_sfinite B σ hσ
  exact (exists_isFiniteMeasure_absolutelyContinuous (rowSum B σ)).choose_spec

instance ambient_finite : IsFiniteMeasure (ambient B σ hσ) := (ambient_spec B σ hσ).1

theorem row_dominated {j : ℕ} {b z : ℝ} (hk : Eligible B j b z) :
    (σ j b z).map (encode j b z) ≪ ambient B σ hσ :=
  (Measure.absolutelyContinuous_of_le (row_le_sum B σ hk)).trans (ambient_spec B σ hσ).2.1

private theorem row_ae {j : ℕ} {b z : ℝ} {S : Set Tag} (hS : MeasurableSet S)
    (h : ∀ u, (encode j b z u).1 ∈ S) : ∀ᵐ q ∂(σ j b z).map (encode j b z), q.1 ∈ S :=
  (ae_map_iff (encode_measurable j b z).aemeasurable (measurable_fst hS)).mpr (ae_of_all _ h)

/-- Both support cuts in the anchor preserve domination of each eligible row. -/
theorem row_anchor_dominated (a : QG.Canonical.BH.Inputs B) {j : ℕ} {b z : ℝ}
    (hk : Eligible B j b z) : (σ j b z).map (encode j b z) ≪
      NativeWindow.anchor a (ambient B σ hσ) := by
  have ha := (row_dominated B σ hσ hk).trans (Measure.absolutelyContinuous_of_le
    (show ambient B σ hσ ≤ incidentFrontMeasure a + ambient B σ hσ from Measure.le_add_left le_rfl))
  have htag := row_ae σ (NativeFront.tags_measurable B) fun u => ((eligible_iff B u).mp hk).1
  have hwin := row_ae σ NativeWindow.window_measurable fun u => ((eligible_iff B u).mp hk).2
  have h := (NativeFront.carrier_dominates ha htag).restrict (Prod.fst ⁻¹' NativeWindow.window)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂(σ j b z).map (encode j b z),
    q ∈ Prod.fst ⁻¹' NativeWindow.window from hwin)] at h
  exact h

/-- Rounding up to the mass lattice gives an eligible key on every dyad, with zero delay. -/
theorem exists_eligible_on_dyad (j : ℕ) : ∃ b ∈ Icc (r j) (2 * r j), Eligible B j b 0 := by
  let s := B.clock.s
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
  exact ⟨b, ⟨hlo, hhi⟩, eligible_of_massRange B hb ⟨k, rfl, hr'.trans_le hlo⟩
    ⟨0, by simp, by norm_num⟩⟩

private theorem row_dyad_pos (j : ℕ) (b z : ℝ) (h : σ j b z ≠ 0) :
    0 < ((σ j b z).map (encode j b z)) {q : Front.Fine | q.1.1 = j} := by
  have hmeas : MeasurableSet {q : Front.Fine | q.1.1 = j} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
  have hpre : encode j b z ⁻¹' {q : Front.Fine | q.1.1 = j} = univ := by
    ext u
    simp [encode]
  rw [Measure.map_apply (encode_measurable j b z) hmeas, hpre]
  exact Measure.measure_univ_pos.mpr h

theorem ambient_dyad_pos (hne : ∀ j b z, Eligible B j b z → σ j b z ≠ 0) (j : ℕ) :
    0 < ambient B σ hσ {q : Front.Fine | q.1.1 = j} := by
  obtain ⟨b, _, hk⟩ := exists_eligible_on_dyad B j
  exact pos_iff_ne_zero.mpr fun h =>
    (row_dyad_pos σ j b 0 (hne j b 0 hk)).ne' (row_dominated B σ hσ hk h)

theorem anchor_dyad_pos (a : QG.Canonical.BH.Inputs B)
    (hne : ∀ j b z, Eligible B j b z → σ j b z ≠ 0) (j : ℕ) :
    0 < NativeWindow.anchor a (ambient B σ hσ) {q : Front.Fine | q.1.1 = j} := by
  obtain ⟨b, _, hk⟩ := exists_eligible_on_dyad B j
  exact pos_iff_ne_zero.mpr fun h =>
    (row_dyad_pos σ j b 0 (hne j b 0 hk)).ne' (row_anchor_dominated B σ hσ a hk h)

end QG.Scalar.Binding.NativeAmbient
