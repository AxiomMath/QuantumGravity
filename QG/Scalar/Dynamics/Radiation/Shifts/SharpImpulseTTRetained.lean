import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTPrices
import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage

/-! The hard TT projections on the original retained old and carrying rows. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Canonical.BodyPlacement
open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

private theorem maxTT_common_frequency {n : ℕ} {k : Shell n} {σ : Spins n}
    {I J : Set ℝ} (hI : ResponseMaxTTIn c I k σ) (hJ : ResponseMaxTTIn c J k σ) :
    ∃ e, e ∈ I ∧ e ∈ J := by
  obtain ⟨i, hi, hiI, hiMax⟩ := hI
  obtain ⟨j, hj, hjJ, hjMax⟩ := hJ
  rw [le_antisymm (hiMax j hj) (hjMax i hi)] at hjJ
  exact ⟨_, hiI, hjJ⟩

private theorem maxTT_mono {n : ℕ} {k : Shell n} {σ : Spins n}
    {I J : Set ℝ} (h : I ⊆ J) (hI : ResponseMaxTTIn c I k σ) :
    ResponseMaxTTIn c J k σ := by
  obtain ⟨i, hi, hiI, hiMax⟩ := hI
  exact ⟨i, hi, h hiI, hiMax⟩

/-- A uniform frequency ceiling for the physical annulus, valid for all
dilations at least one, with constants that depend only on the label band. -/
theorem impulseAnnulus_frequency_ceiling {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ b > (0 : ℝ), ∀ L ≥ (1 : ℝ), ∀ k ∈ impulseAnnulus δ R L, frequency c k ≤ b := by
  obtain ⟨_, _, C, hC, hBand⟩ := impulseAnnulus_log_enlargement hδ hR
  refine ⟨1 + c.length * C, by change 0 < 1 + c.length * C; unfold Constants.length; positivity,
    fun L hL k hk => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hTop : ‖k‖ ≤ C := by
    apply (hBand L hL hk).2.trans
    exact (div_le_iff₀ hL₀).2 (mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_le_sub_one_of_pos hL₀] : 1 + Real.log L ≤ L) hC.le)
  exact (mul_le_mul_of_nonneg_left hTop (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_left zero_le_one)

section Retained

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "row" => responseRetainedVector S C R₀ patch top order
set_option quotPrecheck false in
local notation "oldThreshold" => fun i : ResponseRetainedRow => ((2 : ℝ)^i.2.2)^(3/20 : ℝ)
set_option quotPrecheck false in
local notation "carrierStrip" => fun i : ResponseRetainedRow => ttWindow C (r i.2.1)

include hF in
private theorem tt_retained_support (v : x.H.E) (i : ResponseRetainedRow) :
    Supported x (row v i) (fun _ k σ => responseRetainedTest c C R₀ patch i k σ) := by
  intro n
  rw [hF]
  filter_upwards [(responseRetainedObservable c C R₀ patch).event S _
    (responseRetainedEvent_measurable top order i) v n] with k hk σ hσ
  have h := hk σ
  change S.wave n (row v i) k σ = _ at h
  split_ifs at h with he
  · exact (responseRetainedEvent_test top order i he).2
  · exact (hσ h).elim

include hF in
private theorem tt_retained_zero {P : ∀ n, Shell n → Spins n → Prop} {v : x.H.E}
    (hv : Supported x v P) (i : ResponseRetainedRow)
    (hApart : ∀ n k σ, P n k σ → ¬ responseRetainedTest c C R₀ patch i k σ) : row v i = 0 := by
  apply ((responseRetainedObservable c C R₀ patch).event_zero_iff S
    (responseRetainedEvent_measurable top order i) v).2
  intro n
  have h := hv n
  rw [hF] at h
  filter_upwards [h] with k hk σ he
  by_contra hne
  exact hApart n k σ (hk σ hne) (responseRetainedEvent_test top order i he).2

private theorem tt_retained_old_test {i : ResponseRetainedRow} (hi : i.1 ≠ 2)
    {n : ℕ} {k : Shell n} {σ : Spins n} (h : responseRetainedTest c C R₀ patch i k σ) :
    ¬ ResponseMaxTTIn c (Ioi (oldThreshold i)) k σ := by
  simp only [responseRetainedTest, hi, ite_false] at h
  obtain ⟨_, _, _, _, hTT, _⟩ := h
  exact hTT

private theorem tt_retained_carrier_test {i : ResponseRetainedRow} (hi : i.1 = 2)
    {n : ℕ} {k : Shell n} {σ : Spins n} (h : responseRetainedTest c C R₀ patch i k σ) :
    ResponseMaxTTIn c (carrierStrip i) k σ := by
  simp only [responseRetainedTest, hi, ite_true] at h
  obtain ⟨_, _, _, _, _, _, hTT, _⟩ := h
  exact hTT

variable (a : Shear c) (B : WhiteBasis)
    {δ R L : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)

local notation "U" => a.W S B (dilate L ((L*t) • f))

include hF hδ hR hL hf hBand

/-- The old rows keep the absence of TT particles above their original cutoff
through both orientations of the cut impulse, including the empty TT sector. -/
theorem shifted_impulse_retained_old (v : x.H.E) {i : ResponseRetainedRow} (hi : i.1 ≠ 2)
    (hActive : ∀ k ∈ impulseAnnulus δ R L, frequency c k ≤ oldThreshold i) :
    Supported x (U (row v i)) (fun _ k σ => ¬ ResponseMaxTTIn c (Ioi (oldThreshold i)) k σ) ∧
    Supported x ((U).symm (row v i)) (fun _ k σ => ¬ ResponseMaxTTIn c (Ioi (oldThreshold i)) k σ) := by
  have hSupp : Supported x (row v i)
      (fun _ k σ => (ResponseMaxTTIn c (Ioi (oldThreshold i)) k σ ↔ False)) := by
    intro n
    exact (tt_retained_support S hF C R₀ patch top order v i n).mono fun k hk σ hσ =>
      iff_false_intro (tt_retained_old_test C R₀ patch hi (hk σ hσ))
  have h := shifted_impulse_maxTT_support a S hF B hδ hR hL hf hBand t measurableSet_Ioi
    (fun k hk e he => (hActive k hk).trans_lt he) False hSupp
  simpa only [iff_false] using h

/-- The original carrying price supplies the same maximum strip through
both orientations of the cut impulse. -/
theorem shifted_impulse_retained_carrier (v : x.H.E) {i : ResponseRetainedRow} (hi : i.1 = 2)
    (hActive : ∀ k ∈ impulseAnnulus δ R L, ∀ e ∈ carrierStrip i, frequency c k < e) :
    Supported x (U (row v i)) (fun _ k σ => ResponseMaxTTIn c (carrierStrip i) k σ) ∧
    Supported x ((U).symm (row v i)) (fun _ k σ => ResponseMaxTTIn c (carrierStrip i) k σ) := by
  have hSupp : Supported x (row v i) (fun _ k σ => (ResponseMaxTTIn c (carrierStrip i) k σ ↔ True)) := by
    intro n
    exact (tt_retained_support S hF C R₀ patch top order v i n).mono fun k hk σ hσ =>
      iff_true_intro (tt_retained_carrier_test C R₀ patch hi (hk σ hσ))
  have h := shifted_impulse_maxTT_support a S hF B hδ hR hL hf hBand t (I := carrierStrip i) measurableSet_Icc
    hActive True hSupp
  simpa only [iff_true] using h

/-- Projection onto a carrying row of noncomparable price vanishes in
both impulse orientations, on the actual retained spectral vectors. -/
theorem shifted_impulse_retained_carry_separated (v : x.H.E) {i j : ResponseRetainedRow}
    (hi : i.1 = 2) (hj : j.1 = 2) (hC : 1 ≤ C)
    (hri : Real.exp 1 ≤ r i.2.1) (hrj : Real.exp 1 ≤ r j.2.1)
    (hApart : ¬ (r i.2.1 ≤ C^4 * r j.2.1 ∧ r j.2.1 ≤ C^4 * r i.2.1))
    (hActive : ∀ k ∈ impulseAnnulus δ R L, ∀ e ∈ carrierStrip i, frequency c k < e) :
    row (U (row v i)) j = 0 ∧ row ((U).symm (row v i)) j = 0 := by
  obtain ⟨hFwd, hRev⟩ := shifted_impulse_retained_carrier S hF C R₀ patch top order
    a B hδ hR hL hf hBand t v hi hActive
  have hDisjoint {n : ℕ} {k : Shell n} {σ : Spins n}
      (hI : ResponseMaxTTIn c (carrierStrip i) k σ) : ¬ responseRetainedTest c C R₀ patch j k σ := by
    intro ht
    obtain ⟨_, heI, heJ⟩ := maxTT_common_frequency hI (tt_retained_carrier_test C R₀ patch hj ht)
    exact hApart (impulse_ttWindow_comparable hC hri hrj heI heJ)
  exact ⟨tt_retained_zero S hF C R₀ patch top order hFwd j (fun _ _ _ => hDisjoint),
    tt_retained_zero S hF C R₀ patch top order hRev j (fun _ _ _ => hDisjoint)⟩

/-- When the carried strip lies above the old cutoff, the two classes of
retained projections exclude each other through the kick and its adjoint. -/
theorem shifted_impulse_retained_old_carry (v : x.H.E) {i j : ResponseRetainedRow}
    (hi : i.1 ≠ 2) (hj : j.1 = 2)
    (hGap : ∀ e ∈ carrierStrip j, oldThreshold i < e)
    (hActive : ∀ k ∈ impulseAnnulus δ R L, frequency c k ≤ oldThreshold i) :
    (row (U (row v i)) j = 0 ∧ row ((U).symm (row v i)) j = 0) ∧
    (row (U (row v j)) i = 0 ∧ row ((U).symm (row v j)) i = 0) := by
  obtain ⟨hOld, hOldRev⟩ := shifted_impulse_retained_old S hF C R₀ patch top order
    a B hδ hR hL hf hBand t v hi hActive
  obtain ⟨hCarry, hCarryRev⟩ := shifted_impulse_retained_carrier S hF C R₀ patch top order
    a B hδ hR hL hf hBand t v hj (fun k hk e he => (hActive k hk).trans_lt (hGap e he))
  have hOldCarry {n : ℕ} {k : Shell n} {σ : Spins n}
      (hOld : ¬ ResponseMaxTTIn c (Ioi (oldThreshold i)) k σ) :
      ¬ responseRetainedTest c C R₀ patch j k σ :=
    fun ht => hOld (maxTT_mono hGap (tt_retained_carrier_test C R₀ patch hj ht))
  have hCarryOld {n : ℕ} {k : Shell n} {σ : Spins n}
      (hCarry : ResponseMaxTTIn c (carrierStrip j) k σ) :
      ¬ responseRetainedTest c C R₀ patch i k σ :=
    fun ht => tt_retained_old_test C R₀ patch hi ht (maxTT_mono hGap hCarry)
  exact ⟨⟨tt_retained_zero S hF C R₀ patch top order hOld j (fun _ _ _ => hOldCarry),
      tt_retained_zero S hF C R₀ patch top order hOldRev j (fun _ _ _ => hOldCarry)⟩,
    ⟨tt_retained_zero S hF C R₀ patch top order hCarry i (fun _ _ _ => hCarryOld),
      tt_retained_zero S hF C R₀ patch top order hCarryRev i (fun _ _ _ => hCarryOld)⟩⟩

/-- Widening the old dyad by a fixed factor times the three-halves power of
the carrying dyad still excludes both cross-projections at sufficiently
large carrying dyads. The price floor comes from the retained row test. -/
theorem shifted_impulse_retained_old_carry_widened {A : ℝ} (hA : 0 < A) (hC : 1 ≤ C) :
    ∃ u₀ : ℝ, ∀ (v : x.H.E) {i j : ResponseRetainedRow}, i.1 ≠ 2 → j.1 = 2 →
      u₀ ≤ (2 : ℝ)^j.2.2 → (2 : ℝ)^i.2.2 ≤ A * ((2 : ℝ)^j.2.2)^(3/2 : ℝ) →
      (∀ k ∈ impulseAnnulus δ R L, frequency c k ≤ oldThreshold i) →
      (row (U (row v i)) j = 0 ∧ row ((U).symm (row v i)) j = 0) ∧
      (row (U (row v j)) i = 0 ∧ row ((U).symm (row v j)) i = 0) := by
  obtain ⟨u₀, hPrice⟩ := eventually_atTop.mp (impulse_ttWindow_old_gap hC hA)
  refine ⟨u₀, fun v i j hi hj hu hdu hActive => ?_⟩
  by_cases h : 1 < r j.2.1 ∧ ((2 : ℝ)^j.2.2)^(3/5 : ℝ) ≤ C * r j.2.1
  · have hGap := hPrice _ hu (show 0 ≤ (2:ℝ)^i.2.2 by positivity) hdu h.1 h.2
    exact shifted_impulse_retained_old_carry S hF C R₀ patch top order a B
      hδ hR hL hf hBand t v hi hj (fun _ he => hGap.trans_le he.1) hActive
  · have hz (w : x.H.E) : row w j = 0 := by
      apply tt_retained_zero S hF C R₀ patch top order (P := fun _ _ _ => True)
        (v := w) (fun _ => Eventually.of_forall fun _ _ _ => trivial) j
      intro n k σ _ ht
      simp only [responseRetainedTest, hj, ite_true] at ht
      exact h ⟨ht.2.1, ht.2.2.1⟩
    refine ⟨⟨hz _, hz _⟩, ?_⟩
    simp only [hz v, map_zero]
    simp only [responseRetainedVector, map_zero, and_self]

end Retained

end QG.Scalar.Dynamics.Radiation
