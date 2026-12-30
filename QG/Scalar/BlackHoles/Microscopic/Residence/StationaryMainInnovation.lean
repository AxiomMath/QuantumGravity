import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassTruncation
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryContactExponential
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathExponential

/-! The actual stationary main-list innovations on the original strict
tree, with a zero increment after leaving the main list. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal BigOperators

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open MainMassDrift MainMassTruncation StrictHaarTree
open private clippedDebit_bounded from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassTruncation
open private childWord installed sourceEdgeMatrix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private survivalSubstochastic from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
open private ρuniform ρuniform_pos ρuniform_trace from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "T" => upperTree A root
local notation "gate" => installed A (F := F) (identityData (initial := initial) G) E
local notation "edge" => sourceEdgeMatrix A (F := F) G E

/-- The clipped signed innovation of the child word on the literal
main list, stopped once its parent has left that list. -/
def mainInnovation (C : ℝ) (i : ℕ) (v : (T).Node (i+1)) : ℝ :=
  let u := (T).parent i v
  let m := ((T).level i u).val
  if main d m then centeredClippedDebit gate m s.2.1 C (childWord A root i u ⟨v, rfl⟩).val else 0

/-- Literal clipping at a main-list row. The cutoff is fixed in advance
and a reached low-list word cannot trigger this event. -/
def mainClipEvent (C : ℝ) (i : ℕ) (v : (T).Node (i+1)) : Prop :=
  let u := (T).parent i v
  main d ((T).level i u).val ∧ C < scaledDebit s s.2.1 (childWord A root i u ⟨v, rfl⟩).val

/-- On the original strict tree each stopped centered row has the
Hoeffding budget of the full rounded conditional contact. -/
theorem mainInnovation_row_exponential (hs : 0 ≤ spacing s) (hM : 0 ≤ s.2.1) {C : ℝ} (hC : 0 ≤ C)
    (i : ℕ) (u : (T).Node i) (θ : ℝ) :
    (∑ v : (T).Child i u, survivalWordProbability A root (F := F) G E i u v *
      Real.exp (θ * mainInnovation A root (F := F) G E C i v.val)) ≤ Real.exp ((C/2)^2 * θ^2/2) := by
  let m := ((T).level i u).val
  have hword (v : (T).Child i u) :
      mainInnovation A root (F := F) G E C i v.val =
        if main d m then centeredClippedDebit gate m s.2.1 C (childWord A root i u v).val else 0 := by
    rcases v with ⟨v, hv⟩
    subst u
    rfl
  simp_rw [hword]
  by_cases hm : main d m
  · simp_rw [ite_eq_left hm, centeredClippedDebit]
    have h := survivalRow_centered_exponential_le A root (F := F) G E i u
      (fun α => -clippedDebit s s.2.1 C α) (neg_nonpos.mpr hC) (fun α => by
        obtain ⟨hl, hr⟩ := clippedDebit_bounded hs hM hC α
        exact ⟨neg_le_neg hr, neg_nonpos.mpr hl⟩) θ
    have hb : (∑' α, IdleLaw.transition gate m α * -clippedDebit s s.2.1 C α) =
        -clippedMean gate m s.2.1 C := by
      simp_rw [mul_neg, tsum_neg, clippedMean, mul_comm (IdleLaw.transition gate m _)]
    change (∑ v : (T).Child i u, survivalWordProbability A root (F := F) G E i u v *
        Real.exp (θ * (-clippedDebit s s.2.1 C (childWord A root i u v).val -
          ∑' α, IdleLaw.transition gate m α * -clippedDebit s s.2.1 C α))) ≤
          Real.exp (((0 - -C) / 2) ^ 2 * θ ^ 2 / 2) at h
    simpa only [hb, sub_neg_eq_add, zero_sub, neg_neg, neg_add_eq_sub, zero_add] using h
  · simp only [ite_eq_right hm, mul_zero, Real.exp_zero, mul_one]
    exact (((T).row edge (survivalSubstochastic A root (F := F) G E) i u).probability_sum_le_one).trans
      (Real.one_le_exp (by positivity))

/-- The upper bound for a clipping event transfers to the original
retained row by the injective child word map. -/
theorem mainClipEvent_row_le {C η : ℝ} (hη : 0 ≤ η) (i : ℕ) (u : (T).Node i)
    (hprob : ∀ m, main d m → upperDebitProbability gate m s.2.1 C ≤ ENNReal.ofReal η) :
    (∑ v : (T).Child i u, if mainClipEvent A root C i v.val then
      survivalWordProbability A root (F := F) G E i u v else 0) ≤ η := by
  let m := ((T).level i u).val
  have hword (v : (T).Child i u) : mainClipEvent A root C i v.val ↔
      main d m ∧ C < scaledDebit s s.2.1 (childWord A root i u v).val := by
    rcases v with ⟨v, hv⟩
    subst u
    rfl
  simp_rw [hword, survivalWordProbability_eq_transition]
  by_cases hm : main d m
  · simp only [hm, true_and]
    apply (ENNReal.ofReal_le_ofReal_iff hη).mp
    rw [ENNReal.ofReal_sum_of_nonneg]
    · let word : (T).Child i u ↪ IdleLaw.Word := (childWord A root i u).trans ⟨Subtype.val, Subtype.val_injective⟩
      let p (α : IdleLaw.Word) : ℝ≥0∞ := if C < scaledDebit s s.2.1 α then
        ENNReal.ofReal (IdleLaw.transition gate m α) else 0
      have he : upperDebitProbability gate m s.2.1 C = ∑' α, p α := by
        unfold upperDebitProbability upperDebitIndicator
        apply tsum_congr
        intro α
        by_cases h : C < scaledDebit s s.2.1 α <;> simp [p, h]
      calc
        _ = ∑ v : (T).Child i u, p (word v) := Finset.sum_congr rfl fun v _ => by
          change ENNReal.ofReal (if C < scaledDebit s s.2.1 (word v) then
            IdleLaw.transition gate m (word v) else 0) = p (word v)
          by_cases h : C < scaledDebit s s.2.1 (word v) <;> simp only [p, h, ite_true, ite_false, ENNReal.ofReal_zero]
        _ = ∑ α ∈ Finset.univ.map word, p α := (Finset.sum_map _ _ _).symm
        _ ≤ _ := (ENNReal.sum_le_tsum _).trans (he ▸ hprob m hm)
    · intro v _
      split_ifs
      · unfold IdleLaw.transition
        positivity
      · exact le_rfl
  · simp [hm, hη]

/-- Rapid innovation tails apply directly to the normalized Haar Born
law on the original strict survivor tree. `sign = -1` yields the lower
excursions with the same constant. -/
theorem mainInnovation_max_mean_le (hs : 0 ≤ spacing s) (hM : 0 ≤ s.2.1) {C : ℝ} (hC : 0 ≤ C)
    (N : ℕ) {θ ε sign : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) (hsign : sign ^ 2 = 1) :
    (∫ U, ∑ v : (T).Node N,
      if ε ≤ innovationMax T (fun i v => sign * mainInnovation A root (F := F) G E C i v) N v then
        (T).mass edge (ρuniform (dimension d root.val)) N v U else 0
      ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤
      Real.exp (N * ((C/2)^2 * θ^2/2) - θ * ε) := by
  apply innovationMax_mean_le T edge (survivalSubstochastic A root (F := F) G E)
    (ρuniform_pos _) (ρuniform_trace _ (dimension_pos d _)) N _ hθ (by positivity) hε
  intro i _ u
  simp only [← mul_assoc]
  have h := mainInnovation_row_exponential A root (F := F) G E hs hM hC i u (θ * sign)
  rwa [mul_pow, hsign, mul_one] at h

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
