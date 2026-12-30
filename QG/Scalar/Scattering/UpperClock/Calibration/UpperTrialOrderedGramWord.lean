import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWickSmallBudget

/-! The ordered soft operation with the explicit physical removal
representatives of both energy insertions. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  trialOrderedLegWidth trialOrderedLegWidth_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 1 ≤ r) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18)
    (p H : ℝ[X]) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)

local notation "height" => trialOrderedHeight b
local notation "β" => trialOrderedGuard a j
local notation "γ" => trialOrderedDamping j
local notation "δ" => trialOrderedBiasCorrection j
local notation "M[" hq "]" => trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps
local notation "J" => trialOrderedRead x F j 1 r height (trialOrderedSineSymbol a) 1

private def trialOrderedOneGram {q : ℝ} (hq : 1 ≤ q) : Op x.H :=
  trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)

private def trialOrderedReserveGram {q : ℝ} (hq : 1 ≤ q) : Op x.H :=
  trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
    ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
    (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hb' (omega c 1 k)).1).trans_le
      (trialReserveWeight_bound hj hb hb' (omega c 1 k)).2)

local notation "E₀[" hq "]" => trialOrderedOneGram x F j hj ha hr L hL hq
local notation "Eν[" hq "]" => trialOrderedReserveGram x F j hj ha hr hb hb' L hL hq

/-- Each ordered copy uses its own biased mass, slack gate and lower
edge. Both inserted rows are taken in full Cartesian occupation measure. -/
def trialOrderedGramCopy {q : ℝ} (hq : 1 ≤ q) : Op x.H :=
  trialOrderedEnergyCopy x F j q r height a H δ γ β M[hq] E₀[hq] Eν[hq]

local notation "T[" hq "]" => trialOrderedGramCopy x F j hj ha hr hb hb' p H L hL ps hq

/-- The first lower edge supplies the exterior sine in the signed word. -/
def trialOrderedGramSoft : Op x.H :=
  movingOrderedWait_soft J T[show 1 ≤ (1 : ℝ) from le_rfl] T[show 1 ≤ (2 : ℝ) by norm_num]

set_option maxHeartbeats 1400000 in
private theorem trialOrderedGramCopy_spec {q : ℝ} (hq : 1 ≤ q) (hp₀ : p.eval 0 = 0)
    (ϑ : Canonical.LogMass.Cutoff) {C D B : ℝ} (hD : 0 ≤ D)
    (hB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound height a ≤ B)
    (hC : ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C)
    (hp : ∀ t ∈ Icc (-C) C, |p.eval t| ≤ D)
    (hH : ∀ t ∈ Icc (-B) B, H.eval t ∈ Icc (0 : ℝ) 1) :
    let T := T[hq]
    IsSelfAdjoint T ∧ decaysOnFree x T ∧
      (∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
      ‖T‖ ≤ c.mass⁻¹ ^ 2 * ((1+|δ|+|γ|)*D + |β| * (4*c.mass*a)^3 + b⁻¹ * (4*c.mass*a)^3) := by
  intro T
  obtain ⟨hm, hmD, hmF⟩ := trialOrderedPhysicalMass_spec x F j hj ha hq hr p hp₀ L hL β ps ϑ hD hC hp
  obtain ⟨h₀, h₀c, h₀f⟩ := trialStagePhysicalWeightedGram_spec x F j hj ha hq hr L hL
    (w := fun _ => 1) (W := 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩) ϑ
  obtain ⟨hν, hνc, hνf⟩ := trialStagePhysicalWeightedGram_spec x F j hj ha hq hr L hL
    ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
    (fun k => trialReserveWeight_bound hj hb hb' (omega c 1 k)) ϑ
  obtain ⟨h₀B, hνB⟩ := trialStagePhysicalWeightedGram_pair_bound x F j hj ha hq hr L hL hb hb'
  have h := trialOrderedEnergyCopy_spec x F j q r height a ha (zero_lt_one.trans_le hr)
    H δ γ β hm h₀ hν hmF h₀f hνf hmD hB hH
  refine ⟨h.1, h.2.2, ?_, h.2.1.trans ?_⟩
  · intro V hV
    exact trialOrderedEnergyCopy_charge x F j q r height a ha (zero_lt_one.trans_le hr)
      H δ γ β hm hV (trialOrderedPhysicalMass_charge x F j hj ha hq hr p L hL β ps ϑ hV)
      (h₀c V hV) (hνc V hV)
  · exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₀B (abs_nonneg _))) hνB) (sq_nonneg _)

set_option maxHeartbeats 1400000 in
/-- Both compressed physical copies and the first-edge sine preserve
spatial charge and the two free limits, with the stated uniform bound. -/
theorem trialOrderedGramSoft_spec (hp₀ : p.eval 0 = 0) (ϑ : Canonical.LogMass.Cutoff)
    {C D B : ℝ} (hD : 0 ≤ D) (hB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound height a ≤ B)
    (hC : ∀ q, q = 1 ∨ q = 2 → ∀ hq : 1 ≤ q,
      ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C)
    (hp : ∀ t ∈ Icc (-C) C, |p.eval t| ≤ D)
    (hH : ∀ t ∈ Icc (-B) B, H.eval t ∈ Icc (0 : ℝ) 1) :
    let T := trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps
    IsSelfAdjoint T ∧ decaysOnFree x T ∧
      (∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
      ‖T‖ ≤ c.mass⁻¹ ^ 2 * ((9/7 : ℝ) * ((1+|δ|+|γ|)*D + |β| * (4*c.mass*a)^3 + b⁻¹ * (4*c.mass*a)^3)) := by
  intro T
  obtain ⟨h₁, h₁f, h₁Q, h₁B⟩ := trialOrderedGramCopy_spec x F j hj ha hr hb hb' p H L hL ps
    (q := 1) le_rfl hp₀ ϑ hD hB (hC 1 (Or.inl rfl) _) hp hH
  obtain ⟨h₂, h₂f, h₂Q, h₂B⟩ := trialOrderedGramCopy_spec x F j hj ha hr hb hb' p H L hL ps
    (q := 2) (by norm_num) hp₀ ϑ hD hB (hC 2 (Or.inr rfl) _) hp hH
  have hJ₀ := trialOrderedRead_selfAdjoint x F j 1 r height (trialOrderedSineSymbol_measurable a) zero_le_one
  have hJ := trialOrderedRead_norm x F j 1 r height (trialOrderedSineSymbol_measurable a) zero_le_one
  have hJS (y : ℝ × ℝ × ℝ) : |trialOrderedSineSymbol a y| ≤ 1 :=
    Real.abs_sin_le_one _
  refine ⟨movingOrderedWait_soft_selfAdjoint hJ₀ h₁ h₂,
    movingOrderedWait_soft_decays _ _ _
      (trialOrderedRead_free x F j 1 r height (trialOrderedSineSymbol_measurable a) zero_le_one
        (fun _ _ => hJS _)) h₁f h₂f, ?_, ?_⟩
  · intro V hV
    have h := trialOrderedRead_charge x F j 1 r height (trialOrderedSineSymbol_measurable a)
      zero_le_one (fun _ _ => hJS _) _ (measurable_snd hV)
    have h₁' := h₁Q V hV
    have h₂' := h₂Q V hV
    exact h₁'.add_left (((h.mul_left (h₁'.sub_left h₂')).mul_left h).smul_left (1/7 : ℝ))
  · have h := movingOrderedWait_soft_norm
      (first := T[show 1 ≤ (1 : ℝ) from le_rfl])
      (second := T[show 1 ≤ (2 : ℝ) by norm_num]) hJ
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁B (by norm_num))
      (mul_le_mul_of_nonneg_left h₂B (by norm_num))).trans_eq ?_)
    ring

set_option maxHeartbeats 1400000 in
/-- One mass saturation and one slack polynomial are chosen for the
stage before its physical radius. They control both literal removals on
each measured lower edge and preserve the requested scalar jets. -/
theorem exists_trialOrderedGramStage (C₀ : ℝ) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ϑ : Canonical.LogMass.Cutoff) :
    ∃ p H : ℝ[X], p.eval 0 = 0 ∧
      (∀ k ≤ j, ∀ t ∈ Icc (-(b₀*a^3)) (b₀*a^3),
        |iteratedDeriv k p.eval t - iteratedDeriv k id t| ≤ Real.exp (-8*(j : ℝ)^4)*b₀*a^3) ∧
      (∀ k ≤ j, ∀ t ∈ Icc (-C₀) C₀,
        |iteratedDeriv k H.eval t -
          iteratedDeriv k (fun u => Real.smoothTransition (height*u/a^3-1)) t| ≤ Real.exp (-8*(j : ℝ)^4)) ∧
      ∀ r : ℝ, ∀ hr : 1 ≤ r,
        let T := trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps
        IsSelfAdjoint T ∧ decaysOnFree x T ∧
          (∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
          ‖T‖ ≤ c.mass⁻¹ ^ 2 * ((9/7 : ℝ) * ((1+|δ|+|γ|)*(2*b₀*a^3) +
            |β| * (4*c.mass*a)^3 + b⁻¹ * (4*c.mass*a)^3)) := by
  obtain ⟨C, p, _, hp₀, hp, hpJet, hC⟩ :=
    exists_trialOrderedMass_saturation x F j hj ha L hL β ps hb₀
  let D := 2*b₀*a^3
  let B := max C₀ (c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound height a)
  have hd : 0 ≤ D := by positivity
  have hbB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound height a ≤ B := le_max_right _ _
  have hpos : 0 ≤ B := by
    have hlen : 0 ≤ trialOrderedLengthBound height a := by unfold trialOrderedLengthBound; positivity
    exact (add_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _) hd) hlen).trans hbB
  obtain ⟨H, hH, hJet⟩ := @movingOrderedWait_exists_slack_polynomial j B _ a height
    hpos (Real.exp_pos (-8*(j : ℝ)^4))
  refine ⟨p, H, hp₀, hpJet, ?_, ?_⟩
  · intro k hk t ht
    exact hJet k hk t (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) ht)
  · intro r hr
    exact trialOrderedGramSoft_spec x F j hj ha hr hb hb' p H L hL ps hp₀ ϑ hd hbB
      (fun q hq hq₁ => hC q hq hq₁ r hr) hp hH

set_option maxHeartbeats 1400000 in
/-- The two-copy ordered soft word has an arbitrarily small cubic
budget. The saturation, scale and reserve choices precede the stage;
the two polynomial choices precede the physical radius at that stage. -/
theorem exists_trialOrderedGram_smallBudget (C₀ : ℝ) (ϑ : Canonical.LogMass.Cutoff)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
        ∀ {b : ℝ} (hb : 0 < b), bmin ≤ b →
        ∀ (j : ℕ) (hj : 3 ≤ j) (hb' : b ≤ (j : ℝ)^18),
        ∀ (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm),
        ∃ p H : ℝ[X], p.eval 0 = 0 ∧
          (∀ k ≤ j, ∀ t ∈ Icc (-(b₀*a^3)) (b₀*a^3),
            |iteratedDeriv k p.eval t - iteratedDeriv k id t| ≤
              Real.exp (-8*(j : ℝ)^4)*b₀*a^3) ∧
          (∀ k ≤ j, ∀ t ∈ Icc (-C₀) C₀,
            |iteratedDeriv k H.eval t -
              iteratedDeriv k (fun u => Real.smoothTransition (trialOrderedHeight b*u/a^3-1)) t| ≤
                Real.exp (-8*(j : ℝ)^4)) ∧
          ∀ (r : ℝ) (hr : 1 ≤ r),
            let T := trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps
            IsSelfAdjoint T ∧ decaysOnFree x T ∧
              (∀ V : Set Space3, MeasurableSet V →
                Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧ ‖T‖ ≤ ε*a^3 := by
  obtain ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, _, hbudget⟩ := exists_trialOrderedEnergy_smallBudget c hε
  refine ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, ?_⟩
  intro a ha ha' b hb hmin j hj hb' L hL ps
  obtain ⟨p, H, hp₀, hp, hH, hspec⟩ :=
    exists_trialOrderedGramStage x F j hj ha hb hb' L hL ps C₀ hb₀ ϑ
  refine ⟨p, H, hp₀, hp, hH, fun r hr => ?_⟩
  obtain ⟨hs, hd, hc, hB⟩ := hspec r hr
  exact ⟨hs, hd, hc, hB.trans (hbudget ha ha' hmin hj)⟩

set_option maxHeartbeats 1400000 in
private theorem trialOrderedGramCopy_transfer (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N)
    {q : ℝ} (hq : 1 ≤ q) :
    let m := (p.natDegree : ℝ) * trialOrderedLegWidth c j r N
    let e := trialOrderedLegWidth c j r 2
    TrialTransferUp x.F.energy (trialOrderedGramCopy x F j hj ha hr hb hb' p H L hL ps hq)
      (2*((H.natDegree : ℝ)*m)+max m e) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hm : 0 ≤ (p.natDegree : ℝ) * trialOrderedLegWidth c j r N :=
    mul_nonneg (Nat.cast_nonneg _) (trialOrderedLegWidth_nonneg (c := c) j hr₀ N)
  intro m e
  have hwidth : c.hbar * 3 * (2 * bandScale j ^ 16 / c.length) / r ≤ e := by
    dsimp only [e, trialOrderedLegWidth]
    refine div_le_div_of_nonneg_right ?_ hr₀.le
    have hc := c.quantum.le
    have hl : 0 ≤ c.length := Real.sqrt_nonneg _
    have hR : 0 ≤ 2 * bandScale j ^ 16 / c.length := by positivity
    calc
      _ = (c.hbar * 3) * (2 * bandScale j ^ 16 / c.length) := rfl
      _ ≤ (c.hbar * 5) * (2 * bandScale j ^ 16 / c.length) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hc) hR
      _ = _ := by norm_num
  apply trialOrderedEnergyCopy_transfer x F j q r height a ha hr₀ H δ γ β hm
  · exact trialOrderedPhysicalMass_transfer x F j hj ha hq hr p L hL β ps N hN
  · exact (trialStagePhysicalWeightedGram_transfer x F j hj ha hq hr L hL
      (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)).mono hwidth
  · exact (trialStagePhysicalWeightedGram_transfer x F j hj ha hq hr L hL
      ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
      (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hb' (omega c 1 k)).1).trans_le
        (trialReserveWeight_bound hj hb hb' (omega c 1 k)).2)).mono hwidth

/-- On every occupation, the signed word transfers at most the two
slack powers and the larger of the mass and reserve widths. The exterior
sine adds no transfer. -/
theorem trialOrderedGramSoft_transfer (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    let m := (p.natDegree : ℝ) * trialOrderedLegWidth c j r N
    let e := trialOrderedLegWidth c j r 2
    TrialTransferUp x.F.energy (trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps)
      (2*((H.natDegree : ℝ)*m)+max m e) := by
  have h₁ := trialOrderedGramCopy_transfer x F j hj ha hr hb hb' p H L hL ps N hN (q := 1) le_rfl
  have h₂ := trialOrderedGramCopy_transfer x F j hj ha hr hb hb' p H L hL ps N hN (q := 2) (by norm_num)
  have hJ : TrialTransferUp x.F.energy
      (J) 0 :=
    TrialTransferUp.of_commutes fun t => by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact trialOrderedRead_charge x F j 1 r height (trialOrderedSineSymbol_measurable a) zero_le_one
        (fun _ _ => Real.abs_sin_le_one _) _ (measurable_fst measurableSet_Iic)
  have hEnd := ((hJ.mul (h₁.sub h₂)).mul hJ).smulReal (1/7)
  exact h₁.add (by simpa only [zero_add, add_zero] using hEnd)

/-- A common lower threshold makes the full signed word transfer by
at most one physical energy unit on every later radius of the stage. -/
theorem exists_trialOrderedGramSoft_transferThreshold (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, ∀ hr : 1 ≤ r, R ≤ r →
      TrialTransferUp x.F.energy (trialOrderedGramSoft x F j hj ha hr hb hb' p H L hL ps) 1 := by
  let X := (p.natDegree : ℝ) * trialOrderedLegWidth c j 1 N
  let Y := trialOrderedLegWidth c j 1 2
  let B := (2*(H.natDegree : ℝ)+1)*X + Y
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (trialOrderedLegWidth_nonneg j zero_lt_one N)
  have hY : 0 ≤ Y := trialOrderedLegWidth_nonneg j zero_lt_one 2
  refine ⟨max 1 B, le_max_left _ _, fun r hr hR => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have heq (n : ℕ) : trialOrderedLegWidth c j r n = trialOrderedLegWidth c j 1 n / r := by
    simp [trialOrderedLegWidth]
  refine (trialOrderedGramSoft_transfer x F j hj ha hr hb hb' p H L hL ps N hN).mono ?_
  rw [heq N, heq 2, ← mul_div_assoc]
  change 2*((H.natDegree : ℝ)*(X/r)) + max (X/r) (Y/r) ≤ 1
  have hMax : max (X/r) (Y/r) ≤ X/r + Y/r :=
    max_le (le_add_of_nonneg_right (div_nonneg hY hr₀.le))
      (le_add_of_nonneg_left (div_nonneg hX hr₀.le))
  calc
    _ ≤ 2*((H.natDegree : ℝ)*(X/r)) + (X/r + Y/r) := add_le_add le_rfl hMax
    _ = B/r := by unfold B; ring
    _ ≤ 1 := (div_le_iff₀ hr₀).mpr (by simpa only [one_mul] using (le_max_right 1 B).trans hR)

end QG.Scalar.Scattering
