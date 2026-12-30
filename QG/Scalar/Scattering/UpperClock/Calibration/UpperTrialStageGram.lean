import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramCap
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramEntries

/-! The weighted removal Gram with the actual stage tapers, localizer
and full physical shell cuts. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition

namespace QG.Scalar.Scattering
set_option maxRecDepth 8192
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private trialWindowedWeightedGram_selfAdjoint from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramCap
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy
open private trialStageRadius_nonneg trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

section Cut

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {a r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hw : Measurable w) {W : ℝ} (hwC : ∀ k, |w k| ≤ W)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp
local notation "P" => x.F.energy.P (Iic (c.mass * (4*a*r)))

private def trialWeightedGramWindowed : Op x.H :=
  let bounds := exists_trialLocalizedWeightedGuardCoeff_bound (c := c)
    hg hc hθ'm hθ hθ' hS hw hwC hgi hθc hD hSupp hR hIn
  trialWindowedCartesianFockSeries (K := trialTripleKernel c g θ θ' w) x hV hR
    (fun d e => (trialLocalizedWeightedGuardCoeff_continuous (c := c)
      hg hc hθ'm hθ hθ' hS hw hwC hgi hθc hD hSupp d e).measurable)
    bounds.choose_spec.2
    (trialLocalizedWeightedGuardCoeff_support (c := c) hg hc hθ'm hθ hθ' hS hw hwC hIn)
    hr hL f 0
local notation "K" => trialWeightedGramWindowed x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
  hr hL f hw hwC

/-- The literal Gram Wick operator formed with all measured count sectors
and with the two original free-energy cuts. -/
def trialPhysicalWeightedGram : Op x.H :=
  P * carry (x.F.scaling r) K * P

set_option maxHeartbeats 1400000 in
theorem trialPhysicalWeightedGram_bound (ha : 0 ≤ a) (hG : ∀ y, |g y| ≤ 1)
    (hf : ∀ y, |f y| ≤ 1) (hf₀ : ∀ y, L < y → f y = 0)
    (hw₀ : ∀ p, w p ∈ Icc 0 W) :
    ‖trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
      (a := a) hr hL f hw hwC‖ ≤ W * (4*c.mass*a)^3 := by
  unfold trialPhysicalWeightedGram trialWeightedGramWindowed
  exact trialPhysicalWeightedGram_norm_le x hV hg hG hc hθ'm hw hθ hθ' hgi
    hD hSupp hR hIn hw₀ _ _ _ ha hr hL f hf hf₀

set_option maxHeartbeats 1400000 in
private theorem trialWeightedGramWindowed_spec (hf : ∀ y, |f y| ≤ 1)
    (hw₀ : ∀ p, w p ∈ Icc 0 W) (ϑ : Canonical.LogMass.Cutoff) :
    IsSelfAdjoint K ∧
    (∀ B : Set Space3, MeasurableSet B → Commute K (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    decaysOnFree x K := by
  unfold trialWeightedGramWindowed
  refine ⟨trialWindowedWeightedGram_selfAdjoint x hV hR (hw := hw₀) _ _ _ hr hL f hf, ?_, ?_⟩
  · intro B hB
    exact trialWindowedCartesianFockSeries_spatial x hV hB hR _ _ _ hr hL f hf 0
  · intro out v
    exact (trialWindowedCartesianFockSeries_decayOnFree x hV hR _ _ _ hr hL f hf ϑ v).mono_left
      (times_le_cocompact out)

set_option maxHeartbeats 1400000 in
/-- The two physical cuts, exact spectator integrals, and physical
dilation preserve self-adjointness, spatial charge and both free limits. -/
theorem trialPhysicalWeightedGram_spec (hf : ∀ y, |f y| ≤ 1)
    (hw₀ : ∀ p, w p ∈ Icc 0 W) (ϑ : Canonical.LogMass.Cutoff) :
    let T := trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
      (a := a) hr hL f hw hwC
    IsSelfAdjoint T ∧
      (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
      decaysOnFree x T := by
  obtain ⟨hs₀, hc₀, hf₀⟩ := trialWeightedGramWindowed_spec x hV hg hθc hθ'm hθ hθ' hgi
    hD hSupp hR hIn hr hL f hw hwC hf hw₀ ϑ
  let N := carry (x.F.scaling r) K
  obtain ⟨hs, hcQ, hd⟩ := trialFockDilation_operator x (zero_lt_one.trans_le hr) hs₀ hc₀ hf₀
  change IsSelfAdjoint N at hs
  have hp := x.F.energy.symm (Iic (c.mass * (4*a*r))) measurableSet_Iic
  have hComm (t : ℝ) : Commute P (x.F.free t : Op x.H) :=
    bounded_commutes_of_events x.F.energy P
      (fun V hV => projectionsCommute x.F.energy measurableSet_Iic hV) (forwardBB c.hbar t)
  refine ⟨?_, ?_, ?_⟩
  · show star (P * N * P) = P * N * P
    rw [star_mul, star_mul, hp.star_eq, hs.star_eq, ← mul_assoc]
  · intro B hB
    have hPC : Commute P (x.F.charge.P (Prod.snd ⁻¹' B)) := by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact projectionsCommute x.F.charge (measurable_fst measurableSet_Iic) (measurable_snd hB)
    exact (hPC.mul_left (hcQ B hB)).mul_left hPC
  · intro out v
    have h := (P).continuous.tendsto 0 |>.comp (hd out (P v))
    rw [map_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    change P (N (x.F.free t (P v))) = P (N (P (x.F.free t v)))
    have he := DFunLike.congr_fun (hComm t).eq v
    change P (x.F.free t v) = x.F.free t (P v) at he
    rw [he]

set_option maxHeartbeats 1400000 in
/-- Three active outgoing momenta give the width after the exact Fock
dilation. Arbitrarily many spectators add zero to this width. -/
theorem trialPhysicalWeightedGram_transfer (hf : ∀ y, |f y| ≤ 1) :
    TrialTransferUp x.F.energy
      (trialPhysicalWeightedGram x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
        (a := a) hr hL f hw hwC) (c.hbar * 3 * R / r) := by
  have h₀ : TrialTransferUp x.F.energy K (c.hbar*3*R) := by
    unfold trialWeightedGramWindowed
    exact trialWindowedCartesianFockSeries_transfer x hV hR _ _ _ hr hL f hf 0
  have hP := TrialTransferUp.of_commutes (S := x.F.energy)
    (fun b => projectionsCommute x.F.energy (s := Iic (c.mass * (4*a*r))) measurableSet_Iic
      (t := Iic b) measurableSet_Iic)
  have h := trialFockDilation_transfer x (zero_lt_one.trans_le hr) h₀
  simpa only [trialPhysicalWeightedGram, zero_add, add_zero] using (hP.mul h).mul hP

end Cut

section Stage

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L)

local notation "ω" => omega c 1
local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "N" => trialAnnularEnergyBudget j a + 1
local notation "g" => fun z : Space3 => trialPositionBump (L⁻¹ • z)

/-- The weighted Gram evaluated at the original position bump and the
literal taper and count window of the specified lower edge. -/
def trialStagePhysicalWeightedGram {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) : Op x.H :=
  let hω : Continuous ω := by unfold omega; fun_prop
  let hθ := (trialThetaAtLowerEdge_continuous F j q).comp hω
  let hθ' := ((trialPrimeThetaAtLowerEdge_continuous j q).comp hω).measurable
  let hg : Measurable g :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul L⁻¹)).measurable
  trialPhysicalWeightedGram x (trialPhysicalAnnulus_measurable c j 1) hg hθ hθ'
    (fun k => trialThetaAtLowerEdge_range F j q (ω k))
    (fun k => trialPrimeThetaAtLowerEdge_range j q (ω k))
    (trialPositionBump_scaled_integrable L hL) (isCompact_closedBall (0 : Space3) R)
    (trialStageTheta_prime_support (c := c) j (trialPrimeThetaAtLowerEdge_support j hq))
    (trialStageRadius_nonneg (c := c) j)
    (fun _ hk => trialStageOmega_norm_le (c := c) j
      (trialStageTheta_support_annulus j (trialThetaAtLowerEdge_support F hj hq) hk))
    (a := a) hr (show 0 ≤ N from add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) ha.le) (by positivity)) zero_le_one)
    (trialAnnularEnergyWindow j a) hw hwC

set_option maxHeartbeats 1400000 in
/-- The upper bound is uniform over the two lower edges, the
physical radii, the localization width and all spectator occupations. -/
theorem trialStagePhysicalWeightedGram_bound {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hw₀ : ∀ k, w k ∈ Icc 0 W) :
    ‖trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw
      (fun k => (abs_of_nonneg (hw₀ k).1).trans_le (hw₀ k).2)‖ ≤
      W * (4*c.mass*a)^3 := by
  unfold trialStagePhysicalWeightedGram
  refine trialPhysicalWeightedGram_bound (x := x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha.le ?_ ?_ ?_ hw₀
  · intro y
    exact (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2
  · exact trialAnnularEnergyWindow_bound j a
  · intro y hy
    exact trialAnnularEnergyWindow_zero j hy.le

set_option maxHeartbeats 1200000 in
/-- The unweighted and reserve insertions on each physical lower edge
satisfy the two removal budgets on the same Fock space. -/
theorem trialStagePhysicalWeightedGram_pair_bound {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18) :
    ‖trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le)‖ ≤ (4*c.mass*a)^3 ∧
    ‖trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
      (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hb' (ω k)).1).trans_le
        (trialReserveWeight_bound hj hb hb' (ω k)).2)‖ ≤ b⁻¹ * (4*c.mass*a)^3 := by
  constructor
  · simpa only [one_mul] using
      (trialStagePhysicalWeightedGram_bound x F j hj ha hq hr L hL (w := fun _ => 1)
        (W := 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩))
  · exact trialStagePhysicalWeightedGram_bound x F j hj ha hq hr L hL
      ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
      (fun k => trialReserveWeight_bound hj hb hb' (ω k))

set_option maxHeartbeats 1200000 in
/-- In Planck energy units the three-leg weight removes the mass
conversion from the extracted physical norm estimate. -/
theorem trialStagePhysicalWeightedGram_planck_bound {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hw₀ : ∀ k, w k ∈ Icc 0 W) :
    ‖(c.mass⁻¹ ^ 3 : ℝ) • trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw
      (fun k => (abs_of_nonneg (hw₀ k).1).trans_le (hw₀ k).2)‖ ≤ W * (4*a)^3 := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _)]
  calc
    _ ≤ c.mass⁻¹ ^ 3 * (W * (4*c.mass*a)^3) := mul_le_mul_of_nonneg_left
      (trialStagePhysicalWeightedGram_bound x F j hj ha hq hr L hL hw hw₀)
      (pow_nonneg (inv_nonneg.mpr hm.le) _)
    _ = _ := by field_simp

set_option maxHeartbeats 1400000 in
/-- Each edge uses the same canonical spatial-charge and free-end laws
with its own physical taper and the same reserve input. -/
theorem trialStagePhysicalWeightedGram_spec {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hw₀ : ∀ k, w k ∈ Icc 0 W) (ϑ : Canonical.LogMass.Cutoff) :
    let T := trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw
      (fun k => (abs_of_nonneg (hw₀ k).1).trans_le (hw₀ k).2)
    IsSelfAdjoint T ∧
      (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
      decaysOnFree x T := by
  unfold trialStagePhysicalWeightedGram
  exact trialPhysicalWeightedGram_spec x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) hw₀ ϑ

set_option maxHeartbeats 1400000 in
theorem trialStagePhysicalWeightedGram_transfer {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) :
    TrialTransferUp x.F.energy (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC)
      (c.hbar*3*R/r) := by
  unfold trialStagePhysicalWeightedGram
  exact trialPhysicalWeightedGram_transfer x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a)

end Stage

end QG.Scalar.Scattering
