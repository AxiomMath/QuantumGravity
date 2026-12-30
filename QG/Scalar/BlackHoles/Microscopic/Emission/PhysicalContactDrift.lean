import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceDrift

/-! The two actual conditional means on the literal stationary main list. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalProjectedTransport

open QG.Scalar.Evaporation QG.Scalar.Barriers
open AutonomousMomentTransport AutonomousMomentBudget AutonomousScoreTransport TerminalWalkScore
open MainMassReference MainMassDrift PhysicalThird PhysicalScoreCovariance PhysicalVarianceQuadrature
open MainWordRelative MainWordBlock
open private retained from QG.Scalar.BlackHoles.Microscopic.Emission.MainProjectedThird
open private main_index_pos from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature
open private pow_card_exp_le from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDriftUniform
open private frozenBinRatio_pos_lt_one rawMoment_comparison
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private words levelAt_stationary sum_words_one mem_words from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private wordOn cavityFrequency cavityTransmission cavityFrequency_pos from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private thermalParameter_ratio from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDrift

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private theorem projectionMean_axis (g : Gates F d) (m : ℕ) (i : Fin 2) (hM : 0 < s.2.1) :
    projectionMean g m (scaledRow s.2.1 (axisRow i)) = s.2.1 * fluctuationDrift g s.2.1 m i := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · simp only [projectionMean, fluctuationDrift, drift, scaledRow, axisRow, rawProjection, increment,
      Fin.isValue, ite_true, one_ne_zero, ite_false, mul_one, zero_mul, add_zero, transitionMean, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  · simp only [projectionMean, fluctuationDrift, drift, increment, Fin.isValue, one_ne_zero, ite_false]
    rw [mul_div_cancel₀ _ hM.ne']
    congr 1
    funext w
    simp [scaledRow, axisRow, rawProjection]

/-- Full frozen product means in the two normalized drift coordinates.
In the entropy coordinate this includes the geometric vacuum offset. -/
theorem frozenAxisMean_eq_physicalDrift (g : Gates F d) {m : ℕ}
    (hm : main d m) (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hs : 0 < spacing s)
    (hm₀ : 0 < m) (i : Fin 2) :
    let P := frozenOccupationMeasure g hs hm₀
    let X (a : (g.slots.I m) → ℕ) :=
      rawProjection s (scaledRow s.2.1 (axisRow i)) (frozenWordWeight g m) (wordOn (g.slots.I m) a)
    (∫ a, X a ∂P) = length₂ s * physicalDrift d F (mass s m / s.2.1) i := by
  let x := mass s m / s.2.1
  let row := scaledRow s.2.1 (axisRow i)
  dsimp only
  rw [(frozenProjection_product_moments g hs hm₀ row).2.1]
  have hright : length₂ s * physicalDrift d F x i =
      ∑ b ∈ mainBins d, if i = 0 then -scaledFrequency s b.2 * modeMean d F b x else
        (1 + modeMean d F b x) * Real.log (1 + modeMean d F b x) -
          modeMean d F b x * Real.log (modeMean d F b x) := by
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
    · simp only [physicalDrift, ite_true, mainMassRate, mul_neg, mul_div_cancel₀ _ hL.ne',
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      unfold mainBinRate modeMean
      ring
    · simp only [physicalDrift, Fin.isValue, one_ne_zero, ite_false, mainEntropyRate, mul_div_cancel₀ _ hL.ne', modeMean]
  rw [hright, mainBins_eq_allocated g.slots hM hL hm]
  rw [← Finset.sum_coe_sort (g.slots.I m) (fun b : Bin =>
    if i = 0 then -scaledFrequency s b.2 * modeMean d F b x else
      (1 + modeMean d F b x) * Real.log (1 + modeMean d F b x) -
        modeMean d F b x * Real.log (modeMean d F b x))]
  apply Finset.sum_congr rfl
  intro b _
  let q := frozenBinRatio g m b
  let μ := q / (1 - q)
  have hq := frozenBinRatio_pos_lt_one g hs hm₀ b
  have hμ : 0 < μ := div_pos hq.1 (sub_pos.mpr hq.2)
  have hfreq := cavityFrequency_pos g.slots hs m b
  have hmass : 0 < mass s m := mul_pos (Nat.cast_pos.mpr hm₀) hs
  have hrate := d.allowed.2.2.2.2.1.1
  have hΓ : 0 ≤ cavityTransmission g.slots F m b := by
    unfold cavityTransmission
    exact (transmission_bounds F b.val.1.high (mul_pos hmass hfreq)).1.le
  have hz : x * scaledFrequency s b.val.2 = mass s m * mass s b.val.2 := by
    unfold x scaledFrequency
    field_simp
  have hμmode : μ = modeMean d F b.val x := by
    unfold μ q frozenBinRatio
    rw [thermalParameter_ratio hfreq hΓ (by positivity)]
    simp only [modeMean, hz, cavityFrequency, cavityTransmission]
    congr 3
    ring
  have hqμ : q = μ / (1 + μ) := by
    unfold μ
    field_simp [ne_of_lt hq.2, show 1 - q ≠ 0 from sub_ne_zero.mpr (ne_of_gt hq.2)]
    ring
  have h1q : 1 - q = (1 + μ)⁻¹ := by
    rw [hqμ]
    field_simp
    ring
  change row 1 * (-Real.log (1 - q)) + (-row 0 * mass s b.val.2 + row 1 * -Real.log q) * μ =
    if i = 0 then -scaledFrequency s b.val.2 * modeMean d F b.val x else
      (1 + modeMean d F b.val x) * Real.log (1 + modeMean d F b.val x) -
        modeMean d F b.val x * Real.log (modeMean d F b.val x)
  rw [← hμmode]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · simp only [row, scaledRow, axisRow, Fin.isValue, ite_true, one_ne_zero, ite_false,
      mul_one, zero_mul, zero_add, add_zero, scaledFrequency]
    ring
  · simp only [row, scaledRow, axisRow, Fin.isValue, ite_true, one_ne_zero, ite_false,
      zero_ne_one, mul_one, mul_zero, zero_mul, zero_add, neg_zero, one_mul]
    rw [h1q, Real.log_inv, hqμ, Real.log_div hμ.ne' (by positivity)]
    ring


/-- The actual unrounded means on the main source, in the original
score fluctuation units, with uniform error of order `L³/M³`. -/
theorem eventually_mainContactDrift_le (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K) :
    ∃ M₀ C : ℝ, 0 ≤ C ∧ ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H → x ≤ d.x₀ →
      d.list ⊆ modes → (d.list.card : ℝ) ≤ K → ∀ (g : Gates F d) {m : ℕ}, main d m →
      1 ≤ s.2.1 ∧ 1 ≤ length₂ s ∧ length₂ s ≤ s.2.1 ∧
      ∀ i, |fluctuationDrift g s.2.1 m i -
        (length₂ s / s.2.1) * physicalDrift d F (mass s m / s.2.1) i| ≤
          C * (length₂ s ^ 3 / s.2.1 ^ 3) := by
  obtain ⟨M₀, B, C, C', A, hB, hC, hC', hA, hwin⟩ :=
    eventually_local_covariance_window F modes ρ rmax a H x K 1 hρ hr ha haH hx hx2 hK zero_le_one
  let J := MainWordRelative.binCountCap H K + 2
  let θ := ρ * x / 2
  have hθ : 0 < θ := by unfold θ; positivity
  let R := C' * (1 + 1 / B) * (1 / θ)
  have hR : 0 ≤ R := by unfold R; positivity
  let E := A * (C + 2) + 39 + R
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨M₀, E, hE, ?_⟩
  intro s hMs d hrate₀ hrate₁ hlo hhi hdx hmodes hcard g m hm
  obtain ⟨hM, hL₁, hε, hM₄, hlog, hLM, hB', hqrel, hcap, hbad, hcardWord, hkeep, haff⟩ :=
    hwin hMs d hrate₀ hrate₁ hlo hhi hdx hmodes hcard g hm
  let M := s.2.1
  let L := length₂ s
  let δ := L ^ 2 / M ^ 2
  let G := retained g m x (B / a)
  let ε := A * δ
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  have hm₀ := main_index_pos hM hm
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  have hε₀ : 0 ≤ ε := mul_nonneg hA hδ₀
  have hlogL : Real.log M ≤ L := by
    change Real.log M ≤ Real.log M ^ 2
    nlinarith only [mul_nonneg (show 0 ≤ Real.log M by linarith) (show 0 ≤ Real.log M - 1 by linarith)]
  have heδ : Real.exp (-2 * L) ≤ δ := calc
    _ ≤ Real.exp (-(2 * Real.log M)) := Real.exp_le_exp.mpr (by linarith only [hlogL])
    _ = 1 / M ^ 2 := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log M = (2 : ℕ) * Real.log M by norm_cast,
        Real.exp_nat_mul, Real.exp_log hM, one_div]
    _ ≤ δ := div_le_div_of_nonneg_right (one_le_pow₀ hL₁) (sq_nonneg M)
  have hθt : 2 * θ * M ≤ d.rate * IdleLaw.mass s m := by
    have hmlo := (mul_le_mul_of_nonneg_right hdx hM.le).trans hm.1
    have h := mul_le_mul hrate₀ hmlo (mul_nonneg hx.le hM.le) (hρ.le.trans hrate₀)
    unfold θ
    linarith only [show 2 * (ρ * x / 2) * M = ρ * (x * M) by ring, h]
  have htherm :
      Real.exp (-θ * (B * L)) * (2 : ℝ) ^ (g.slots.I m).card ≤ Real.exp (-4 * L) := by
    have hc := stationaryList_card_le g.slots hM hL₁ hcard hhi m
    have h₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have hp := pow_card_exp_le (N := (g.slots.I m).card) (D := 2) (by norm_num) le_rfl
      (by norm_num) (mul_le_mul_of_nonneg_right hc h₂)
    calc
      _ ≤ Real.exp (-θ * (B * L)) * Real.exp (J * L * Real.log 2) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hB' hL.le
        change (J * Real.log 2 + 4) * L ≤ θ * B * L at h
        linarith only [h, show -θ * (B * L) + J * L * Real.log 2 =
          J * Real.log 2 * L - θ * B * L by ring,
          show (J * Real.log 2 + 4) * L = J * Real.log 2 * L + 4 * L by ring]
  have hG (w : IdleLaw.Word) (hw : w ∈ G) : part w (mainBins d) :=
    (Finset.mem_filter.mp hw).2.2.2.1
  have hkeep' (w : IdleLaw.Word) (hw : part w (mainBins d))
      (hv : scaledDebit s M w ≤ B * L) : w ∈ G := by
    apply (hkeep w hw).mpr
    rw [show B / a * L = B * L / a by ring]
    exact (le_div_iff₀ ha).mpr ((mul_comm _ a).trans_le ((count_le_scaledDebit hM hL hlo hw).trans hv))
  have hM₁ : 1 ≤ M := by linarith only [hM₄]
  refine ⟨hM₁, hL₁, hLM, ?_⟩
  intro i
  let r := axisRow i
  let row := scaledRow M r
  let P := frozenOccupationMeasure g hs hm₀
  let y := rawProjection s row (frozenWordWeight g m)
  let X (α : (g.slots.I m) → ℕ) := y (wordOn (g.slots.I m) α)
  let μ := ∫ α, X α ∂P
  let qWindow := ∑ w ∈ G, frozenWordWeight g m w * y w
  have hrow (j : Fin 2) : |r j| ≤ 1 := by unfold r axisRow; split_ifs <;> norm_num
  have hI : Integrable X P := (frozenProjection_product_moments g hs hm₀ row).1
  have hRef : |qWindow - μ| ≤ R * Real.exp (-4 * L) := by
    have h := frozenWindowMoment_error g hs hm₀ hm hM hL G hG y 1
      (R * Real.exp (-4 * L)) (by positivity) (by simpa only [pow_one] using hI)
      ((frozenOmittedMoment_le g hm₀ hM hL hs hB hC' hθ hθt G y hkeep' (haff r hrow)
        (by decide : 0 < 1)).trans (ENNReal.ofReal_le_ofReal (by
          simp only [Nat.cast_one, pow_one]
          exact mul_le_mul_of_nonneg_left htherm hR)))
    simpa only [qWindow, μ, X, pow_one] using h
  have hstat : m ∈ stationaryUsed d := Or.inr (Or.inl hm)
  have hsub : G ⊆ words g m := fun w hw =>
    (mem_words g hstat w).mpr (relativeWordLaw_surprisal (hqrel w hw).1 hε (hqrel w hw).2).1
  have hwindow := (goodWindow_projection_moments g hs hm₀ hstat row G hε₀ hε
    (mul_nonneg hC hL.le) (fun w hw => (hqrel w hw).1)
    (fun w hw => (hqrel w hw).2) (hcap r hrow)).1
  have hcut : 1 ≤ M ^ 4 := one_le_pow₀ hM₁
  have hb := rawMoment_comparison g hs.le hstat row hsub
    (rawProjection s row (transition g m)) (by decide : 0 < 1) (fun _ => (pow_one _).symm)
    hcut hbad qWindow μ hwindow hRef
  have htail := scaledProjectionTailBudget_le g hm r zero_le_one hrow hM₄ hlog hLM hs.le
    hcardWord (k := 1) (by decide)
  norm_num at htail
  have hΔ : 2 * ε * |row 1| ≤ 2 * ε := by
    dsimp [row]
    simp only [scaledRow, Fin.isValue, one_ne_zero, ite_false]
    exact mul_le_of_le_one_right (by positivity) (hrow 1)
  have hsmall := le_mul_of_one_le_left hδ₀ hL₁
  have he₄₂ : Real.exp (-4 * L) ≤ Real.exp (-2 * L) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have hbudget : ε * (C * L) + 2 * ε * |row 1| +
      projectionTailBudget g m row 1 (M ^ 4) (11 * Real.exp (-4 * L)) + R * Real.exp (-4 * L) ≤
      E * (L * δ) := calc
    _ ≤ (A * C) * (L * δ) + (2 * A) * (L * δ) + 39 * (L * δ) + R * (L * δ) := by
      refine add_le_add (add_le_add (add_le_add (le_of_eq (by unfold ε; ring)) ?_) ?_) ?_
      · exact hΔ.trans ((le_of_eq (by unfold ε; ring)).trans
          (mul_le_mul_of_nonneg_left hsmall (by positivity)))
      · have ha := mul_le_mul_of_nonneg_left (heδ.trans hsmall) (show (0 : ℝ) ≤ 39 by norm_num)
        simp only [neg_mul] at ha ⊢
        exact htail.trans ha
      · exact mul_le_mul_of_nonneg_left (he₄₂.trans (heδ.trans hsmall)) hR
    _ = _ := by unfold E; ring
  have hscaled : |M * fluctuationDrift g M m i - L * physicalDrift d F (mass s m / M) i| ≤
      E * (L * δ) := by
    change |projectionMean g m row - μ| ≤ _ at hb
    have hμ : μ = L * physicalDrift d F (mass s m / M) i :=
      frozenAxisMean_eq_physicalDrift g hm hM hL hs hm₀ i
    rw [projectionMean_axis g m i hM, hμ] at hb
    exact hb.trans hbudget
  calc
    _ = |(M * fluctuationDrift g M m i - L * physicalDrift d F (mass s m / M) i) / M| := by
      congr 1
      dsimp only [M, L]
      field_simp [hM.ne']
    _ = |M * fluctuationDrift g M m i - L * physicalDrift d F (mass s m / M) i| / M := by
      rw [abs_div, abs_of_pos hM]
    _ ≤ E * (L * δ) / M := div_le_div_of_nonneg_right hscaled hM.le
    _ = _ := by
      unfold δ
      field_simp [hM.ne']
      ring

end QG.Scalar.Microscopic.PhysicalProjectedTransport
