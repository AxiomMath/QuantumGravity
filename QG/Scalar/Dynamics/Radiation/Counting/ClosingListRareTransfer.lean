import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareTiny

/-! Recover the original rare law from an enlarged signed-strength expansion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private leadingGraphs from QG.Scalar.Fields.Returns.Laws.RareLeading
open private normalizedLeading graphBound_add_rare graphBound_smul_rare graphBound_radius_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c}

private theorem closingList_rareScale_factor (L b : ℕ → ℝ) (n : ℕ) :
    closingRareScale L b n = |b n| *(1+|L n*b n|) := by
  change |b n| + |L n*(b n)^2| = _
  rw [abs_mul, abs_mul, abs_pow]
  ring

/-- Reuse the enlarged-strength phase. Its vacuum scalar is the only
coefficient adjusted at the final rare graph interface. -/
theorem closingList_rare_of_doubled_expansion (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hVac : x.energyMap x.o = x.F.o)
    {d : History} (hd : closing c d) {r : Amp} (hr : Canonical.ReturnWave B d r)
    {L b b' : ℕ → ℝ} (hsmall : SmallSignal L b)
    (hb' : ∀ᶠ n in atTop, b' n ≠ 0)
    (hShift : Tendsto (fun n => L n*(b' n-b n)) atTop (𝓝 0))
    {q : ℕ → ℂ} {v u : x.H.E} (hCols : ClosingListRareColumns S d r v u)
    (hExp : ClosingListRareExpansion w d L b' q v u)
    (hQ : ∀ p ∈ Ico (0 : ℝ) (1/2), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let A := fun t => closingSpectralRun w d (L n) t x.F.o
      let Q := closingList_exitQuotient A x.F.o
      x.F.energy.graphBound p (Q (b n)-Q (b' n)) ε) :
    Rare w d r L b := by
  apply rare_of_graph_expansion w S hF d hd hr.1 hr.2.1 L b hsmall
    hCols.single hCols.single_only hCols.pair hCols.pair_only
  intro j hj δ hδ
  let p := j/2
  have hp : p ∈ Ico (0 : ℝ) (1/2) := ⟨by dsimp [p]; linarith [hj.1], by dsimp [p]; linarith [hj.2]⟩
  obtain ⟨y, _, hy, _⟩ := leadingGraphs S d hd hr.1 hr.2.1 hCols.single hCols.single_only
    hCols.pair hCols.pair_only hj
  rw [← hF] at hy
  have hNeed : ∀ᶠ n in atTop, |L n*(b' n-b n)| < δ/(3*(1+‖y‖)) := by
    have h := Metric.tendsto_nhds.mp hShift _ (div_pos hδ (by positivity : 0 < 3*(1+‖y‖)))
    simpa only [dist_zero_right, Real.norm_eq_abs] using h
  have hOne : ∀ᶠ n in atTop, |L n*(b' n-b n)| < 1 := by
    simpa only [dist_zero_right, Real.norm_eq_abs] using Metric.tendsto_nhds.mp hShift 1 one_pos
  have hb : ∀ᶠ n in atTop, b n ≠ 0 :=
    hsmall.2.eventually (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))
  filter_upwards [hsmall.1.eventually_gt_atTop (0 : ℝ), hb, hb', hNeed, hOne,
    hExp.remainder p hp (δ/6) (by positivity : 0 < δ/6),
    hQ p hp (δ/3) (by positivity : 0 < δ/3)]
    with n hL hbn hb'n hNeed hOne hExp' hQ'
  let A := fun t => closingSpectralRun w d (L n) t x.F.o
  let Q := closingList_exitQuotient A x.F.o
  let a := b n / b' n
  let s := countScale L b n
  let s' := countScale L b' n
  let z := q n - (a : ℂ)*(q n-1)
  let ρ := closingRareScale L b n
  let ρ' := closingRareScale L b' n
  have hρ' : 0 < ρ' := add_pos_of_pos_of_nonneg (abs_pos.mpr hb'n) (abs_nonneg _)
  have hρ'ne : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ'.ne'
  have hbnC : ((b n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbn
  have hβ : (a : ℂ)*((b' n : ℝ) : ℂ) = b n := by
    exact_mod_cast div_mul_cancel₀ (b n) hb'n
  have hNorm' : x.F.energy.graphBound p
      (q n • A (b' n) - x.F.o - ((s' : ℂ) • v + (b' n : ℂ) • u)) ((δ/6)*ρ') := by
    have hMult := graphBound_smul_rare (x := x) (ρ' : ℂ) hExp'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ', mul_comm _ (δ/6)] at hMult
    have he : (ρ' : ℂ) • (closingRareDifference w d L b' q n - normalizedLeading L b' v u n) =
        q n • A (b' n)-x.F.o-((s' : ℂ) • v+(b' n : ℂ) • u) := by
      rw [smul_sub, closingRareDifference, normalizedLeading, smul_smul, smul_smul]
      change ((ρ' : ℂ)*(ρ' : ℂ)⁻¹) • (q n • A (b' n)-x.F.o) -
        ((ρ' : ℂ)*(ρ' : ℂ)⁻¹) • ((s' : ℂ) • v+(b' n : ℂ) • u) = _
      rw [mul_inv_cancel₀ hρ'ne, one_smul, one_smul]
    rwa [he] at hMult
  have hsEq : a*s'-s = b n*(L n*(b' n-b n)) := by
    dsimp only [a, s, s', countScale]
    field_simp [hb'n]
  have hAρ : |a| *ρ' ≤ 2*ρ := by
    have hlt : |L n*b' n| ≤ |L n*b n| + |L n*(b' n-b n)| := by
      calc
        _ = |L n*b n + L n*(b' n-b n)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have he : |a| *ρ' = |b n| *(1+|L n*b' n|) := by
      change |b n / b' n| *closingRareScale L b' n = _
      rw [abs_div, closingList_rareScale_factor, mul_comm |b' n|, ← mul_assoc,
        div_mul_eq_mul_div, div_mul_cancel₀ _ (abs_pos.mpr hb'n).ne']
    rw [he, show ρ = |b n| *(1+|L n*b n|) from closingList_rareScale_factor L b n]
    calc
      _ ≤ |b n| *(2+|L n*b n|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg (b n)) (abs_nonneg (L n*b n))]
  have hρ : |b n| ≤ ρ := le_add_of_nonneg_right (abs_nonneg _)
  have hLeadC : ‖((a*s'-s : ℝ) : ℂ)‖*‖y‖ ≤ (δ/3)*ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hsEq, abs_mul, mul_assoc]
    have hδ' : |L n*(b' n-b n)| *‖y‖ ≤ δ/3 := by
      have hh := (lt_div_iff₀ (show 0 < 3*(1+‖y‖) by positivity)).mp hNeed
      nlinarith [abs_nonneg (L n*(b' n-b n))]
    calc
      _ ≤ |b n| *(δ/3) := mul_le_mul_of_nonneg_left hδ' (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm |b n|]; exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hE₁ := graphBound_smul_rare (x := x) (a : ℂ) hNorm'
  have hE₁' := graphBound_radius_rare hE₁ (show ‖(a : ℂ)‖*(δ/6*ρ') ≤ (δ/3)*ρ from by
    rw [Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hAρ (by positivity : 0 ≤ δ/6)).trans_eq (by ring))
  have hE₂ := graphBound_smul_rare (x := x) ((b n : ℂ)*q n) hQ'
  have hE₂' := graphBound_radius_rare hE₂ (show ‖((b n : ℂ)*q n)‖*(δ/3) ≤ (δ/3)*ρ from by
    rw [norm_mul, hExp.unit_phase n, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left hρ (by positivity))
  have hE₃' := graphBound_radius_rare (graphBound_smul_rare (x := x) ((a*s'-s : ℝ) : ℂ)
    (show x.F.energy.graphBound p v ‖y‖ from ⟨y, hy, le_rfl⟩)) hLeadC
  have hQb : (b n : ℂ) • Q (b n) = A (b n)-x.F.o := by
    rw [show Q (b n) = ((b n : ℂ)⁻¹) • (A (b n)-x.F.o) from rfl,
      smul_smul, mul_inv_cancel₀ hbnC, one_smul]
  have hQb' : (b n : ℂ) • Q (b' n) = (a : ℂ) • (A (b' n)-x.F.o) := by
    rw [show Q (b' n) = ((b' n : ℂ)⁻¹) • (A (b' n)-x.F.o) from rfl, smul_smul, ← div_eq_mul_inv, ← Complex.ofReal_div]
  have hIdentity :
      (a : ℂ) • (q n • A (b' n) - x.F.o - ((s' : ℂ) • v + (b' n : ℂ) • u)) +
        ((b n : ℂ)*q n) • (Q (b n)-Q (b' n)) + ((a*s'-s : ℝ) : ℂ) • v =
        q n • A (b n) - z • x.F.o - ((s : ℂ) • v + (b n : ℂ) • u) := by
    have hB : (b n : ℂ) • (Q (b n)-Q (b' n)) =
        A (b n)-x.F.o-(a : ℂ) • (A (b' n)-x.F.o) := by
      rw [smul_sub, hQb, hQb']
    rw [mul_comm (b n : ℂ), ← smul_smul, hB]
    simp only [z, smul_sub, smul_add, smul_smul, sub_smul, mul_sub, mul_one, hβ, Complex.ofReal_sub,
      Complex.ofReal_mul]
    rw [mul_comm (q n) (a : ℂ)]
    abel
  have hFinal := graphBound_add_rare (x := x) (graphBound_add_rare (x := x) hE₁' hE₂') hE₃'
  change x.F.energy.graphBound p
    ((a : ℂ) • (q n • A (b' n)-x.F.o-((s' : ℂ) • v+(b' n : ℂ) • u)) +
      ((b n : ℂ)*q n) • (Q (b n)-Q (b' n)) + ((a*s'-s : ℝ) : ℂ) • v) _ at hFinal
  rw [hIdentity, show A (b n) = _ from closingSpectralRun_vacuum w d hVac hL (b n)] at hFinal
  obtain ⟨e, he, heN⟩ := hFinal
  exact ⟨z, q n, hExp.unit_phase n, e, he, heN.trans_eq (by
    change (δ/3)*ρ + (δ/3)*ρ + (δ/3)*ρ = δ*ρ
    ring)⟩

end QG.Scalar.Dynamics.Radiation
