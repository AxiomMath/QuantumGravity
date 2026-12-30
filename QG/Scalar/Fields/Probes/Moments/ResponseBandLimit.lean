import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Fields.Returns.Sharp.SharpReturnCompactTail

/-! Convergence from the physical residual bounds on incident spectral bands. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c}

private theorem response_projection_tail_tendsto (A : Spectrum x.H)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (z : x.H.E) :
    Tendsto (fun n => ‖A.P (Ioi (L n)) z‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := sharpReturn_compact_spectral_tail A
    (isCompact_singleton (x := z)) hε
  filter_upwards [hL.eventually (eventually_ge_atTop (M : ℝ))] with n hn
  have hle : ‖A.P (Ioi (L n)) z‖ ≤ ‖A.P (Ioi (M : ℝ)) z‖ := by
    let := A.finite z
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← A.mass _ _ measurableSet_Ioi]
    exact measureReal_mono (Ioi_subset_Ioi hn)
  simpa only [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    hle.trans_lt (hM z (mem_singleton z))

/-- The right-weighted residual converges strongly at the endpoint and
in norm above it. The high-band bound retains the spectral tail of the
weighted input, which vanishes on each fixed vector even at equality. -/
theorem response_right_of_incident_tail (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b δ : ℕ → ℝ} {p C : ℝ}
    (hL : Tendsto L atTop atTop) (hp : 46 / 15 ≤ p) (hδ : Tendsto δ atTop (𝓝 0))
    (hC : 0 ≤ C)
    (hSlope : ∀ᶠ n in atTop, SlopeAt w s (L n) (D (L n)))
    (hBand : ∀ᶠ n in atTop, 0 ≤ δ n ∧ ∀ v z,
      Graph (x.F.energy.power p) v z →
      ‖Canonical.residual w e s D (L n) (b n) v‖ ≤
        δ n * ‖z‖ + C * (1 + L n) ^ (46 / 15 - p) * ‖x.F.energy.P (Ioi (L n)) z‖) :
    ∃ B : ℕ → Op x.H,
      (∀ᶠ n in atTop, FormExtension (x := x)
        (Canonical.residual w e s D (L n) (b n)) p 0 (B n)) ∧
      (p = 46 / 15 → ∀ z, Tendsto (fun n => B n z) atTop (𝓝 0)) ∧
      (46 / 15 < p → Tendsto B atTop (𝓝 0)) := by
  classical
  let A := x.F.energy
  let T (n : ℕ) := Canonical.residual w e s D (L n) (b n)
  let tail (n : ℕ) : ℝ := C * (1 + L n) ^ (46 / 15 - p)
  let bound (n : ℕ) (B : Op x.H) := FormExtension (x := x) (T n) p 0 B ∧
    ‖B‖ ≤ δ n + tail n ∧ ∀ z, ‖B z‖ ≤ δ n * ‖z‖ + tail n * ‖A.P (Ioi (L n)) z‖
  have hA := (Boson.freeOrbit x.F c.quantum).positive
  have hp' : 23 / 15 ≤ p := (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15).trans hp
  have hp₀ : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 46 / 15).trans hp
  have hB : ∀ᶠ n in atTop, ∃ B, bound n B := by
    filter_upwards [hSlope, hBand, hL.eventually (eventually_ge_atTop 1)] with n hs hn hLn
    have htail : 0 ≤ tail n := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
    obtain ⟨B, hForm, hNorm⟩ := response_formExtension_right w e s D hp'
      (add_nonneg hn.1 htail) hs (fun v z hz => by
        calc
          ‖T n v‖ ≤ δ n * ‖z‖ + tail n * ‖A.P (Ioi (L n)) z‖ := hn.2 v z hz
          _ ≤ (δ n + tail n) * ‖z‖ := by
            rw [add_mul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (response_projection_contract A measurableSet_Ioi z) htail))
    refine ⟨B, hForm, hNorm, fun z => ?_⟩
    have hg : Graph (A.power p) (inversePower A p z) z := (inversePowerGraph hA hp₀ _ _).mpr rfl
    have hApply : B z = T n (inversePower A p z) := by
      apply ext_inner_left ℂ
      intro a
      exact hForm a _ a z ((powerZero A _ _).mpr rfl)
        (by simpa only [sub_zero] using hg) (powerDomainAnti hA hp' hg.choose)
    rw [hApply]
    exact hn.2 _ _ hg
  let B (n : ℕ) : Op x.H := if hn : ∃ U, bound n U then hn.choose else 0
  have hUse : ∀ᶠ n in atTop, bound n (B n) := hB.mono fun n hn => by
    simpa only [B, dite_eq_left hn] using hn.choose_spec
  refine ⟨B, hUse.mono fun _ hn => hn.1, ?_, ?_⟩
  · intro hEq z
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hTail := (response_projection_tail_tendsto A hL z).const_mul C
    have hSmall := (hδ.mul_const ‖z‖).add hTail
    rw [zero_mul, mul_zero, add_zero] at hSmall
    apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (B n z)) _ hSmall
    refine hUse.mono fun n hn => ?_
    simpa only [tail, hEq, sub_self, Real.rpow_zero, mul_one] using hn.2.2 z
  · intro hLt
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hScale := tendsto_atTop_add_const_left atTop (1 : ℝ) hL
    have hTail : Tendsto tail atTop (𝓝 0) := by
      simpa only [tail, Function.comp_def, mul_zero, neg_sub] using
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hLt)).comp hScale).const_mul C
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (B n))
      (hUse.mono fun _ hn => hn.2.1) (by simpa only [add_zero] using hδ.add hTail)

/-- The physical three-band bounds give the full response contract, including
all energy splits, idle amplification and both density conclusions.
The left estimate uses the same bounds on the reversed experiment. The
low-band coefficient must vanish along every nonzero shrinking ray. -/
theorem response_of_physical_bands (w : Field x) (e : Canonical.Background x)
    (S : Boson.Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : ∀ s, FixedList s →
      ∃ D, (∀ L : ℝ, 1 ≤ L → SlopeAt w s L (D L)) ∧
        ∀ L b, SmallSignal L b →
          ∃ (δ : ℕ → ℝ) (q₁ q₂ C₁ C₂ M₁ M₂ : ℝ),
            Tendsto δ atTop (𝓝 0) ∧
            0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₂ ≤ 46 / 15 ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
            ∀ᶠ n in atTop, 0 ≤ δ n ∧
              (∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n) ^ (9 / 10 : ℝ)) →
                Graph (x.F.energy.power (46 / 15)) v z →
                ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖) ∧
              (1 / L n ≤ |b n| → ∀ v y : x.H.E,
                (∀ᵐ r ∂x.F.energy.law v, r ≤ L n) →
                v ∈ (x.F.energy.power (23 / 15)).domain →
                Graph (x.F.energy.power q₁) (x.F.scaling (L n) v) y →
                ‖D (L n) v‖ ≤ C₁ * (L n) ^ (3 / 2 : ℝ) * ‖y‖) ∧
              (1 / L n ≤ |b n| → ∀ v y : x.H.E,
                (∀ᵐ r ∂x.F.energy.law v, L n ≤ r) →
                v ∈ (x.F.energy.power (23 / 15)).domain →
                Graph (x.F.energy.power q₂) (x.F.scaling (L n) v) y →
                ‖D (L n) v‖ ≤ C₂ * (L n) ^ (23 / 15 : ℝ) * ‖y‖) ∧
              (|b n| < 1 / L n → ∀ a v z : x.H.E,
                (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc ((L n) ^ (9 / 10 : ℝ)) (L n)) →
                Graph (x.F.energy.power (46 / 15)) v z →
                ResponseSecondFormBound w e s (L n) (b n) a v
                  (M₁ * (L n) ^ (5 / 2 : ℝ) * ‖a‖ * ‖v‖)) ∧
              (|b n| < 1 / L n → ∀ a v z : x.H.E,
                (∀ᵐ r ∂x.F.energy.law v, L n < r) →
                Graph (x.F.energy.power (46 / 15)) v z →
                ResponseSecondFormBound w e s (L n) (b n) a v (M₂ * ‖a‖ * ‖z‖))) :
    Canonical.Response w e := by
  apply response_of_right_forms w e
  intro s hs
  obtain ⟨D, hD, hEst⟩ := h s hs
  refine ⟨classicalResponse_contDiffAt e s, D, hD, fun L b hSmall p hp => ?_⟩
  obtain ⟨δ, q₁, q₂, C₁, C₂, M₁, M₂, hδ, hq₁, hq₂, hq₂', hC₁, hC₂, hM₁, hM₂, hBand⟩ :=
    hEst L b hSmall
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let Cmid := 2 + C₁ * 2 ^ q₁ + ‖k‖ + M₁
  let Chigh := 2 + C₂ * 2 ^ q₂ + ‖k‖ + M₂
  have hLarge := hSmall.1.eventually (eventually_ge_atTop (1 : ℝ))
  have hNonzero : ∀ᶠ n in atTop, b n ≠ 0 := hSmall.2.eventually self_mem_nhdsWithin
  have hRate : Tendsto (fun n => δ n + Cmid * (L n) ^ (-(13 / 50) : ℝ)) atTop (𝓝 0) := by
    have hm := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 50)).comp
      hSmall.1).const_mul Cmid
    simpa only [Function.comp_def, mul_zero, add_zero] using hδ.add hm
  apply response_right_of_incident_tail w e s D hSmall.1 hp hRate
    (C := Chigh) (by unfold Chigh; positivity) (hLarge.mono fun n hn => hD (L n) hn)
  filter_upwards [hBand, hLarge, hNonzero] with n hn hLn hbn
  obtain ⟨hδn, hLow, hSlope₁, hSlope₂, hSecond₁, hSecond₂⟩ := hn
  have hCmid : 0 ≤ Cmid := by unfold Cmid; positivity
  refine ⟨add_nonneg hδn (mul_nonneg hCmid (Real.rpow_nonneg (by linarith) _)), ?_⟩
  intro v z hz
  exact response_threeBand_physical_bound w e s S hF D hLn hbn hp (hD _ hLn)
    hq₁ hq₂ hq₂' hδn hC₁ hC₂ hM₁ hM₂ hLow hSlope₁ hSlope₂ hSecond₁ hSecond₂ hz

end QG.Scalar.Fields
