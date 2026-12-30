import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingCentre
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Fields.Returns.Laws.ScaledHistory

/-! The bounded-count centre estimate in the original comoving amplitude. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_of_ae_eq normAmp_ae_eq normAmp_real_smul toAmp_toEnergy_ae
  weightedAmp_quadratic_sub
  from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History} {r : Amp}

private theorem ordinary_return_cubic (hr : Canonical.ReturnWave e d r) :
    ∃ C ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      let a := toAmp c (Canonical.follow e (scaled t d)) - t ^ 2 • r
      Amplitude a ∧ normAmp a ≤ C * |t| ^ 3 := by
  obtain ⟨C, hC⟩ := hr.2.2 0
  obtain ⟨_, _, _, _, hzero⟩ := scaled_history_smooth e d
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hC] with t ht
  dsimp only
  by_cases h : t = 0
  · subst t
    have hz : toAmp c (Canonical.follow e (scaled 0 d)) =ᵐ[volume] 0 := by
      filter_upwards [hzero] with k hk
      simp [toAmp, weightedAmp, hk]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_smul, sub_zero]
    exact ⟨amplitude_of_ae_eq zero_amplitude hz.symm, by simp [normAmp_ae_eq hz]⟩
  · obtain ⟨_, hv, _, hNorm⟩ := ht h
    let y := Canonical.follow e (scaled t d)
    have hEq : toAmp c (y - t ^ 2 • toEnergy c r) =ᵐ[volume] toAmp c y - t ^ 2 • r := by
      change weightedAmp (y - t ^ 2 • toEnergy c r) _ =ᵐ[volume] toAmp c y - t ^ 2 • r
      rw [weightedAmp_quadratic_sub]
      filter_upwards [toAmp_toEnergy_ae c r] with k hk
      change toAmp c y k - t ^ 2 • toAmp c (toEnergy c r) k = toAmp c y k - t ^ 2 • r k
      rw [hk]
    refine ⟨amplitude_of_ae_eq hv hEq, ?_⟩
    change normAmp (toAmp c y - t ^ 2 • r) ≤ _
    rw [← normAmp_ae_eq hEq]
    exact ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hNorm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private theorem strength_tendsto_zero {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) : Tendsto b atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hb
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop ((max B 0 + 1) / δ ^ 2))] with n hLn hScale
  rw [Real.dist_eq, sub_zero]
  by_contra! hn
  have hSq : δ ^ 2 ≤ (b n) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hn 2
  have hLeft := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hScale
  have hRight := mul_le_mul_of_nonneg_left hSq (zero_le_one.trans hLn)
  have hCount : L n * b n ^ 2 ≤ B := hB n
  linarith [le_max_left B 0]

/-- The exact canonical endpoint has ordinary amplitude error at most
`C * |b| * |L b²|`, including zero strengths, and hence converges to its
count label in amplitude L² at bounded counts. -/
theorem rareReturn_outgoing_canonical_centre (hr : Canonical.ReturnWave e d r)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) :
    (∀ᶠ n in atTop, Amplitude (toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
    Tendsto (fun n => normAmp (L n • toAmp c (Canonical.follow e (scaled (b n) d)) -
      countScale L b n • r)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCubic⟩ := ordinary_return_cubic hr
  have hb₀ := strength_tendsto_zero hL hb
  obtain ⟨B, hB⟩ := hb
  refine ⟨(hb₀.eventually hCubic).mono (fun n hn => ?_), ?_⟩
  · rw [← sub_add_cancel (toAmp c (Canonical.follow e (scaled (b n) d))) (b n ^ 2 • r)]
    exact amplitude_add hn.1 (line_valid hr.1 _)
  have hRate : Tendsto (fun n => (max B 0 * C) * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hb₀.abs.const_mul (max B 0 * C)
  apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hRate
  filter_upwards [hb₀.eventually hCubic, hL.eventually (eventually_ge_atTop 0)] with n hn hLn
  change normAmp (L n • toAmp c (Canonical.follow e (scaled (b n) d)) -
    countScale L b n • r) ≤ _
  rw [show L n • toAmp c (Canonical.follow e (scaled (b n) d)) - countScale L b n • r =
      L n • (toAmp c (Canonical.follow e (scaled (b n) d)) - b n ^ 2 • r) by
        rw [countScale, smul_sub, smul_smul],
    normAmp_real_smul _ hn.1, abs_of_nonneg hLn]
  calc
    _ ≤ L n * (C * |b n| ^ 3) := mul_le_mul_of_nonneg_left hn.2 hLn
    _ = countScale L b n * (C * |b n|) := by rw [countScale, ← sq_abs (b n)]; ring
    _ ≤ max B 0 * (C * |b n|) :=
      mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left _ _)) (mul_nonneg hC (abs_nonneg _))
    _ = _ := by ring

/-- Apply the fitted-history error after the original output map `T`.
The label `g` remains the registered label from the reached word. -/
theorem rareReturn_outgoing_centre_of_fitted_endpoint (hr : Canonical.ReturnWave e d r)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (T : ℝ → Amp → Amp) (yFit g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hMap : ∀ᶠ n in atTop, g n =ᵐ[volume] L n • toAmp c (T (L n) (yFit n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hFit : ∀ᶠ n in atTop, normAmp (toAmp c (T (L n) (yFit n)) -
      toAmp c (Canonical.follow e (scaled (b n) d))) ≤ b n ^ 2 * ε n) :
    Tendsto (fun n => normAmp (g n - countScale L b n • r)) atTop (𝓝 0) := by
  obtain ⟨hValid, hCanonical⟩ := rareReturn_outgoing_canonical_centre hr hL hb
  obtain ⟨B, hB⟩ := hb
  let a (n : ℕ) := toAmp c (Canonical.follow e (scaled (b n) d))
  have hScaled : Tendsto (fun n => normAmp (g n - L n • a n)) atTop (𝓝 0) := by
    have hRate : Tendsto (fun n => max B 0 * |ε n|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hε.abs.const_mul (max B 0)
    apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hRate
    filter_upwards [hValid, hMap, hFit, hL.eventually (eventually_ge_atTop 1)]
      with n hValid hMap hFit hLn
    let u := toAmp c (T (L n) (yFit n)) - a n
    have hDiff : g n - L n • a n =ᵐ[volume] L n • u := by
      rw [smul_sub]
      exact hMap.sub EventuallyEq.rfl
    have huScaled := amplitude_of_ae_eq (amplitude_sub (hg n) (line_valid hValid _)) hDiff
    have hPos : 0 < L n := zero_lt_one.trans_le hLn
    have hu : Amplitude u := by
      have hInv := line_valid huScaled (L n)⁻¹
      rwa [inv_smul_smul₀ hPos.ne'] at hInv
    change normAmp (g n - L n • a n) ≤ _
    rw [normAmp_ae_eq hDiff, normAmp_real_smul _ hu, abs_of_pos hPos]
    calc
      _ ≤ L n * (b n ^ 2 * ε n) := mul_le_mul_of_nonneg_left hFit hPos.le
      _ = countScale L b n * ε n := by rw [countScale, mul_assoc]
      _ ≤ countScale L b n * |ε n| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hPos.le (sq_nonneg _))
      _ ≤ max B 0 * |ε n| :=
        mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left _ _)) (abs_nonneg _)
  have hTotal : Tendsto (fun n => normAmp (g n - L n • a n) +
      normAmp (L n • a n - countScale L b n • r)) atTop (𝓝 0) := by
    simpa only [zero_add] using hScaled.add hCanonical
  apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hTotal
  filter_upwards [hValid] with n hn
  have hA : Amplitude (g n - L n • a n) := amplitude_sub (hg n) (line_valid hn _)
  have hR : Amplitude (L n • a n - countScale L b n • r) :=
    amplitude_sub (line_valid hn _) (line_valid hr.1 _)
  change normAmp (g n - countScale L b n • r) ≤ _
  rw [← ampLp_norm (amplitude_sub (hg n) (line_valid hr.1 _)), ← ampLp_norm hA, ← ampLp_norm hR,
    ← show ampLp (g n - L n • a n) + ampLp (L n • a n - countScale L b n • r) =
      ampLp (g n - countScale L b n • r) by rw [← ampLp_add hA hR, sub_add_sub_cancel]]
  exact norm_add_le _ _

/-- The fitted endpoint and normalized reached estimate use the same
registered displacement label and the same scalar phase. -/
theorem rareReturn_outgoing_finite_norm_of_fitted_endpoint (w : Field x)
    (hr : Canonical.ReturnWave e d r) (L b γ : ℕ → ℝ)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (T : ℝ → Amp → Amp) (yFit g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hMap : ∀ᶠ n in atTop, g n =ᵐ[volume] L n • toAmp c (T (L n) (yFit n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hFit : ∀ᶠ n in atTop, normAmp (toAmp c (T (L n) (yFit n)) -
      toAmp c (Canonical.follow e (scaled (b n) d))) ≤ b n ^ 2 * ε n)
    (hReached : ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => (S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v) -
        x.F.free (duration d) v) atTop (𝓝 0)) :
    ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v -
        rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0) :=
  rareReturn_outgoing_finite_norm_of_centre w d r L b γ S hF hL hb hr.1 g hg
    (rareReturn_outgoing_centre_of_fitted_endpoint hr hL hb T yFit g hg hMap hε hFit) hReached

end QG.Scalar.Fields
