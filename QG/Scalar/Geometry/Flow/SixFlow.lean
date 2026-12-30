import QG.Scalar.Geometry.Flow.CutContinue
import QG.Scalar.Geometry.Flow.EnergyCoercive
import QG.Scalar.Geometry.Flow.SixGrowth
import Mathlib.Analysis.Calculus.MeanValue

/-! Cutoff-independent signed lifespan for small order-six data. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

private theorem energy_below_level {E E' : ℝ → ℝ} {T b D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t)
    (hb : ∀ t ∈ Icc 0 T, E t ≤ b → |E' t| ≤ D)
    (hgap : E 0 + D * T < b) : ∀ t ∈ Icc 0 T, E t < b := by
  intro t ht
  by_contra! hbt
  have h₀ : E 0 < b :=
    (le_add_of_nonneg_right (mul_nonneg hD (ht.1.trans ht.2))).trans_lt hgap
  have hcont : ContinuousOn E (Icc 0 T) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  let S := Icc 0 T ∩ E ⁻¹' {b}
  have hhit {u : ℝ} (hu : u ∈ Icc 0 T) (hbu : b ≤ E u) :
      ∃ v ∈ Icc 0 u, E v = b :=
    intermediate_value_Icc hu.1 (hcont.mono (Icc_subset_Icc_right hu.2)) ⟨h₀.le, hbu⟩
  obtain ⟨v, hv, hvb⟩ := hhit ht hbt
  have hS : S.Nonempty := ⟨v, ⟨hv.1, hv.2.trans ht.2⟩, hvb⟩
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hS continuous_id.continuousOn
  have hab : E a = b := ha.2
  have hsub : Icc (0 : ℝ) a ⊆ Icc 0 T := Icc_subset_Icc_right ha.1.2
  have hbefore (u : ℝ) (hu : u ∈ Icc 0 a) : E u ≤ b := by
    by_contra! hbu
    obtain ⟨w, hw, hwb⟩ := hhit (hsub hu) hbu.le
    have hwS : w ∈ S := ⟨⟨hw.1, hw.2.trans (hsub hu).2⟩, hwb⟩
    have hle : a ≤ w := hmin hwS
    have hwu : w = u := le_antisymm hw.2 (hu.2.trans hle)
    exact hbu.ne (hwu ▸ hwb).symm
  have hmean := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u (hsub hu)).hasDerivWithinAt)
    (fun u hu => by simpa only [Real.norm_eq_abs] using hb u (hsub hu) (hbefore u hu))
    (left_mem_Icc.mpr ha.1.1) (right_mem_Icc.mpr ha.1.1)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg ha.1.1] at hmean
  have hadd : E a ≤ E 0 + D * a := by linarith [le_abs_self (E a - E 0)]
  have hduration := add_le_add (le_refl (E 0)) (mul_le_mul_of_nonneg_left ha.1.2 hD)
  exact ((hadd.trans hduration).trans_lt hgap).ne hab

private theorem energy_below_level_signed {E E' : ℝ → ℝ} {T b D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ t, |t| ≤ T → HasDerivAt E (E' t) t)
    (hb : ∀ t, |t| ≤ T → E t ≤ b → |E' t| ≤ D)
    (hgap : E 0 + D * T < b) : ∀ t, |t| ≤ T → E t < b := by
  have hpos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) : |u| ≤ T := by
    rw [abs_of_nonneg hu.1]
    exact hu.2
  intro t ht
  by_cases hnonneg : 0 ≤ t
  · exact energy_below_level hD (fun u hu => hd u (hpos hu))
      (fun u hu => hb u (hpos hu)) hgap t ⟨hnonneg, (abs_le.mp ht).2⟩
  · have hneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) : |-u| ≤ T := by
      simpa only [abs_neg] using hpos hu
    have hrev (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
        HasDerivAt (fun v => E (-v)) (-E' (-u)) u := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hd (-u) (hneg hu)).comp u (hasDerivAt_id u).neg
    have hrevb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) (hbu : E (-u) ≤ b) :
        |-E' (-u)| ≤ D := by simpa only [abs_neg] using hb (-u) (hneg hu) hbu
    have ht' : -t ∈ Icc (0 : ℝ) T :=
      ⟨neg_nonneg.mpr (le_of_not_ge hnonneg), neg_le.mpr (abs_le.mp ht).1⟩
    simpa only [neg_neg] using
      energy_below_level hD hrev hrevb (by simpa only [neg_zero] using hgap) (-t) ht'

private theorem phaseNorm_ae_eq {m : ℕ} {y z : Amp} (h : y =ᵐ[volume] z) :
    xNorm m y = xNorm m z := by
  have hp : pairAmp (xWeight m y) (xWeight m y) = pairAmp (xWeight m z) (xWeight m z) := by
    apply integral_congr_ae
    filter_upwards [h] with k hk
    simp only [xWeight, weightedAmp, hk]
  simp only [xNorm, normAmp, hp]

variable {c : Constants} {B : StationaryEnergy c}

/-- Positive and negative Galerkin lifespans of order the inverse data size,
with a common strict margin in the phase ball, uniformly in the cutoff. -/
theorem PhaseGradient.six_flow (G : PhaseGradient B) {r : ℝ} (hr : 0 < r)
    (h : G.TameRemainders r) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧ ∀ {s : ℝ}, 0 < s → s ≤ r₀ →
      ∃ δ₀ > 0, ∃ τ > 0, ∃ K ≥ (1 : ℝ), K * δ₀ < s / 2 ∧
        ∀ y, SmoothEnergy y → ∀ δ : ℝ, xNorm 6 y ≤ δ → δ ∈ Ioc 0 δ₀ → ∀ N : ℕ,
          ∃ f, solves s (fun z => energyCutoff N (G.grad z)) (energyCutoff N y) f (τ / δ) ∧
            ∀ t, |t| ≤ τ / δ → xNorm 6 (f t) ≤ K * δ := by
  obtain ⟨rG, hrG, hrGG, L, hL, hgrowth⟩ := G.six_growth hr h
  obtain ⟨rE, hrE, _, hcoerce⟩ := G.sobolev_coercive
  obtain ⟨rC, hrC, _, hcontinue⟩ := G.cut_continue
  obtain ⟨C, hC, hcoerce₆⟩ := hcoerce 6
  let r₀ := min rG (min rE rC)
  have hr₀G : r₀ ≤ rG := min_le_left _ _
  have hr₀E : r₀ ≤ rE := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀C : r₀ ≤ rC := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₀, lt_min hrG (lt_min hrE hrC), hr₀G.trans hrGG, ?_⟩
  intro s hs hsr
  let K := 2 * C
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let δ₀ := min 1 (s / 4) / K
  let τ := C / (L * K ^ 3)
  have hτ : 0 < τ := div_pos hCpos (mul_pos hL (pow_pos hKpos _))
  have hmargin : K * δ₀ = min 1 (s / 4) := by
    dsimp [δ₀]
    rw [mul_comm, div_mul_cancel₀ _ hKpos.ne']
  have hmargin' : K * δ₀ < s / 2 := by
    rw [hmargin]
    exact (min_le_right _ _).trans_lt (by linarith)
  refine ⟨δ₀, div_pos (lt_min zero_lt_one (by linarith)) hKpos, τ, hτ,
    K, hK, hmargin', ?_⟩
  intro y hy δ hsmall hδ N
  have hKδ : 0 ≤ K * δ := mul_nonneg hKpos.le hδ.1.le
  have hKδ₀ : K * δ ≤ K * δ₀ := mul_le_mul_of_nonneg_left hδ.2 hKpos.le
  have hKδ₁ : K * δ ≤ 1 := hKδ₀.trans (hmargin.trans_le (min_le_left _ _))
  have hyball : inBall (s / 2) y := by
    refine ⟨hy 2, ?_⟩
    calc
      xNorm 2 y ≤ xNorm 6 y := (lower_X (by decide : 2 ≤ 6) (hy 6)).2
      _ ≤ δ := hsmall
      _ ≤ K * δ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hδ.1.le
      _ < s / 2 := hKδ₀.trans_lt hmargin'
  have hT : 0 < τ / δ := div_pos hτ hδ.1
  have hflowBound {U : ℝ} (hU : 0 < U) (hUT : U ≤ τ / δ) {f : ℝ → Amp}
      (hf : solves s (fun z => energyCutoff N (G.grad z)) (energyCutoff N y) f U) :
      ∀ t, |t| ≤ U → xNorm 6 (f t) ≤ K * δ := by
    let A := fun t => B.sobolevEnergy 6 (f t)
    let b := 4 * C * δ ^ 2
    let D := L * (K * δ) ^ 3
    have hco (t : ℝ) (ht : |t| ≤ U) :
        xNorm 6 (f t) ^ 2 ≤ C * A t ∧ A t ≤ C * xNorm 6 (f t) ^ 2 := by
      have hp := hf.2 t (abs_le.mp ht)
      exact hcoerce₆ (f t) ⟨hp.1.1, hp.1.2.trans_le (hsr.trans hr₀E)⟩ hp.2.1
    have hthreshold (t : ℝ) (ht : |t| ≤ U) (htb : A t ≤ b) : xNorm 6 (f t) ≤ K * δ := by
      apply le_of_sq_le_sq _ hKδ
      calc
        _ ≤ C * A t := (hco t ht).1
        _ ≤ C * b := mul_le_mul_of_nonneg_left htb hCpos.le
        _ = _ := by dsimp [b, K]; ring
    have hnorm₀ : xNorm 6 (f 0) ≤ δ :=
      (phaseNorm_ae_eq hf.1).trans_le ((cutoff_order_bound N (hy 6)).2.trans hsmall)
    have hA₀ : A 0 ≤ C * δ ^ 2 := ((hco 0 (by simpa only [abs_zero] using hU.le)).2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hnorm₀ 2) hCpos.le)
    have hder (t : ℝ) (ht : |t| ≤ U) :
        HasDerivAt A (deriv A t) t ∧ (A t ≤ b → |deriv A t| ≤ D) := by
      obtain ⟨d, hd, hb⟩ := hgrowth (hsr.trans hr₀G) hf t ht
      have hEq : deriv A t = d := hd.deriv
      rw [hEq]
      refine ⟨hd, fun htA => ?_⟩
      have hx := hthreshold t ht htA
      exact (hb (hx.trans hKδ₁)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (xNorm_nonneg _ _) hx 3) hL.le)
    have hD : 0 ≤ D := mul_nonneg hL.le (pow_nonneg hKδ _)
    have htime : D * (τ / δ) = C * δ ^ 2 := by
      dsimp only [D, τ]
      field_simp [hδ.1.ne', hL.ne', hKpos.ne']
    have hgap : A 0 + D * U < b := by
      have hAU := add_le_add hA₀ (mul_le_mul_of_nonneg_left hUT hD)
      rw [htime] at hAU
      have hprod : 0 < C * δ ^ 2 := mul_pos hCpos (pow_pos hδ.1 _)
      exact hAU.trans_lt (by dsimp [b]; nlinarith only [hprod])
    intro t ht
    exact hthreshold t ht (energy_below_level_signed hD (fun u hu => (hder u hu).1)
      (fun u hu => (hder u hu).2) hgap t ht).le
  obtain ⟨f, hf, _⟩ := hcontinue N hs (hsr.trans hr₀C) hT hyball
    (fun U hU hUT f hf _ t ht =>
      ((lower_X (by decide : 2 ≤ 6) ((hf.2 t (abs_le.mp ht)).2.1 6)).2.trans
        (hflowBound hU hUT hf t ht)).trans (hKδ₀.trans hmargin'.le))
  exact ⟨f, hf, hflowBound hT le_rfl hf⟩

end QG.Scalar.Geometry.Dirichlet
