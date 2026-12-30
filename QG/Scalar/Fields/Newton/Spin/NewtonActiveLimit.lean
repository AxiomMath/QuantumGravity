import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import Mathlib.Topology.Sequences

/-! Uniform decay in the dyadic index from sequential decay on the active collar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical.CellRegion

set_option autoImplicit false

/-- The active energy collar confines the ratios of any counterexample
sequence to a compact positive interval and forces the dyadic indices to grow. -/
theorem newton_active_limit {c : Constants} {a E : ℝ} (ha : 0 < a) (hE : 0 < E)
    {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 E)) (err : ℝ → ℕ → ℝ)
    (hZero : ∀ L i, movingOrderedWaitTaylorMassProfile c a (L / scale i * e L) = 0 → err L i = 0)
    (hSeq : ∀ (L : ℕ → ℝ) (i : ℕ → ℕ), Tendsto L atTop atTop → Tendsto i atTop atTop →
      (∀ n, 0 < L n) →
      (∀ n, movingOrderedWaitTaylorMassProfile c a (L n / scale (i n) * e (L n)) ≠ 0) →
      ∀ s > (0 : ℝ), Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s) →
        Tendsto (fun n => err (L n) (i n)) atTop (𝓝 0)) :
    ∀ η > (0 : ℝ), ∀ᶠ L in atTop, ∀ i, |err L i| ≤ η := by
  intro η hη
  by_contra! hfail
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let lo := (5 / 8 : ℝ) * (c.mass * a) / (2 * E)
  let hi := (7 / 4 : ℝ) * (c.mass * a) / (E / 2)
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hhi : 0 < hi := by dsimp only [hi]; positivity
  have hEnergy : ∀ᶠ L in atTop, e L ∈ Icc (E / 2) (2 * E) := by
    filter_upwards [he.eventually (eventually_gt_nhds (half_lt_self hE)),
      he.eventually (eventually_lt_nhds (show E < 2 * E by linarith))] with L hLo hHi
    exact ⟨hLo.le, hHi.le⟩
  obtain ⟨L₀, hEnergy₀⟩ := eventually_atTop.mp hEnergy
  have hChoose (n : ℕ) : ∃ (L : ℝ) (i : ℕ),
      max L₀ (max 1 (hi * scale n)) ≤ L ∧ η < |err L i| := by
    obtain ⟨L, hL, i, hi⟩ := frequently_atTop.mp hfail (max L₀ (max 1 (hi * scale n)))
    exact ⟨L, i, hL, hi⟩
  choose L i hL hBad using hChoose
  have hLpos (n : ℕ) : 0 < L n :=
    zero_lt_one.trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans (hL n)))
  have hAct (n : ℕ) : movingOrderedWaitTaylorMassProfile c a (L n / scale (i n) * e (L n)) ≠ 0 := by
    intro hz
    have hb := hBad n
    rw [hZero _ _ hz, abs_zero] at hb
    exact hη.not_gt hb
  have hScale (j : ℕ) : 0 < scale j := by unfold scale; positivity
  let q (n : ℕ) := L n / scale (i n)
  have hq (n : ℕ) : q n ∈ Icc lo hi := by
    have hCol := movingOrderedWaitTaylorMassProfile_support c ha (hAct n)
    have heₙ := hEnergy₀ (L n) ((le_max_left _ _).trans (hL n))
    have hq₀ : 0 ≤ q n := (div_pos (hLpos n) (hScale (i n))).le
    refine ⟨(div_le_iff₀ (by positivity : 0 < 2 * E)).mpr ?_, (le_div_iff₀ (half_pos hE)).mpr ?_⟩
    · exact hCol.1.le.trans (mul_le_mul_of_nonneg_left heₙ.2 hq₀)
    · exact (mul_le_mul_of_nonneg_left heₙ.1 hq₀).trans hCol.2.le
  have hGrow (n : ℕ) : hi * scale n ≤ L n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hL n))
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_mono hGrow
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hhi)
  have hitop : Tendsto i atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    have hUpper := (div_le_iff₀ (hScale (i n))).mp (hq n).2
    have h : scale n ≤ scale (i n) :=
      (mul_le_mul_iff_right₀ hhi).mp ((hGrow n).trans (by simpa only [mul_comm] using hUpper))
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  obtain ⟨s, hs, k, hk, hlim⟩ := isCompact_Icc.tendsto_subseq hq
  have hErr := hSeq (L ∘ k) (i ∘ k) (hLtop.comp hk.tendsto_atTop) (hitop.comp hk.tendsto_atTop)
    (fun n => hLpos (k n)) (fun n => hAct (k n)) s (hlo.trans_le hs.1) hlim
  have hSmall := hErr.abs.eventually (eventually_lt_nhds (show |(0 : ℝ)| < η by simpa only [abs_zero]))
  obtain ⟨n, hn⟩ := hSmall.exists
  exact hn.not_gt (hBad (k n))

end QG.Scalar.Fields
