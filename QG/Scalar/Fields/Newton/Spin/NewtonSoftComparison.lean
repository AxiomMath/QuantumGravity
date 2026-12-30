import QG.Scalar.Fields.Newton.Activation.NewtonCopyLimit
import QG.Scalar.Fields.Newton.Activation.NewtonGramSoft

/-! Uniform convergence of the signed soft value in physical energy units. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Spectral
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false

/-- Once the two raw Taylor values are close to the same scalar, the ordered
soft value is close to its energy conversion uniformly in the controlled stage and the radius. -/
theorem newton_soft_comparison {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) {a b₀ C₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) :
    ∀ ε > (0 : ℝ), ∃ J : ℕ, ∃ B > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ (j : ℕ), J ≤ j → ∀ (b : ℝ), B ≤ b →
        ∀ {F : Profiles} {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j : ℝ) ^ 18}
          {ℓ : ℝ} {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}
          (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass / 4800) hj hb hbj hℓ ps),
          W.controls → ∀ {r : ℝ}, 0 < r → ∀ {f : Amp}, Amplitude f →
            (∀ l, Amplitude (weightAmp (labelWeight l) f)) → Amplitude (toEnergy c f) →
            L * normAmp (toEnergy c f) ^ 2 / 4 ≤ c.mass * a * r →
            ∀ (w : ℝ → ℝ × ℝ × ℝ) (x₀ : ℝ),
              (∀ q, q = 1 ∨ q = 2 → |(w q).1| ≤ b₀ * a ^ 3 / 2 ∧
                |(w q).2.1| ≤ (4 * c.mass * a) ^ 3 + L ^ (-1 + 5 / 4096 : ℝ) ∧
                |(w q).2.2| ≤ b⁻¹ * (4 * c.mass * a) ^ 3 + L ^ (-1 + 5 / 4096 : ℝ) ∧
                |(w q).1 - x₀| ≤ η) →
              |newtonGramSoftValue W f L r w - c.mass⁻¹ ^ 2 * x₀| ≤ ε := by
  intro ε hε
  have hmass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let η := (ε/4)/(c.mass⁻¹ ^ 2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨J, B, hB, δ, hδ, hCopy⟩ := newton_copy_limit (c := c) ha hb₀ hC₀ hη
  obtain ⟨_, _, hRead⟩ := newton_ordered_value S hFree ha
  have hZero : Graph ((S.fock c.hbar).energy.power 1) (0 : x.H.E) 0 :=
    graphMem.mpr ((S.fock c.hbar).energy.power 1).graph.zero_mem
  have hDecay : Tendsto (fun L : ℝ => L ^ (-1 + 5 / 4096 : ℝ)) atTop (𝓝 0) := by
    rw [show (-1 + 5 / 4096 : ℝ) = -(1 - 5 / 4096) by ring]
    exact tendsto_rpow_neg_atTop (show 0 < (1 - 5 / 4096 : ℝ) by norm_num)
  refine ⟨J, B, hB, η, hη, ?_⟩
  filter_upwards [hDecay.eventually_le_const hδ, eventually_ge_atTop (1 : ℝ)] with L hLδ hL
  intro j hjJ b hbB F hj hb hbj ℓ hℓ ps W hW r hr f hf hfW hE hLower w x₀ hw
  let z (q : ℝ) := newtonOrderedCenter c F j q r (trialOrderedHeight b) f L
  let t (q : ℝ) := newtonOrderedCopyValue c a j b W.saturation W.slack (z q) (w q)
  have hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  let v := c.mass⁻¹ ^ 2 * x₀
  have hConv : 0 < c.mass⁻¹ ^ 2 := by positivity
  have hEdge (q : ℝ) (hq : q = 1 ∨ q = 2) : |t q - v| ≤ ε / 2 := by
    obtain ⟨hm, hUnit, hReserve, hTaylor⟩ := hw q hq
    have hz : ‖z q‖ ≤ 16 * a := (hRead F j q r _ hr hh hL hf hfW hE hLower hZero).1
    have h := hCopy j hjJ b hbB W hW (z q) (w q) _ hLδ hz hm hUnit hReserve
    let y := newtonBiasedCopyValue c a j b W.saturation W.slack (z q) (w q)
    change |c.mass⁻¹ ^ 2 * y - c.mass⁻¹ ^ 2 * x₀| ≤ ε / 2
    rw [← mul_sub, abs_mul, abs_of_pos hConv, show y - x₀ = (y - (w q).1) + ((w q).1 - x₀) by ring]
    have h₁ : c.mass⁻¹ ^ 2 * |y - (w q).1| ≤ ε/4 := (le_div_iff₀' hConv).mp h
    have h₂ := (le_div_iff₀' hConv).mp hTaylor
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hConv.le).trans ?_
    rw [mul_add]
    linarith only [h₁,h₂]
  have h₁ := hEdge 1 (Or.inl rfl)
  have h₂ := hEdge 2 (Or.inr rfl)
  have hDiff : |t 1 - t 2| ≤ ε := by
    rw [show t 1 - t 2 = (t 1 - v) + (v - t 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm v (t 2)]
    linarith only [h₁, h₂]
  let s := trialOrderedSineSymbol a (z 1)
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hCoeff : |(1 / 7 : ℝ) * s ^ 2| ≤ 1 / 7 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs s]
    exact mul_le_of_le_one_right (by norm_num)
      ((pow_le_pow_left₀ (abs_nonneg s) hs 2).trans_eq (one_pow 2))
  rw [show newtonGramSoftValue W f L r w - v =
      (t 1 - v) + (1 / 7 : ℝ) * s ^ 2 * (t 1 - t 2) by
    change t 1 + (1 / 7 : ℝ) * s ^ 2 * (t 1 - t 2) - v = _
    ring]
  calc
    _ ≤ |t 1 - v| + |(1 / 7 : ℝ) * s ^ 2| * |t 1 - t 2| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ ε / 2 + (1 / 7) * ε := add_le_add h₁ (mul_le_mul hCoeff hDiff (abs_nonneg _) (by norm_num))
    _ ≤ ε := by linarith only [hε]

end QG.Scalar.Fields
