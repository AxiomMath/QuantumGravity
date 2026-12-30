import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate

/-! The entry strength and upper energy scale at each broad turn. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false

/-- When the linear label vanishes, the priced quadratic scale controls
the entry amplitude. -/
noncomputable def broadLocalStrength (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ)
    (u : Amp) : ℕ → ℝ := by
  classical
  exact if u = 0 then (fun n => broadShareCost W δ a L b n * (b n)^2) else b

theorem BroadShareExpansion.local_strength {c : Constants} {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (hx : BroadShareExpansion c W δ a L b x u v) (hs : SmallSignal L b)
    (hδ : 0 < δ) (ha : 0 < a) :
    let β := broadLocalStrength W δ a L b u
    Tendsto β atTop (𝓝 0) ∧ BroadEntry c L β x ∧ ∀ᶠ n in atTop, |β n| ≤ |b n| := by
  classical
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  dsimp only [broadLocalStrength]
  by_cases hu : u = 0
  · rw [ite_eq_left hu]
    let G := broadShareCost W δ a L b
    have hNonneg (n : ℕ) : 0 ≤ G n * (b n)^2 :=
      mul_nonneg (zero_le_one.trans (broad_share_cost W δ a L b n)) (sq_nonneg _)
    have hRate := broad_share_rate (W := W) hδ ha hs
    have hBound : ∀ᶠ n in atTop, G n * (b n)^2 ≤ |b n| := by
      filter_upwards [hRate.eventually_le_const zero_lt_one] with n hn
      have hG₁ : 1 ≤ G n := broad_share_cost W δ a L b n
      have hG₂ : G n ≤ (G n)^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_left (zero_le_one.trans hG₁) hG₁
      have hProduct : G n * |b n| ≤ 1 :=
        (mul_le_mul_of_nonneg_right hG₂ (abs_nonneg _)).trans hn
      rw [← sq_abs (b n), pow_two, ← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hProduct (abs_nonneg (b n))
    have hAbs : (fun n => |G n * (b n)^2|) = (fun n => G n * (b n)^2) :=
      funext fun n => abs_of_nonneg (hNonneg n)
    have hInput : MiddleInput (fun n => G n * (b n)^2) x := by
      simpa only [hu, smul_zero, sub_zero] using hx.first
    change Tendsto (fun n => G n * (b n)^2) atTop (𝓝 0) ∧
      BroadEntry c L (fun n => G n * (b n)^2) x ∧ ∀ᶠ n in atTop, |G n * (b n)^2| ≤ |b n|
    refine ⟨squeeze_zero' (Eventually.of_forall hNonneg) hBound
      (by simpa only [abs_zero] using hb.abs), ⟨?_, hx.entry.intervals⟩, ?_⟩
    · rw [hAbs]
      exact hInput
    · simpa only [abs_of_nonneg (hNonneg _)] using hBound
  · rw [ite_eq_right hu]
    exact ⟨hb, hx.entry, Eventually.of_forall fun _ => le_rfl⟩

theorem BroadShareExpansion.turn_upper {c : Constants} {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (hx : BroadShareExpansion c W δ a L b x u v) (hs : SmallSignal L b)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ K > (0 : ℝ), ∀ᶠ n in atTop,
      let E := xNorm 0 (toEnergy c (x n))^2
      E ≤ K*(broadLocalStrength W δ a L b u n)^2 ∧ L n * E ≤ L n := by
  let β := broadLocalStrength W δ a L b u
  obtain ⟨hβ, hEntry, _⟩ := hx.local_strength hs hδ ha
  obtain ⟨D, _, hSize⟩ := hEntry.input.size 1
  let C := Real.sqrt c.hbar * D
  let K := 1 + C^2
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg C)
  have hBound : Tendsto (fun n => K*(β n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hβ.pow 2).const_mul K
  refine ⟨K, hK, ?_⟩
  filter_upwards [hSize, hBound.eventually_le_const zero_lt_one, hs.1.eventually_ge_atTop (0 : ℝ)]
    with n hSize hn hl
  intro E
  have hNorm : xNorm 0 (toEnergy c (x n)) ≤ C * |β n| := calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (x n)) :=
      (newton_energy_label c 0 (hEntry.input.valid n) (hEntry.input.weighted n 1)).2
    _ ≤ Real.sqrt c.hbar * (D * |β n|) :=
      mul_le_mul_of_nonneg_left hSize (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
  have hE : E ≤ K*(β n)^2 := calc
    _ ≤ (C * |β n|)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
    _ ≤ _ := by
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  exact ⟨hE, by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hE.trans hn) hl⟩

theorem broadLocalStrength_comp (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ)
    (u : Amp) (φ : ℕ → ℕ) :
    broadLocalStrength W δ a (L ∘ φ) (b ∘ φ) u = broadLocalStrength W δ a L b u ∘ φ := by
  classical
  by_cases hu : u = 0 <;> simp [broadLocalStrength, hu, Function.comp_def, broadShareCost]

end QG.Scalar.Dynamics.Radiation
