import QG.Scalar.Integration.Propagation.RegisteredShiftBand
import QG.Scalar.Integration.Propagation.RegisteredShiftMiss
import QG.Scalar.Integration.Propagation.RegisteredShiftWindows

/-! On the two original body heads the total energy fixes a common
retained dyad. Choose that dyad at a fixed comparison constant, before
enlarging the central band. This keeps the filling bounds uniform as
the band, low threshold and table floor are taken in order. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Fields
open Canonical.BindingRanges (scale)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {R₀ l u a b : ℝ}

private theorem widen {d E C₀ C : ℝ} (h₀ : 0 < C₀) (hC : C₀ ≤ C) (hd : 0 ≤ d)
    (h : E ∈ Icc (d / C₀) (C₀ * d)) : E ∈ Icc (d / C) (C * d) :=
  ⟨(div_le_div_of_nonneg_left hd h₀ hC).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hC hd)⟩

/-- One test for the fixed compression and the old moving cells.
The large floor depends on the low multiplier, but is independent
of the section, copy and price set, including at every later table. -/
theorem body_window (c : Constants) (hl : 0 < l) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hR : Real.exp 1 ≤ R₀) (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)
    {w : ℝ → ℝ} (hw : subpower atTop id w 0) :
    ∀ᶠ C : ℝ in atTop, ∀ hC : 1 ≤ C, ∀ᶠ K : ℝ in atTop, ∀ᶠ B₀ : ℝ in atTop,
      ∀ᶠ m : ℕ in atTop, ∀ j : ℕ,
      let A := scale m
      let W := r j ^ (5/3 : ℝ)
      let R := rows c hC hR top order K w
      A ^ (5/3 : ℝ) ∈ Icc (l * W) (u * W) →
      ∀ {n : ℕ} {k : Shell n} {σ : Spins n},
        Body.energy c k ∈ Icc (a * W) (b * W) →
        Body.energy c k - Body.bandSum c k (Body.filling A) ≤ 20 * A ^ (17/16 : ℝ) →
        (∀ i, σ i ≠ sc → frequency c (k i) ≤ 1) →
        ¬ R.low n k σ ∧ R.Window B₀ j n k σ := by
  obtain ⟨H, hH, dyad⟩ := exists_vacancy_dyad ha hb
  have hH₀ := zero_lt_one.trans_le hH
  obtain ⟨C₀, _, d₀, hd₀, band⟩ :=
    body_band (div_pos hl hH₀) (mul_pos hu hH₀) hH₀
  filter_upwards [eventually_ge_atTop C₀, eventually_ge_atTop H] with C hC₀ hCH hC
  filter_upwards [old_window c ha hb hR top R₀, eventually_ge_atTop (100:ℝ)] with K old hK
  obtain ⟨d₁, miss⟩ := eventually_atTop.mp (body_miss c hC hK hw)
  filter_upwards [old] with B₀ win
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have hs' := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/3)).comp hs
  filter_upwards [hs.eventually_ge_atTop 1, hs'.eventually_ge_atTop (u * H * max d₀ d₁)]
    with m hA large j A W R price n k σ energy rest tt
  obtain ⟨i, first, idx, lo, hi, energies⟩ := dyad H le_rfl j
  let d := (2 : ℝ)^i.2.2
  have hd : 0 < d := zpow_pos (by norm_num) _
  have low : l / H * d ≤ A ^ (5/3 : ℝ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left lo hl.le).trans price.1
  have high : A ^ (5/3 : ℝ) ≤ u * H * d := by
    rw [mul_assoc]
    exact price.2.trans (mul_le_mul_of_nonneg_left hi hu.le)
  have hd' : max d₀ d₁ ≤ d := le_of_mul_le_mul_left (large.trans high) (mul_pos hu hH₀)
  have h₀ := (le_max_left _ _).trans hd'
  have h₁ := (le_max_right _ _).trans hd'
  have he := energies _ energy
  have he' := widen hH₀ hCH hd.le he
  have fill := band C hC₀ d h₀ k hA low high he.2 (rest.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
      (by norm_num)))
  refine ⟨miss d h₁ (patch c C) he' fill tt, win hC order w j energy ?_⟩
  intro late
  refine ⟨i, idx, ?_⟩
  have hi₂ : i.1 ≠ 2 := by rw [first]; decide
  obtain ⟨hlo, hhi⟩ := widen hH₀ hCH hd.le (E := W) ⟨lo, hi⟩
  simp only [responseRetainedTest, hi₂, ite_false, idx]
  refine ⟨late, hlo, hhi, he', ?_, Or.inl fill⟩
  rintro ⟨q, hq, hbig, _⟩
  have hPower := Real.one_le_rpow (hd₀.trans h₀) (by norm_num : (0:ℝ) ≤ 3/20)
  exact (tt q hq).not_gt (hPower.trans_lt hbig)

end QG.Scalar.Integration.RegisteredShift
