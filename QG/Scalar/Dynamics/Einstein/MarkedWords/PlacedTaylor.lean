import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameWait
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! The quadratic remainder of a signed Stone kick in placed coordinates. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Integration (PowerOrderOn)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- Two applications of the signed generator price control the second Stone
column. Conjugation by the physical frame preserves the remainder norm. -/
theorem placed_kick_taylor {c : Constants} {x : Realized c} (f : Factors x)
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hIn : PowerOrderOn x.F.energy f.placement.symm univ (46/15) 3) (z : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {v y d : x.H.E},
      Graph (x.F.energy.power (46/15)) v y →
      let g := t • dilate L (amplitude c.hbar z)
      Graph (w.Φ g).operator (priceFrame f v) d → ∀ τ : ℝ,
        ‖(priceFrame f).symm (w.W (τ • g) (priceFrame f v)) - v -
          ((τ : ℂ)*Complex.I) • ((priceFrame f).symm d)‖ ≤
          τ^2 * (C * L^(3 : ℝ) * ‖y‖) := by
  obtain ⟨I, _, hUndo⟩ := hIn
  obtain ⟨A, hA, hFirst⟩ := mid_kick_generator w a S B hx hF z 2
  obtain ⟨D, hD, hSecond⟩ := mid_kick_generator w a S B hx hF z 0
  let C := max 1 (D*A*I)
  refine ⟨C, le_max_left .., ?_⟩
  intro L hL t ht v y d hy g hd τ
  let Γ := priceFrame f
  obtain ⟨u, hu, huN⟩ := hUndo v (mem_univ v) y hy
  have hInput : Graph (x.F.energy.power ((2+1 : ℕ) : ℝ)) (x.J.symm (Γ v)) u := by
    change Graph _ (x.J.symm (x.J (f.placement.symm v))) u
    rwa [x.J.symm_apply_apply, show ((2+1 : ℕ) : ℝ) = 3 by norm_num]
  obtain ⟨d₁, hd₁, b, hb, hbN⟩ := hFirst hL t ht hInput
  have hEq : d₁ = d := graphUnique hd₁ hd
  subst d₁
  obtain ⟨a₁, ha₁, ha₁N⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (by norm_num : ((0+1 : ℕ) : ℝ) ≤ (2 : ℕ)) hb
  obtain ⟨e, he, e₀, he₀, he₀N⟩ := hSecond hL t ht ha₁
  rw [Nat.cast_zero, powerZero] at he₀
  rw [← he₀, x.J.symm.norm_map] at he₀N
  have hLpos := zero_lt_one.trans_le hL
  have hLpow := Real.rpow_nonneg hLpos.le (3/2 : ℝ)
  have heN : ‖e‖ ≤ C * L^(3 : ℝ) * ‖y‖ := calc
    _ ≤ D*L^(3/2 : ℝ)*(A*L^(3/2 : ℝ)*(I*‖y‖)) :=
      he₀N.trans (mul_le_mul_of_nonneg_left
        (ha₁N.trans (hbN.trans (mul_le_mul_of_nonneg_left huN (mul_nonneg hA hLpow))))
        (mul_nonneg hD hLpow))
    _ = (D*A*I)*(L^(3/2 : ℝ)*L^(3/2 : ℝ))*‖y‖ := by ring
    _ = (D*A*I)*L^(3 : ℝ)*‖y‖ := by rw [← Real.rpow_add hLpos]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hLpos.le _)) (norm_nonneg _)
  have hg : Amplitude g := line_valid (dilate_valid hLpos (amplitude_valid c.quantum z)) t
  calc
    _ = ‖Γ.symm (w.W (τ • g) (Γ v) - Γ v - ((τ : ℂ)*Complex.I) • d)‖ := by
      simp only [Γ, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
    _ = ‖w.W (τ • g) (Γ v) - Γ v - ((τ : ℂ)*Complex.I) • d‖ := Γ.symm.norm_map _
    _ ≤ τ^2 / 2 * ‖e‖ := rareReturn_stone_taylor (w.physical g hg) hd he τ
    _ ≤ _ := mul_le_mul (div_le_self (sq_nonneg τ) (by norm_num)) heN
      (norm_nonneg _) (sq_nonneg τ)

end QG.Scalar.Dynamics.Radiation
