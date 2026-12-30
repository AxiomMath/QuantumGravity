import QG.Scalar.Fields.Newton.Spin.HighBall
import QG.Scalar.Fields.Newton.Readings.HighReadBall
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Free energy bounds for the two parts of one displaced reading. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Laboratory (newton_lower_label)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert}

private theorem high_read_ball_of_powers {E : Spectrum H} {m : ℕ} {R B : ℝ} {v : H.E}
    (hR : 0 ≤ R) (h : ∀ i ≤ m, E.graphBound i v (B * R^i)) : HighBall E m R B v := by
  obtain ⟨u, hu, huN⟩ := h 0 (Nat.zero_le m)
  have he : v = u := (powerZero E v u).mp (by simpa only [Nat.cast_zero] using hu)
  have hv : ‖v‖ ≤ B := by simpa only [← he, pow_zero, mul_one] using huN
  have hB := (norm_nonneg v).trans hv
  refine ⟨hv, ?_⟩
  intro i hi
  obtain ⟨y, hy, hyN⟩ := h i hi
  exact ⟨y, hy, hyN.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR i))⟩

/-- The linear and additive readings each lose at most one graph order
at the same radius. Their displaced sum costs one inverse scale and
half a power of the radius when the radius is at most the scale. -/
theorem high_read_coordinate (S : Sectors H) (c : Constants) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {κ : ℝ}, 0 ≤ κ →
      ∀ {a : Space3 → ℝ} (ha : Measurable a), (∀ k, |a k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • (Complex.I • weightAmp a f))) →
      let E := (S.fock c.hbar).energy
      let Hf := normAmp (weightAmp (labelWeight (m+2)) f)
      ∀ {L R D : ℝ}, 1 ≤ R → R ≤ L → ∀ {v z w : H.E},
        ScalarModel.Graph X.operator v z →
        ScalarModel.Graph (Spectrum.operator ((sharpAdditiveObservable a ha).spectral S)) v w →
        HighBall E (m+1) R D v →
        HighBall E m R (C * κ * Hf * Real.sqrt R * D) z ∧
        HighBall E m R (2 * κ * R * D) w ∧
        HighBall E m R (C * κ * (1+Hf) * L⁻¹ * Real.sqrt R * D)
          (((L⁻¹ : ℝ) : ℂ) • z + (((L⁻¹ : ℝ) : ℂ)^2) • w) := by
  choose A hA hRead using fun i : ℕ => high_read_ball S c i
  let C := max 2 (∑ i ∈ Finset.range (m+1), A i)
  have hC : 2 ≤ C := le_max_left _ _
  have hC₀ : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans hC
  have hAC (i : ℕ) (hi : i ≤ m) : A i ≤ C :=
    (Finset.single_le_sum (f := A) (fun j _ => hA j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _)
  refine ⟨C, (by norm_num : (1 : ℝ) ≤ 2).trans hC, ?_⟩
  intro κ hκ a ha hWeight f hf hfW X hX E Hf L R D hR hRL v z w hz hw hBall
  have hR₀ := zero_le_one.trans hR
  have hD := (norm_nonneg v).trans hBall.norm
  have hzBall : HighBall E m R (C * κ * Hf * Real.sqrt R * D) z := by
    apply high_read_ball_of_powers hR₀
    intro i hi
    obtain ⟨y, hy, hyN⟩ :=
      hRead i hκ ha hWeight hf hfW hX hR hBall.norm (hBall.graph (i+1) (Nat.succ_le_succ hi)) hz
    have hLabel : normAmp (weightAmp (labelWeight (i+2)) f) ≤ Hf :=
      (newton_lower_label (Nat.add_le_add_right hi 2) hf (hfW (m+2))).2
    have hCost : A i * κ * normAmp (weightAmp (labelWeight (i+2)) f) ≤ C * κ * Hf :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hAC i hi) hκ) hLabel
        (Real.sqrt_nonneg _) (mul_nonneg hC₀ hκ)
    refine ⟨y, hy, hyN.trans ?_⟩
    calc
      _ = (A i * κ * normAmp (weightAmp (labelWeight (i+2)) f)) * (Real.sqrt R * D * R^i) := by ring
      _ ≤ (C * κ * Hf) * (Real.sqrt R * D * R^i) := mul_le_mul_of_nonneg_right hCost (by positivity)
      _ = _ := by ring
  have hwBall : HighBall E m R (2 * κ * R * D) w := by
    apply high_read_ball_of_powers hR₀
    intro i hi
    obtain ⟨y, hy, hyN⟩ := high_read_ball_additive S c i hκ ha hWeight
      (hBall.graph (i+1) (Nat.succ_le_succ hi)) hw
    exact ⟨y, hy, hyN.trans_eq (by ring)⟩
  have hL : 0 < L := zero_lt_one.trans_le (hR.trans hRL)
  let φ : ℝ := L⁻¹
  have hφ : 0 ≤ φ := inv_nonneg.mpr hL.le
  have hφR : φ * R ≤ 1 := by
    calc
      _ ≤ φ * L := mul_le_mul_of_nonneg_left hRL hφ
      _ = 1 := inv_mul_cancel₀ hL.ne'
  have hAdd : 2 * (φ * R) ≤ C * Real.sqrt R :=
    (show 2 * (φ * R) ≤ 2 by linarith).trans
      (hC.trans (le_mul_of_one_le_right hC₀ (Real.one_le_sqrt.mpr hR)))
  have hNorm : ‖(φ : ℂ)‖ = φ := (Complex.norm_real _).trans (Real.norm_of_nonneg hφ)
  have hNormSq : ‖(φ : ℂ)^2‖ = φ^2 := by rw [norm_pow, hNorm]
  have hSum := (hzBall.smul (φ : ℂ)).add (hwBall.smul ((φ : ℂ)^2))
  rw [hNorm, hNormSq] at hSum
  refine ⟨hzBall, hwBall, hSum.mono hR₀ ?_⟩
  calc
    _ = φ * (C * κ * Hf * Real.sqrt R * D) + (2 * (φ * R)) * (κ * φ * D) := by ring
    _ ≤ φ * (C * κ * Hf * Real.sqrt R * D) + (C * Real.sqrt R) * (κ * φ * D) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hAdd (mul_nonneg (mul_nonneg hκ hφ) hD))
    _ = _ := by dsimp only [φ]; ring

end QG.Scalar.Fields
