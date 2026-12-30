import QG.Scalar.Fields.Newton.Activation.NewtonCopyLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonCopyPlateau

/-! Uniform comparison of the ordered and plateau scalar copies. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Canonical.CellRegion
open private abs_difference_le from QG.Scalar.Fields.Newton.Activation.NewtonCopyLimit
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The two scalar copies agree in the joint large-stage and large-reserve
limit, uniformly on controlled stages and bounded raw values. -/
theorem orbit_consistency_copy {c : Constants} {a b₀ C₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀)
    (K : ℝ) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∃ B > (0 : ℝ),
      ∀ (j : ℕ), J ≤ j → ∀ (b : ℝ), B ≤ b →
        ∀ {x : Realized c} {F : Profiles} {εstage : ℝ}
          {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j : ℝ)^18}
          {L : ℝ} {hL : 0 < L} {ps : List TrialRealTaylorTerm}
          (W : TrialOrderedGramStageData x F ha C₀ b₀ εstage hj hb hbj hL ps), W.controls →
          ∀ (z w : ℝ × ℝ × ℝ), ‖z‖ ≤ 16*a → |w.1| ≤ b₀*a^3/2 →
            |w.2.1| ≤ K → |w.2.2| ≤ b⁻¹*K →
            |newtonOrderedCopyValue c a j b W.saturation W.slack z w -
              QG.Scalar.Laboratory.newtonPlateauCopy c a j W.saturation w| ≤ ε := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let D := (4*c.mass*a)^3
  have hD : 0 < D := by dsimp only [D]; positivity
  let A := 1 + K/D
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (div_nonneg hK hD.le)
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hKD : K ≤ A * D := by
    dsimp only [A]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hD.ne']
    exact le_add_of_nonneg_left hD.le
  let M := c.mass⁻¹ ^ 2
  have hM : 0 < M := by dsimp only [M]; positivity
  let t := ε / (2*M)
  have ht : 0 < t := by dsimp only [t]; positivity
  let τ := t / (2*A)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨J₀, B₀, hB₀, η, hη, copyLimit⟩ := newton_copy_limit (c := c) ha hb₀ hC₀ hτ
  let S := b₀ * a^3
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let E (j : ℕ) := Real.exp (-8*(j : ℝ)^4) * S + |trialOrderedGuard a j| * K
  have hCast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSat : Tendsto (fun j : ℕ => Real.exp (-8*(j : ℝ)^4)) atTop (𝓝 0) := by
    have hPow := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hCast).const_mul_atTop
      (by norm_num : 0 < (8 : ℝ))
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)
  have hGuard : Tendsto (trialOrderedGuard a) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => Real.sqrt a * Real.exp (-(j : ℝ)/2)) atTop (𝓝 0)
    have hHalf := (tendsto_div_const_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).mpr hCast
    have h : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ)/2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hHalf)
    simpa only [mul_zero] using h.const_mul (Real.sqrt a)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, abs_zero, zero_mul, add_zero] using
      (hSat.mul_const S).add (hGuard.abs.mul_const K)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hE.eventually (eventually_lt_nhds (half_pos ht)))
  refine ⟨max J₀ J₁, max B₀ (2*K/t), hB₀.trans_le (le_max_left _ _), ?_⟩
  intro j hjJ b hbB x F εstage hj hb hbj L hL ps W hW z w hz hw hUnit hReserve
  let raw (u v : ℝ) := newtonBiasedCopyValue c a j b W.saturation W.slack z (w.1, u, v)
  have bounded {u v : ℝ} (hu : |u| ≤ D) (hv : |v| ≤ b⁻¹*D) :
      |raw u v - w.1| ≤ τ := by
    apply copyLimit j ((le_max_left _ _).trans hjJ) b ((le_max_left _ _).trans hbB)
      W hW z (w.1, u, v) 0 hη.le hz hw
    · simpa only [add_zero] using hu
    · simpa only [add_zero] using hv
  have hZero := bounded (u := 0) (v := 0)
    (by rw [abs_zero]; exact hD.le) (by rw [abs_zero]; positivity)
  have hScaleUnit : |w.2.1/A| ≤ D := by
    rw [abs_div, abs_of_pos hA]
    exact (div_le_iff₀ hA).mpr (hUnit.trans (by simpa only [mul_comm] using hKD))
  have hScaleReserve : |w.2.2/A| ≤ b⁻¹*D := by
    rw [abs_div, abs_of_pos hA]
    exact (div_le_iff₀ hA).mpr (hReserve.trans (by
      rw [mul_assoc, mul_comm D A]
      exact mul_le_mul_of_nonneg_left hKD (inv_nonneg.mpr hb.le)))
  have hScaled := bounded hScaleUnit hScaleReserve
  have affine : raw w.2.1 w.2.2 - w.1 =
      A * (raw (w.2.1/A) (w.2.2/A) - w.1) - (A - 1) * (raw 0 0 - w.1) := by
    simp only [raw, newtonBiasedCopyValue, newtonCopyValue]
    field_simp [hA.ne']
    ring
  have hOrdered : |raw w.2.1 w.2.2 - w.1| ≤ t := by
    rw [affine]
    refine (abs_difference_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_nonneg (sub_nonneg.mpr hA₁)]
    calc
      _ ≤ A*τ + (A-1)*τ :=
        add_le_add (mul_le_mul_of_nonneg_left hScaled hA.le)
          (mul_le_mul_of_nonneg_left hZero (sub_nonneg.mpr hA₁))
      _ ≤ (2*A)*τ := by nlinarith only [hτ.le]
      _ = t := mul_div_cancel₀ _ (by positivity)
  have hwI : w.1 ∈ Icc (-S) S :=
    abs_le.mp (hw.trans (by change S/2 ≤ S; linarith only [hS]))
  have hSatErr : |W.saturation.eval w.1 - w.1| ≤ Real.exp (-8*(j : ℝ)^4) * S := by
    have h := W.saturation_jets 0 (Nat.zero_le j) w.1 hwI
    simpa only [S, iteratedDeriv_zero, id_eq, mul_assoc] using h
  have hPrice : b⁻¹*K ≤ t/2 := by
    have hLarge := (div_le_iff₀ ht).mp ((le_max_right B₀ (2*K/t)).trans hbB)
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hb).mpr
    linarith only [hLarge]
  let plateau := W.saturation.eval w.1 - trialOrderedGuard a j * w.2.1 - w.2.2
  have hPlateau : |plateau - w.1| ≤ t := by
    rw [show plateau - w.1 =
      ((W.saturation.eval w.1 - w.1) - trialOrderedGuard a j * w.2.1) - w.2.2 by
      dsimp only [plateau]; ring]
    calc
      _ ≤ (|W.saturation.eval w.1 - w.1| + |trialOrderedGuard a j * w.2.1|) + |w.2.2| :=
        (abs_difference_le _ _).trans (add_le_add (abs_difference_le _ _) le_rfl)
      _ ≤ E j + t/2 := by
        rw [abs_mul]
        exact add_le_add (add_le_add hSatErr (mul_le_mul_of_nonneg_left hUnit (abs_nonneg _)))
          (hReserve.trans hPrice)
      _ ≤ t := by linarith only [hJ₁ j ((le_max_right _ _).trans hjJ)]
  change |M * raw w.2.1 w.2.2 - M * plateau| ≤ ε
  rw [← mul_sub, abs_mul, abs_of_pos hM,
    show raw w.2.1 w.2.2 - plateau = (raw w.2.1 w.2.2 - w.1) - (plateau - w.1) by ring]
  calc
    _ ≤ M * (t + t) := mul_le_mul_of_nonneg_left
      ((abs_difference_le _ _).trans (add_le_add hOrdered hPlateau)) hM.le
    _ = ε := by dsimp only [t]; field_simp; ring

end QG.Scalar.Dynamics.Einstein
