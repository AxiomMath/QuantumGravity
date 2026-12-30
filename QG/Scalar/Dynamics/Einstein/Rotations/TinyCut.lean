import QG.Scalar.Dynamics.Einstein.MarkedWords.TwoQuadratics
import QG.Scalar.Dynamics.Einstein.Rotations.TinyQuadratic
import QG.Scalar.Dynamics.Einstein.Rotations.TinyOrdinary
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! The scaled cut action differs little from its ordinary coherent entrance. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge)
open private Shear.weighted_norm_continuous from QG.Boson.GraphEstimates
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

private theorem tiny_cut_displacement {H : Hilbert} (c : Constants) (S : Sectors H)
    (m : ℕ) {K : Set Label} (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ a ∈ K, ∀ {r b : ℝ}, |r| ≤ |b| → ∀ {v z : H.E},
      let E := S.jointEnergy c.hbar 1
      Graph (E.power m) v z → E.graphBound m (S.displacement (r • amplitude c.hbar a) v)
        (D * (1 + |b|)^(2*m) * ‖z‖) := by
  obtain ⟨D, hD, hWeyl⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum m
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (Shear.weighted_norm_continuous c (m+2)).continuousOn
  let M := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨(D * M^2)^m, by positivity [zero_lt_one.trans_le hM], ?_⟩
  intro a ha r b hr v z E hz
  let f := amplitude c.hbar a
  let w := labelWeight (m+2)
  have hf := amplitude_valid c.quantum a
  have hw : Amplitude (weightAmp w f) := weighted_amplitude_valid (m+2) c.quantum a
  have hWeight : weightAmp w (r • f) = r • weightAmp w f := by
    funext k j
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hWeightValid : Amplitude (weightAmp w (r • f)) := by
    rw [hWeight]
    exact amplitude_smul (r : ℂ) hw
  have hN₀ : 0 ≤ normAmp (weightAmp w f) := Real.sqrt_nonneg _
  have hN : normAmp (weightAmp w f) ≤ M := by
    have h := hM₀ a ha
    change ‖normAmp (weightAmp w f)‖ ≤ M₀ at h
    rw [Real.norm_of_nonneg hN₀] at h
    exact h.trans (le_max_right _ _)
  have hGrowth : 1 + normAmp (weightAmp w (r • f)) ≤ M * (1 + |b|) := by
    rw [hWeight, normAmp_real_smul _ hw, mul_add, mul_one, mul_comm M |b|]
    exact add_le_add hM (mul_le_mul hr hN hN₀ (abs_nonneg _))
  refine bound_enlarge (hWeyl (amplitude_smul (r : ℂ) hf) hWeightValid hz) ?_
  calc
    _ ≤ (D * (M * (1 + |b|))^2)^m * ‖z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (mul_nonneg hD.le (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hGrowth 2) hD.le
    _ = _ := by rw [mul_pow M, ← mul_assoc D, mul_pow (D * M^2), ← pow_mul]

/-- Uniformly on compact Schwartz labels, the scaled cut differs from the
ordinary coherent column by a term of order `|b| L^(-3/4)` with polynomial
growth in the strength at each shifted joint graph order. -/
theorem tiny_cut_joint_difference {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (m : ℕ) {K : Set Label} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ a ∈ K, ∀ b : ℝ, |b| ≤ L^(1/4 : ℝ) →
      let f := amplitude c.hbar a
      (S.jointEnergy c.hbar 1).graphBound m
        ((S.scaling L).symm (A.W S B (dilate L (b • f)) (S.scaling L S.vac)) -
          S.displacement (b • f) S.vac)
        (C * |b| * (1+|b|)^(4*m+2) * L^(-3/4 : ℝ)) := by
  obtain ⟨C, hC, hQuad⟩ := tiny_quadratic_joint_action A S B m hK
  obtain ⟨D, hD, hMove⟩ := tiny_cut_displacement c S m hK
  obtain ⟨D₁, hD₁, hMove₁⟩ := tiny_cut_displacement c S (m+1) hK
  let τ : ℝ := -1 / c.hbar
  let R := C * (1 + |τ|)
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨D * (C * D + D₁) * R, by positivity, ?_⟩
  have hLarge : ∀ᶠ L : ℝ in atTop, |τ| ≤ L^(1/4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLarge] with L hL hτ
  intro a ha b hb f
  let E := S.jointEnergy c.hbar 1
  let hL₀ := zero_lt_one.trans_le hL
  let Q := (A.form (shift (dilate L f))).quadraticPart.pullback (dilationFrame hL₀)
  let U₁ := S.displacement ((b/3 : ℝ) • f)
  let U₂ := S.displacement ((2*b/3 : ℝ) • f)
  let t (q : ℝ) := τ * q * b
  let Q₁ := Q.action S B (t (1/4))
  let Q₂ := Q.action S B (t (3/4))
  let P := 1 + |b|
  let T := R * |b| * L^(-3/4 : ℝ)
  have hP : 1 ≤ P := le_add_of_nonneg_right (abs_nonneg _)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hVac : Graph (E.power ((m+1 : ℕ) : ℝ)) S.vac S.vac :=
    relativeEntry_vacuum_joint_graph S c.hbar _
  have hb₁ : |b/3| ≤ |b| := by rw [abs_div]; norm_num; linarith [abs_nonneg b]
  have hb₂ : |2*b/3| ≤ |b| := by rw [abs_div, abs_mul]; norm_num; linarith [abs_nonneg b]
  have hDate (q : ℝ) (hq : |q| ≤ 1) : |t q| ≤ |τ| * |b| := by
    change |τ * q * b| ≤ |τ| * |b|
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hq) (abs_nonneg _)
  have hTime (q : ℝ) (hq : |q| ≤ 1) : |t q| ≤ L^(1/2 : ℝ) := by
    calc
      _ ≤ |τ| * |b| := hDate q hq
      _ ≤ L^(1/4 : ℝ) * L^(1/4 : ℝ) := mul_le_mul hτ hb (abs_nonneg _) (by positivity)
      _ = L^(1/2 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
  have hDiff (q : ℝ) (hq : |q| ≤ 1) {v z : H.E}
      (hv : Graph (E.power ((m+1 : ℕ) : ℝ)) v z) :
      E.graphBound m (Q.action S B (t q) v - v) (T * ‖z‖) := by
    refine bound_enlarge ((hQuad a ha hL (t q) (hTime q hq)).2 hv) ?_
    have ht : |t q| ≤ (1 + |τ|) * |b| := (hDate q hq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))
    calc
      _ ≤ C * ((1 + |τ|) * |b|) * L^(-3/4 : ℝ) * ‖z‖ := by gcongr
      _ = _ := by dsimp only [T, R]; ring
  have hDisplace {r : ℝ} (hr : |r| ≤ |b|) {v : H.E} {p : ℝ}
      (hv : E.graphBound m v p) :
      E.graphBound m (S.displacement (r • f) v) (D * P^(2*m) * p) := by
    obtain ⟨z, hz, hzN⟩ := hv
    exact bound_enlarge (hMove a ha hr hz) (mul_le_mul_of_nonneg_left hzN (by positivity))
  have hFirst := hDiff (1/4) (by norm_num) hVac
  rw [S.vac_norm, mul_one] at hFirst
  obtain ⟨w, hw, hwN⟩ := hDisplace hb₂ hFirst
  have hCarried : E.graphBound m (Q₂ (U₂ (Q₁ S.vac - S.vac)))
      (C * (D * P^(2*m) * T)) :=
    bound_enlarge ((hQuad a ha hL (t (3/4)) (hTime _ (by norm_num))).1 hw)
      (mul_le_mul_of_nonneg_left hwN hC.le)
  obtain ⟨z, hz, hzN⟩ := hMove₁ a ha hb₂ hVac
  rw [S.vac_norm, mul_one] at hzN
  have hSecond : E.graphBound m (Q₂ (U₂ S.vac) - U₂ S.vac) (T * (D₁ * P^(2*(m+1)))) :=
    bound_enlarge (hDiff (3/4) (by norm_num) hz) (mul_le_mul_of_nonneg_left hzN hT)
  have hSplit : (S.scaling L).symm (A.W S B (dilate L (b • f)) (S.scaling L S.vac)) =
      U₁ (Q₂ (U₂ (Q₁ S.vac))) := cut_weyl_scaled_split A S B hL₀ (amplitude_valid c.quantum a) b S.vac
  have hOrd : U₁ (U₂ S.vac) = S.displacement (b • f) S.vac := by
    dsimp only [U₁, U₂]
    rw [ordinary_line S (amplitude_valid c.quantum a), show b/3 + 2*b/3 = b by ring]
  have hSum : U₁ (Q₂ (U₂ (Q₁ S.vac))) - U₁ (U₂ S.vac) =
      U₁ (Q₂ (U₂ (Q₁ S.vac - S.vac)) + (Q₂ (U₂ S.vac) - U₂ S.vac)) := by
    rw [map_add, map_sub U₂, map_sub Q₂, map_sub U₁, map_sub U₁]
    abel
  rw [hSplit, ← hOrd, hSum]
  refine bound_enlarge (hDisplace hb₁ (bound_add hCarried hSecond)) ?_
  have hPow : P^(2*m) ≤ P^(2*(m+1)) := pow_le_pow_right₀ hP (by omega)
  calc
    _ ≤ D * P^(2*m) * (C * (D * P^(2*(m+1)) * T) + T * (D₁ * P^(2*(m+1)))) := by gcongr
    _ = (D * (C * D + D₁) * R) * |b| * (P^(2*m) * P^(2*(m+1))) * L^(-3/4 : ℝ) := by
      dsimp only [T]
      ring
    _ = _ := by rw [← pow_add, show 2*m + 2*(m+1) = 4*m+2 by omega]

end QG.Scalar.Dynamics.Einstein
