import QG.Scalar.Fields.Newton.Activation.NewtonGramRow
import QG.Scalar.Fields.Newton.Activation.NewtonDyadicNormalization

/-! The squared exterior normalizes the moving middle value on one dyad. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay
open Canonical.CellRegion (scale)

set_option autoImplicit false

/-- When the normalized mass profile vanishes, its annular numerator
also vanishes, including at zero physical energy. -/
theorem newton_chi_zero (c : Constants) {a L r e : ℝ}
    (h : movingOrderedWaitTaylorMassProfile c a (L / r * e) = 0) :
    AnnularFrame.chi (L * e / (c.mass * a) / r) = 0 := by
  have hArg : L / r * e / c.mass / a = L * e / (c.mass * a) / r := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold movingOrderedWaitTaylorMassProfile at h
  rw [← hArg]
  by_cases hd : L / r * e / c.mass = 0
  · rw [hd, zero_div]
    by_contra hn
    have hPos := (AnnularFrame.chi_support (subset_tsupport _ hn)).1
    norm_num at hPos
  · exact (div_eq_zero_iff.mp h).resolve_right hd

theorem newton_exterior_limit {c : Constants} {x : Realized c} {M : UpperMesh} {a : ℝ} {m : ℕ}
    (d : Design c M) (A : Canonical.CellRegion.Data x d.windows a m)
    {L : ℕ → ℝ} {i : ℕ → ℕ} {f : ℕ → Amp} {t : ℕ → ℝ} {s E q : ℝ}
    (hs : 0 < s) (hE : 0 < E) (hL : ∀ n, 0 < L n)
    (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    (he : Tendsto (fun n => normAmp (toEnergy c (f n)) ^ 2) atTop (𝓝 E))
    (hAct : ∀ᶠ n in atTop,
      newtonActivationValue d A.profiles a (i n) (trialOrderedExteriorTaper d.windows (i n))
        (f n) (L n) = 1)
    (ht : Tendsto t atTop (𝓝 (c.mass⁻¹ ^ 2 * ((s * E) ^ 2 * (s * (q - E)))))) :
    Tendsto (fun n =>
      let e := normAmp (toEnergy c (f n)) ^ 2
      newtonGramTerm d A (f n) (L n) (i n) (t n) -
        AnnularFrame.chi (L n * e / (c.mass * a) / scale (i n)) ^ 2 * (q - e))
      atTop (𝓝 0) := by
  let e (n : ℕ) := normAmp (toEnergy c (f n)) ^ 2
  let r (n : ℕ) := scale (i n)
  let u (n : ℕ) := L n / r n * e n
  let mP := movingOrderedWaitTaylorMassProfile c a
  let T (n : ℕ) := c.mass⁻¹ ^ 2 * (u n ^ 2 * (L n / r n * (q - e n)))
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hU : Tendsto u atTop (𝓝 (s * E)) := hRatio.mul he
  have hT : Tendsto T atTop (𝓝 (c.mass⁻¹ ^ 2 * ((s * E) ^ 2 * (s * (q - E))))) :=
    ((hU.pow 2).mul (hRatio.mul (tendsto_const_nhds.sub he))).const_mul (c.mass⁻¹ ^ 2)
  have hErr : Tendsto (fun n => t n - T n) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub hT
  have hInv : Tendsto (fun n => r n / L n) atTop (𝓝 s⁻¹) := by
    have h := (continuousAt_inv₀ hs.ne').tendsto.comp hRatio
    change Tendsto (fun n => (L n / r n)⁻¹) atTop (𝓝 s⁻¹) at h
    simpa only [inv_div] using h
  have hChi : Tendsto (fun n => AnnularFrame.chi (u n / c.mass / a)) atTop
      (𝓝 (AnnularFrame.chi (s * E / c.mass / a))) :=
    ((AnnularFrame.chi_smooth 0).continuous.tendsto _).comp ((hU.div_const c.mass).div_const a)
  have hM : Tendsto (fun n => mP (u n)) atTop (𝓝 (mP (s * E))) :=
    hChi.div (hU.div_const c.mass) (div_ne_zero (mul_pos hs hE).ne' hm.ne')
  have hScaledErr : Tendsto (fun n => r n / L n * mP (u n) ^ 2 * (t n - T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hInv.mul (hM.pow 2)).mul hErr
  refine hScaledErr.congr' ?_
  filter_upwards [hAct, he.eventually (eventually_gt_nhds hE)] with n hActive he₀
  have hr : 0 < r n := by unfold r scale; positivity
  have hNorm : r n / L n * mP (u n) ^ 2 * T n =
      AnnularFrame.chi (L n * e n / (c.mass * a) / r n) ^ 2 * (q - e n) := by
    calc
      _ = r n / L n * mP (u n) ^ 2 *
          (u n ^ 2 * (L n / r n * (c.mass⁻¹ ^ 2 * (q - e n)))) := by unfold T; ring
      _ = AnnularFrame.chi (L n * e n / (c.mass * a) / r n) ^ 2 *
          (c.mass ^ 2 * (c.mass⁻¹ ^ 2 * (q - e n))) :=
        newton_shell_normalization c A.a_pos he₀ (hL n) hr (c.mass⁻¹ ^ 2 * (q - e n))
      _ = _ := by
        have hCancel : c.mass ^ 2 * (c.mass⁻¹ ^ 2 * (q - e n)) = q - e n := by
          rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hm.ne'), one_mul]
        rw [hCancel]
  rw [mul_sub, hNorm]
  change r n / L n * mP (u n) ^ 2 * t n -
      AnnularFrame.chi (L n * e n / (c.mass * a) / r n) ^ 2 * (q - e n) =
    newtonGramTerm d A (f n) (L n) (i n) (t n) -
      AnnularFrame.chi (L n * e n / (c.mass * a) / r n) ^ 2 * (q - e n)
  rw [newtonGramTerm, newtonGramValue, hActive, mul_one]

end QG.Scalar.Fields
