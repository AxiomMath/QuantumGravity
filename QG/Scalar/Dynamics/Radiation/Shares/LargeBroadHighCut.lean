import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadFloorCut
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadLegSquare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareFlow
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion

/-! Energy and square-energy cuts for the high component of a broad column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Fields Einstein
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private intervalTest_fixed from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

set_option autoImplicit false

/-- The high component is supported in the stated total-energy interval
and inherits the square-energy support and norm bound of the whole column. -/
theorem broad_pair_high_cut (c : Constants) (W : Windows) (K l : ℝ)
    {z : completedHilbert.E} (hz : boundedEnergy (base c) (l^(201/200 : ℝ)) z)
    (hSq : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
      (∑ i, frequency c (k i)^2) < K * (W.stage (l^5) : ℝ)^(-(23/32) : ℝ)) :
    let y := Sub.sub (α := completedHilbert.E) z
      ((base c).F.energy.P (Iic (c.mass*l^(2/3 : ℝ))) z)
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    (base c).F.energy.P (Icc (c.mass*l^(2/3 : ℝ)) (l^(201/200 : ℝ))) y = y ∧
      Sq.P (Iic (c.mass^2*K*(W.stage (l^5) : ℝ)^(-(23/32) : ℝ))) y = y ∧ ‖y‖ ≤ ‖z‖ := by
  intro y Sq
  let lo := c.mass*l^(2/3 : ℝ)
  let hi := l^(201/200 : ℝ)
  let E := (base c).F.energy
  let O := relativeEntry_countSquareEnergy c.hbar
  let r := c.mass^2*K*(W.stage (l^5) : ℝ)^(-(23/32) : ℝ)
  have hy : y = E.P (Ioi lo) z :=
    sub_eq_of_eq_add' (rareReturn_spectral_compl E lo z).symm
  have hzFix : E.P (Iic hi) z = z := hz
  have hInter : Icc lo hi ∩ Ioi lo = Ioi lo ∩ Iic hi := by
    ext e
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  refine ⟨?_, (intervalTest_fixed O r y).mpr ?_, ?_⟩
  · change E.P (Icc lo hi) y = y
    rw [hy]
    change (E.P (Icc lo hi) * E.P (Ioi lo)) z = E.P (Ioi lo) z
    rw [← E.inter _ _ measurableSet_Icc measurableSet_Ioi, hInter,
      E.inter _ _ measurableSet_Ioi measurableSet_Iic]
    change E.P (Ioi lo) (E.P (Iic hi) z) = E.P (Ioi lo) z
    rw [hzFix]
  · intro m
    have hWave : ∀ᵐ k ∂volume, completedSectors.wave m y k =
        if (freeTotal c.hbar k).1 ∈ Ioi lo then completedSectors.wave m z k else 0 := by
      rw [hy]
      exact energy_wave (x := base c) measurableSet_Ioi m z
    filter_upwards [hWave, hSq m] with k hk hSq hNonzero
    have hIn : completedSectors.wave m z k ≠ 0 := fun hZero =>
      hNonzero (by rw [hk, hZero, ite_self])
    have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    calc
      O.value m k = c.mass^2 * ∑ i, frequency c (k i)^2 := by
        simp only [O, relativeEntry_countSquareEnergy, Finset.mul_sum, ← mul_pow, mass_mul_frequency]
      _ ≤ r := by
        dsimp only [r]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hSq hIn).le (pow_nonneg hMass.le 2)
  · rw [hy]
    exact (fromSpectral E).toEvents.contract measurableSet_Ioi z

/-- The inherited square cutoff lies between the lower flow scale and
the available stage cutoff, uniformly over the opening interval. -/
theorem broad_pair_high_scale (c : Constants) (W : Windows) {K : ℝ} (hK : 0 < K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop,
    let l := L n
    let r := c.mass^2*K*(W.stage (l^5) : ℝ)^(-(23/32) : ℝ)
    0 < r ∧ ∀ d ∈ Icc (l^(1/2 : ℝ)) (l^2),
      d^(-1/8 : ℝ) ≤ r ∧ 256*r ≤ (W.stage (32*d/c.mass) : ℝ)^(-11/16 : ℝ)/2 := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let A := c.mass^2*K
  have hA : 0 < A := mul_pos (pow_pos hMass 2) hK
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL
  have hStage : Tendsto (fun n => (W.stage (L n^5) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp hPow)
  have hFloor := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL
  have hMin : Tendsto (fun n => 32*(L n)^(1/2 : ℝ)/c.mass) atTop atTop :=
    (hFloor.const_mul_atTop (by norm_num : (0 : ℝ) < 32)).atTop_div_const hMass
  have hRoot := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (32/c.mass),
    hStage.eventually_ge_atTop 1, (W.unbounded.comp hMin).eventually_ge_atTop 1,
    opening_radius_slow W (ρ := 1) zero_lt_one hL (1/64) (by norm_num),
    (hRoot.comp hL).eventually_ge_atTop (1/A),
    (hRoot.comp hStage).eventually_ge_atTop (512*A)]
    with n hl hConst ht hMinStage hSlow hLarge hGap
  intro l r
  let t : ℝ := W.stage (l^5)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hRadius := opening_radius_pos W zero_lt_one l
  rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
  change (openingRadius W 1 l)⁻¹ ≤ l^(1/64 : ℝ) at hSlow
  change 1/A ≤ l^(1/32 : ℝ) at hLarge
  have hStageBound : t ≤ l^(1/32 : ℝ) := calc
    _ ≤ 1+t := le_add_of_nonneg_left zero_le_one
    _ = ((openingRadius W 1 l)⁻¹)^2 := by
      change 1+t = ((1/Real.sqrt (1+t))⁻¹)^2
      rw [one_div, inv_inv, Real.sq_sqrt (by positivity)]
    _ ≤ (l^(1/64 : ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
    _ = _ := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
  have hAbsorb : l^(-1/32 : ℝ) ≤ A := by
    rw [show (-1/32 : ℝ) = -(1/32) by norm_num, Real.rpow_neg hl₀.le, ← one_div]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hl₀ _)).mpr
    simpa only [mul_comm] using (div_le_iff₀ hA).mp hLarge
  have hLower : l^(-1/32 : ℝ) ≤ t^(-(23/32) : ℝ) := calc
    _ = (l^(1/32 : ℝ))^(-1 : ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
    _ ≤ t^(-1 : ℝ) := Real.rpow_le_rpow_of_nonpos ht₀ hStageBound (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  refine ⟨mul_pos hA (Real.rpow_pos_of_pos ht₀ _), ?_⟩
  intro d hd
  have hd₀ := (Real.rpow_pos_of_pos hl₀ (1/2 : ℝ)).trans_le hd.1
  constructor
  · calc
      d^(-1/8 : ℝ) ≤ (l^(1/2 : ℝ))^(-1/8 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl₀ _) hd.1 (by norm_num)
      _ = l^(-1/16 : ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
      _ = l^(-1/32 : ℝ)*l^(-1/32 : ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ A*l^(-1/32 : ℝ) :=
        mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hl₀.le _)
      _ ≤ r := mul_le_mul_of_nonneg_left hLower hA.le
  · have hArg : 32*d/c.mass ≤ l^5 := calc
      _ = (32/c.mass)*d := by ring
      _ ≤ l * l^2 := mul_le_mul hConst hd.2 hd₀.le hl₀.le
      _ = l^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)
    have hMinArg : 32*l^(1/2 : ℝ)/c.mass ≤ 32*d/c.mass :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd.1 (by norm_num)) hMass.le
    have hLo : (1 : ℝ) ≤ W.stage (32*d/c.mass) := by
      exact_mod_cast hMinStage.trans (W.increasing hMinArg)
    have hHi : (W.stage (32*d/c.mass) : ℝ) ≤ t :=
      Nat.cast_le.mpr (W.increasing hArg)
    calc
      256*r = (512*A)*t^(-(23/32) : ℝ)/2 := by dsimp only [r, A, t]; ring
      _ ≤ t^(1/32 : ℝ)*t^(-(23/32) : ℝ)/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg ht₀.le _)) (by norm_num)
      _ = t^(-11/16 : ℝ)/2 := by
        rw [← Real.rpow_add ht₀, show (1/32 : ℝ) + -(23/32) = -11/16 by norm_num]
      _ ≤ _ := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hLo) hHi (by norm_num)) (by norm_num)

end QG.Scalar.Dynamics.Radiation
