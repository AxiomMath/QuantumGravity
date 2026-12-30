import QG.Scalar.Fields.Newton.Profiles.NewtonColourExclusion
import Mathlib.Tactic.Abel

/-! The exclusion defect has bounded count on the energy cut, and the tail terms reassemble on a fixed count column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false

theorem broad_exclusion_count (c : Constants) (W : Windows) (Ec : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ}, D ≤ 2*l^(201/200 : ℝ) →
      ∀ {B : ℝ} {P : Op completedHilbert},
      (∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W Ec B).value n k : ℂ) • completedSectors.wave n v k) →
      ∀ v, finiteCount (base c) ⌈l^4⌉₊
        ((1-P : Op completedHilbert) ((base c).F.energy.P (Iic D) v)) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 197/200)).eventually_ge_atTop ((2/c.mass)^3)]
    with l hl hGrowth
  intro D hD B P hP v
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hCube : ((2/c.mass)*l^(201/200 : ℝ))^3 ≤ l^4 := calc
    _ = (2/c.mass)^3*l^(603/200 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hl₀.le]
      norm_num
    _ ≤ l^(197/200 : ℝ)*l^(603/200 : ℝ) := mul_le_mul_of_nonneg_right hGrowth (by positivity)
    _ = _ := by rw [← Real.rpow_add hl₀]; norm_num [Real.rpow_natCast]
  let u : completedHilbert.E := (base c).F.energy.P (Iic D) v
  apply (finiteCount_iff _ _).mpr
  intro n hn
  change completedSectors.wave n (u-P u) =ᵐ[volume] 0
  have hNeg : completedSectors.wave n (-P u) =ᵐ[volume] -completedSectors.wave n (P u) := by
    simpa only [neg_one_smul] using completedSectors.wave_smul n (-1 : ℂ) (P u)
  have hSub : completedSectors.wave n (u-P u) =ᵐ[volume]
      completedSectors.wave n u - completedSectors.wave n (P u) := by
    simpa only [sub_eq_add_neg] using
      (completedSectors.wave_add n u (-P u)).trans (EventuallyEq.rfl.add hNeg)
  have hWave : ∀ᵐ k ∂volume, completedSectors.wave n u k =
      if (freeTotal c.hbar k).1 ∈ Iic D then completedSectors.wave n v k else 0 :=
    energy_wave (x := base c) (measurableSet_Iic (a := D)) n v
  filter_upwards [hSub, hWave, hP n u] with k hkSub hkWave hkMask
  change completedSectors.wave n (u-P u) k = (0 : Spins n → ℂ)
  rw [hkSub, Pi.sub_apply, hkMask]
  by_cases hCap : (freeTotal c.hbar k).1 ∈ Iic D
  · have hEnergy : Canonical.RadialDelay.energy c k ≤ (2/c.mass)*l^(201/200 : ℝ) := calc
      _ ≤ (2*l^(201/200 : ℝ))/c.mass :=
        div_le_div_of_nonneg_right ((mem_Iic.mp hCap).trans hD) hMass.le
      _ = _ := by ring
    have hCarrier : ¬ Canonical.CellRegion.carrier c W Ec k := by
      intro hk
      have hCount : (n : ℝ) ≤ (⌈l^4⌉₊ : ℕ) :=
        hk.2.2.1.trans ((pow_le_pow_left₀
          (Canonical.CellRegion.energy_nonneg c k) hEnergy 3).trans (hCube.trans (Nat.le_ceil _)))
      exact hn.not_ge (Nat.cast_le.mp hCount)
    simp [newtonColourExclusion, hCarrier]
  · rw [ite_eq_right hCap] at hkWave
    simp [hkWave]

theorem broad_tail_reassemble {H : Hilbert} (P N A B S T U : Op H) (v : H.E)
    (hv : N v = v) (hPN : Commute P N)
    (h : A v = (P*B*P) v + T v - P (S (P v)))
    (hu : (P*(B-S*N)*P-(B-S*N)) v = U v) :
    A v - B v = (T-S+U) v := by
  have hPv : N (P v) = P v := by
    have hComm : P (N v) = N (P v) := DFunLike.congr_fun hPN.eq v
    rw [hv] at hComm
    exact hComm.symm
  change A v = P (B (P v)) + T v - P (S (P v)) at h
  change P (B (P v) - S (N (P v))) - (B v - S (N v)) = U v at hu
  rw [hPv, hv, map_sub] at hu
  change A v - B v = T v - S v + U v
  rw [h, ← hu]
  abel

end QG.Scalar.Dynamics.Radiation
