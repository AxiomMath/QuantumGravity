import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadNear

/-! Transferring far shells and preparing broad inputs from energy caps. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering QG.Spectral QG.Scalar.Fields
open ScalarModel.BH (r)
open Scattering.RadialRegistration (base)
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false

theorem broad_far_transfer {c : Constants} {N : ℕ} (w : SplittingWindows N c) :
    ∀ᶠ L : ℝ in atTop, ∀ (T : ℕ → Op completedHilbert) (i : ℕ),
      L^(102/100 : ℝ) ≤ r (w.d+i) → ∀ {R : ℝ} {v : completedHilbert.E},
      boundedEnergy (base c) R v →
      let S := completedSectors.scaling L
      boundedEnergy (base c) (R+1) (S.symm (w.datedShell completedSectors T i (S v))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/100)).eventually_ge_atTop (2*w.C₁)]
    with L hL hGrowth
  intro T i hi R v hv S
  let E := (base c).F.energy
  let u := w.datedShell completedSectors T i (S v)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < r (w.d+i) := by unfold r; positivity
  have hScale (A : ℝ) (z : completedHilbert.E) :
      S (E.P (Iic A) (S.symm z)) = E.P (Iic (A/L)) z :=
    rareReturn_reached_comoving_cap (x := base c) completedSectors rfl hL₀ A z
  have hIn : boundedEnergy (base c) (R/L) (S v) := by
    have h := hScale R (S v)
    rw [S.symm_apply_apply, show E.P (Iic R) v = v from hv] at h
    exact h.symm
  have hBand := broad_dated_energy w T i hIn
  have hWidth : 2*(w.C₁/r (w.d+i)) ≤ 1/L := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hs hL₀).mpr
    rw [one_mul]
    calc
      _ ≤ L^(2/100 : ℝ)*L := mul_le_mul_of_nonneg_right hGrowth hL₀.le
      _ = L^(102/100 : ℝ) := by
        nth_rw 2 [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀]
        norm_num
      _ ≤ _ := hi
  have hCap : R/L+2*(w.C₁/r (w.d+i)) ≤ (R+1)/L := by
    rw [add_div]
    exact add_le_add le_rfl hWidth
  have hOut : E.P (Iic ((R+1)/L)) u = u := boundedEnergy_mono hCap hBand
  change E.P (Iic (R+1)) (S.symm u) = S.symm u
  apply S.injective
  rw [hScale, S.apply_symm_apply]
  exact hOut

theorem broad_inputs_of_caps {c : Constants} {L R D a : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (ha : ∀ k : ℕ, ∀ᶠ n in atTop, a n^k ≤ L n)
    (h : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n^(41/100 : ℝ) ∧
      1 ≤ a n ∧ boundedEnergy (base c) (R n*a n+1) (v n) ∧ ‖v n‖ ≤ D n) :
    BroadInputs (base c) L R (fun n => L n^2 * D n) v := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hL.eventually_ge_atTop 1, h] with n hLn hn
    obtain ⟨hR, hRMax, _, _, hNorm⟩ := hn
    exact ⟨hR, hRMax, hNorm.trans
      (le_mul_of_one_le_left ((norm_nonneg _).trans hNorm) (one_le_pow₀ hLn))⟩
  · intro m
    filter_upwards [hL.eventually_ge_atTop ((3 : ℝ)^m), ha m, h]
      with n hThree hA hn
    obtain ⟨hR, _, hOneA, hCap, hNorm⟩ := hn
    have hRA : 1 ≤ R n*a n := one_le_mul_of_one_le_of_one_le hR hOneA
    have hCeiling : 0 ≤ R n*a n+1 := by linarith only [hRA]
    let E := (base c).F.energy
    have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
    obtain ⟨z, hz, hZ⟩ := reached_wait_capped_power E hE hCeiling (Nat.cast_nonneg m) hCap
    have hPower : (1+(R n*a n+1))^m ≤ 3^m*(R n)^m*(a n)^m := calc
      _ ≤ (3*(R n*a n))^m := pow_le_pow_left₀ (by positivity) (by linarith only [hRA]) m
      _ = _ := by rw [mul_pow, mul_pow]; ring
    have hL₀ : 0 ≤ L n := (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m).trans hThree
    have hA₀ : 0 ≤ (a n)^m := pow_nonneg (zero_le_one.trans hOneA) m
    have hD₀ : 0 ≤ D n := (norm_nonneg _).trans hNorm
    have hR₀ : 0 ≤ (R n)^m := pow_nonneg (zero_le_one.trans hR) m
    refine ⟨z, hz, hZ.trans ?_⟩
    rw [Real.rpow_natCast]
    calc
      _ ≤ (3^m*(R n)^m*(a n)^m)*D n := mul_le_mul hPower hNorm (norm_nonneg _) (by positivity)
      _ = ((3^m*(a n)^m)*(R n)^m)*D n := by ring
      _ ≤ ((L n*L n)*(R n)^m)*D n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hThree hA hA₀ hL₀) hR₀) hD₀
      _ = (L n^2*D n)*(R n)^m := by ring
      _ ≤ 2*((L n^2*D n)*(R n)^m) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
