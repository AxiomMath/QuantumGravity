import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadScaleBand
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip

/-! Lab energy caps and broad inputs after one far shell. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false

theorem broad_tight_lab {c : Constants} {L R a : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (ha : ∀ m : ℕ, ∀ᶠ n in atTop, a n^m ≤ L n)
    (h : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n^(41/100 : ℝ) ∧
      1 ≤ a n ∧ boundedEnergy (base c) (R n*a n) (v n)) :
    ∀ᶠ n in atTop, boundedEnergy (base c) (L n^(201/200 : ℝ))
      (completedSectors.scaling (L n) (v n)) := by
  filter_upwards [hL.eventually_ge_atTop 1, ha 1, h] with n hLn hA hn
  obtain ⟨hR, hRMax, _, hCap⟩ := hn
  let S := completedSectors.scaling (L n)
  let E := (base c).F.energy
  have hL₀ : 0 < L n := zero_lt_one.trans_le hLn
  have hScale := rareReturn_reached_comoving_cap (x := base c) completedSectors rfl
    hL₀ (R n*a n) (S (v n))
  change S (E.P (Iic (R n*a n)) (S.symm (S (v n)))) =
    E.P (Iic (R n*a n/L n)) (S (v n)) at hScale
  rw [S.symm_apply_apply, show E.P (Iic (R n*a n)) (v n) = v n from hCap] at hScale
  have hPrice : R n*a n/L n ≤ L n^(201/200 : ℝ) := calc
    _ ≤ (R n*L n)/L n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hA) (zero_le_one.trans hR)) hL₀.le
    _ = R n := mul_div_cancel_right₀ _ hL₀.ne'
    _ ≤ L n^(41/100 : ℝ) := hRMax
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)
  exact boundedEnergy_mono hPrice hScale.symm

theorem broad_far_inputs {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a)
    {L R D a₀ : ℕ → ℝ} {v : ℕ → completedHilbert.E} {i : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) (ha : ∀ m : ℕ, ∀ᶠ n in atTop, a₀ n^m ≤ L n)
    (h : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n^(41/100 : ℝ) ∧
      1 ≤ a₀ n ∧ boundedEnergy (base c) (R n*a₀ n) (v n) ∧ ‖v n‖ ≤ D n)
    (hi : ∀ᶠ n in atTop, L n^(102/100 : ℝ) ≤ r (Z.window.d+i n) ∧
      r (Z.window.d+i n) ≤ L n^32) :
    BroadInputs (base c) L R (fun n => L n^102*D n) (fun n =>
      let S := completedSectors.scaling (L n)
      let T := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200 : ℝ))) (i n)
      S.symm (T (S (v n)))) := by
  let u (n : ℕ) :=
    let S := completedSectors.scaling (L n)
    let T := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200 : ℝ))) (i n)
    S.symm (T (S (v n)))
  let D' (n : ℕ) := L n^100*D n
  have hWeight : (fun n => L n^2 * D' n) = fun n => L n^102*D n := by
    funext n
    dsimp only [D']
    ring
  change BroadInputs (base c) L R (fun n => L n^102*D n) u
  rw [← hWeight]
  apply broad_inputs_of_caps (a := a₀) hL ha
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually (broad_far_transfer Z.window),
    hL.eventually (broad_dated_wide Y), h, hi] with n hLn hTransfer hWide hn hInRange
  obtain ⟨hR, hRMax, hA, hCap, hNorm⟩ := hn
  let S := completedSectors.scaling (L n)
  let B := 2*L n^(201/200 : ℝ)
  let T := Z.window.datedShell completedSectors (Y.U B) (i n)
  refine ⟨hR, hRMax, hA, hTransfer (Y.U B) (i n) hInRange.1 hCap, ?_⟩
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : ‖T‖ ≤ L n^100 := hWide hB le_rfl (i n) hInRange.2
  change ‖S.symm (T (S (v n)))‖ ≤ L n^100*D n
  rw [S.symm.norm_map]
  exact (T.le_of_opNorm_le hT _).trans
    (mul_le_mul_of_nonneg_left (by rwa [S.norm_map]) (pow_nonneg (zero_le_one.trans hLn) _))

end QG.Scalar.Dynamics.Radiation
