import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice
import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedMoments
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalLabels
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS

/-! Subpower bounds for the centred spatial charge of a fitted joint column. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Fields QG.Scalar.Laboratory Radiation
open private amp_of_labelWeight_one rms_raw_coordinate_graph
  from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS

set_option autoImplicit false

/-- Each spatial momentum graph of a fitted column has subpower residual
after subtracting its classical flux at the physical scale. -/
theorem fitted_spatial_subpower {c : Constants} {x : Realized c} (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L : ℕ → ℝ} {p : ℕ → Amp}
    {v : ℕ → x.H.E} (hL : Tendsto L atTop atTop) (hp : FittedCentre c L p)
    (hv : JointColumn (S.fock c.hbar).energy L v) :
    ∃ T : ℕ → ℝ, subpower atTop L T 0 ∧ ∀ᶠ n in atTop, ∀ j : Fin 3,
      let u := fittedFrame F S (L n) 1 (p n) (v n)
      ∃ y, Graph (x.C.momentum j) u y ∧ ‖y - (L n * flux (p n) j) • u‖ ≤ T n := by
  obtain ⟨B, hB, hSpatial⟩ := fittedEndpoint_spatial_installed_price F S hF 0
  obtain ⟨Z, hZ, hGraph⟩ := hv.price hL 1
  let D₀ : ℝ := 2 ^ (1 + 1 : ℕ) * c.hbar
  let D₁ := D₀ * (Real.sqrt c.hbar)⁻¹
  let D := max D₀ D₁
  have hD : 0 ≤ D := (mul_nonneg (by positivity) c.quantum.le).trans (le_max_left D₀ D₁)
  let size (n : ℕ) := normAmp (toAmp c (p n)) + xNorm 2 (p n)
  have hSize₀ (n : ℕ) : 0 ≤ size n := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let T (n : ℕ) := (B * D * size n + 1) * |Z n|
  refine ⟨T, ?_, ?_⟩
  · intro ε hε
    let δ := ε / 3
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hp.size 2 δ hδ, hZ δ hδ,
      ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop (B * D + 1)]
      with n hLn hSize hPrice hConst
    have hLp := zero_lt_one.trans_le hLn
    have hSizeN : size n ≤ L n ^ δ := (le_abs_self _).trans (by
      simpa only [zero_add] using hSize)
    rw [zero_add] at hPrice ⊢
    have hBD := mul_nonneg hB.le hD
    have hFactor : B * D * size n + 1 ≤ (B * D + 1) * L n ^ δ := by
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hSizeN hBD) (Real.one_le_rpow hLn hδ.le)
    rw [show |T n| = T n from abs_of_nonneg
      (mul_nonneg (add_nonneg (mul_nonneg hBD (hSize₀ n)) zero_le_one) (abs_nonneg _))]
    calc
      T n ≤ ((B * D + 1) * L n ^ δ) * L n ^ δ :=
        mul_le_mul hFactor hPrice (abs_nonneg _) (by positivity)
      _ ≤ (L n ^ δ * L n ^ δ) * L n ^ δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConst (by positivity))
          (by positivity)
      _ = L n ^ ε := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
        congr 1
        dsimp only [δ]
        ring
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hGraph] with n hLn hGraphN
    intro j
    let g := toAmp c (p n)
    let q (i : Index) (k : Space3) := at4 (quantum c k) i
    let E := (S.fock c.hbar).energy
    let J := fittedFrame F S (L n) 1 (p n)
    let C : Four := L n • (0, flux (p n))
    have hWeighted (i : Index) : Amplitude (weightAmp (labelWeight 1) (weightAmp (q i) g)) ∧
        normAmp (weightAmp (labelWeight 1) (weightAmp (q i) g)) ≤ D * size n := by
      have h := weighted_charge_of_energy_remainder c 1 i (hp.valid n) (hp.smooth n 2)
      change Amplitude (weightAmp (labelWeight 1) (weightAmp (q i) g)) ∧
        normAmp (weightAmp (labelWeight 1) (weightAmp (q i) g)) ≤
          D₀ * normAmp g + D₁ * xNorm 2 (p n) at h
      refine ⟨h.1, h.2.trans ?_⟩
      change _ ≤ D * (normAmp g + xNorm 2 (p n))
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hLabel (i : Index) : Amplitude (weightAmp (q i) g) := amp_of_labelWeight_one (hWeighted i).1
    have hComm : Amplitude (weightAmp (q j.succ) (weightAmp (labelWeight 1) g)) := by
      convert (hWeighted j.succ).1 using 1
      funext k
      exact smul_comm (↑(q j.succ k) : ℂ) (↑(labelWeight 1 k) : ℂ) (g k)
    obtain ⟨_, z, hz, hzN⟩ := hGraphN
    have hz₁ : Graph (E.power ((0 + 1 : ℕ) : ℝ)) (v n) z := by
      simpa only [Nat.zero_add, Nat.cast_one] using hz
    let A := (oneDateLadder_exists S (hLabel j.succ)).some
    have hω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) := hLabel 0
    obtain ⟨a, _, za, _, _, ha, _, hza, hzaN, _, _, _, _⟩ :=
      hSpatial j (b := 1) (zero_lt_one.trans_le hLn) one_ne_zero (p n) 0
        (by simpa only [one_pow, inv_one, one_smul] using hp.smooth n)
        (by simpa only [one_pow, inv_one, one_smul] using hp.valid n)
        (by simpa only [one_pow, inv_one, one_smul] using hω)
        (by simpa only [one_pow, inv_one, one_smul] using hLabel j.succ)
        (by simpa only [one_pow, inv_one, one_smul] using hComm)
        (by simpa only [Nat.zero_add, one_pow, inv_one, one_smul] using (hWeighted j.succ).1)
        (by simpa only [one_pow, inv_one, one_smul] using A) hz₁
    have hza' : a = za := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hza)
    have haN : ‖a‖ ≤ (B * normAmp (weightAmp (labelWeight 1) (weightAmp (q j.succ) g)) +
        (L n)⁻¹) * ‖z‖ := by
      rw [hza']
      simpa only [one_pow, inv_one, one_smul, mul_one, Nat.zero_add] using hzaN
    have hCharge := rms_raw_coordinate_graph (b := 1) one_ne_zero C j.succ ha
    change Graph (x.C.momentum j) (J (v n))
      ((1 : ℝ)^2 • J a + (L n * flux (p n) j) • J (v n)) at hCharge
    rw [one_pow, one_smul] at hCharge
    refine ⟨_, hCharge, ?_⟩
    change ‖J a + (L n * flux (p n) j) • J (v n) - (L n * flux (p n) j) • J (v n)‖ ≤ T n
    rw [add_sub_cancel_right, J.norm_map]
    refine haN.trans (mul_le_mul ?_ (hzN.trans (le_abs_self _)) (norm_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg hB.le hD) (hSize₀ n)) zero_le_one))
    rw [mul_assoc B D]
    exact add_le_add (mul_le_mul_of_nonneg_left (hWeighted j.succ).2 hB.le) (inv_le_one_of_one_le₀ hLn)

end QG.Scalar.Dynamics.Einstein
