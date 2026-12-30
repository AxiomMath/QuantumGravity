import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadGate
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadCommonPower

/-! Uniform shell prices and the tapered energy-gate commutator on the
literal masked and unmasked raw rows. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private shellSubtractionWeight_borel shellSubtractionWeight_le
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- The scheduled starting stage gives the annular price and small
energy width simultaneously at every dated shell index. -/
theorem broad_all_prices {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W) i,
      let w := Z.window
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      ℓ^122 * Real.sqrt ((w.cap i : ℝ)+1) / s ≤ 1 ∧ 8*(w.C₁/s) ≤ 1 := by
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 122 (zero_lt_one : 0 < (1 : ℝ))
  let floor := 1 + 8*(2*c.hbar+1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max jmin floor)] with j₀ hj₀
  intro W η Z i w s ℓ
  have hs : 0 < s := radialDyad_pos (w.d+i)
  have hJ₀ : (j₀ : ℝ) ≤ w.J i := by
    rw [show w.J i = W.stage ((2 : ℝ)^(w.d+i)) from Z.scheduled.index i]
    exact Nat.cast_le.mpr (((Z.scheduled.start _).mp (Nat.le_add_right _ _)).2)
  have hUpper : w.J i ≤ 1 + Real.log (1+s) := (w.stage i).2
  have hTwo : 2 ≤ s := by
    have hStart : 25 ≤ w.d := Z.start
    simpa only [s, r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ w.d+i by omega)
  have hCap : (w.cap i : ℝ) ≤ 2*s^2*(w.J i)^(-1/8 : ℝ) := by
    rw [show w.cap i = 2*QG.Scalar.Integration.RegisteredSplitting.occupation s (w.J i) from Z.scheduled.cap i, QG.Scalar.Integration.RegisteredSplitting.occupation,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hJ : 0 ≤ w.J i := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage i).1
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ _))) (by norm_num)
  refine ⟨hStage hTwo ((le_max_left _ _).trans (hj₀.trans hJ₀)) hUpper hCap, ?_⟩
  have hFloor : floor ≤ w.J i := (le_max_right _ _).trans (hj₀.trans hJ₀)
  have hLog : Real.log (1+s) ≤ s := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+s by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ hs, one_mul, show w.C₁ = 2*c.hbar+1 from Z.scheduled.energy]
  dsimp only [floor] at hFloor
  linarith only [hFloor, hUpper, hLog]

/-- The first taper has a commutator form bound on the two energy-capped
columns, uniform over every raw dyad and both mask choices. -/
theorem broad_raw_gate_pair {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      let E : Spectrum completedHilbert := (base c).F.energy
      ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (n j : ℕ),
        let G := broadGate c d 1 2
        let H := Y.A t b n j
        ∀ x y : completedHilbert.E, finiteCount (base c) n y →
          E.P (Iic (2*d)) x = x → E.P (Iic (2*d)) y = y →
          ‖⟪x, G (H y) - H (G y)⟫_ℂ‖ ≤ d*‖x‖*‖y‖ := by
  filter_upwards [broad_all_prices c C] with j₀ hAll
  intro W η Z visible Ec δ a Y E
  obtain ⟨K, hK, hRows⟩ := shell_subtraction_newton_window_rows Y 1
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (12000*K)] with d hd hLarge
  intro t b n j G H x y hy hxB hyB
  have hdPos : 0 < d := zero_lt_one.trans_le hd
  let b₁ := d-d/1000
  let b₂ := d-2*(d/1000)
  let b₃ := d+2*(d/1000)
  let b₄ := d+d/1000
  let A (β : ℝ) := E.bounded (shellSubtractionWeight β 1)
  let U (β : ℝ) := A β (H y) - H (A β y)
  let M := K * ‖x‖ * (3*d*‖y‖)
  have hPair (β : ℝ) (hβ : β ≤ 2*d) : ‖⟪x, U β⟫_ℂ‖ ≤ M := by
    have hForm := hRows (V := univ) MeasurableSet.univ (fun _ _ _ => Iff.rfl)
      (D := 2*d) (B₀ := 1) β (mul_nonneg (by norm_num) hdPos.le) zero_le_one false t b j
      (fun _ _ => subset_univ _) (fun i _ => (hAll Z i).1) (fun i _ => (hAll Z i).2)
      n x y hxB hyB hy
    have hWeight :
        (impulseActiveEnergy completedSectors c.hbar (V := univ) MeasurableSet.univ).bounded
          (shellSubtractionWeight β 1) = A β :=
      impulseActiveEnergy_univ_bounded completedSectors c.hbar (shellSubtractionWeight_borel β 1)
    have hPower : ‖⟪x, U β⟫_ℂ‖ ≤ K * ‖x‖ * ‖A β y‖ := by
      simpa only [hWeight, Bool.false_eq_true, ite_false, mul_one, mul_assoc] using hForm
    have hNorm : ‖A β‖ ≤ 1 + max β 0 :=
      boundedNorm E (shellSubtractionWeight_borel β 1) (by positivity) (fun e => by
        simpa only [pow_one] using shellSubtractionWeight_le β 1 e)
    have hMax : max β 0 ≤ 2*d := max_le hβ (by positivity)
    have hApply : ‖A β y‖ ≤ 3*d*‖y‖ :=
      (A β).le_of_opNorm_le (hNorm.trans (by linarith only [hMax, hd])) y
    exact hPower.trans (mul_le_mul_of_nonneg_left hApply (mul_nonneg hK (norm_nonneg _)))
  have h₁ := hPair b₁ (by dsimp only [b₁]; linarith only [hd])
  have h₂ := hPair b₂ (by dsimp only [b₂]; linarith only [hd])
  have h₃ := hPair b₃ (by dsimp only [b₃]; linarith only [hd])
  have h₄ := hPair b₄ (by dsimp only [b₄]; linarith only [hd])
  let w : ℝ := d/1000
  let z : ℂ := (w : ℂ)⁻¹
  have hz : ‖z‖ = 1000/d := by
    dsimp only [z, w]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_div]
  have hExpand : G (H y) - H (G y) = z • ((U b₁ - U b₂) - (U b₃ - U b₄)) := by
    have hGate : G = z • ((A b₁ - A b₂) - (A b₃ - A b₄)) := by
      simp only [G, broadGate, z, w, b₁, b₂, b₃, b₄, one_mul, E, A]
      norm_num
    rw [hGate]
    simp only [sub_apply, smul_apply, map_smul, map_sub, ← smul_sub, U]
    congr 1
    abel
  rw [hExpand, inner_smul_right, norm_mul, hz]
  simp only [inner_sub_right]
  calc
    _ ≤ (1000/d) * ((M + M) + (M + M)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
          ((norm_sub_le _ _).trans (add_le_add h₃ h₄)))) (by positivity)
    _ = (12000*K) * ‖x‖ * ‖y‖ := by
      dsimp only [M]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLarge (norm_nonneg _)) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
