import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRadialCells
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellCarrier
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper

/-! Signed radial flight on the two propagated shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Canonical
open QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields QG.Scalar.Scattering
open private fitted_energy_eq_body from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {pack : Packets x}
  {collision : CollisionData} {f : Factors x}

private theorem shell_radial_free_supported {test : ∀ n, Shell n → Spins n → Prop}
    {v : x.H.E} (hv : Supported x v test) (t : ℝ) : Supported x (x.F.free t v) test := by
  intro n
  filter_upwards [hv n, fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v] with k hk hFree σ hNZ
  apply hk σ
  intro hZero
  apply hNZ
  change x.F.wave n (x.F.free t v) k =
    forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave n v k at hFree
  rw [hFree, Pi.smul_apply, hZero, smul_zero]

private theorem shell_radial_supported_floor {v : x.H.E} {b : ℝ}
    (hv : Supported x v (fun _ k _ => b ≤ (freeTotal c.hbar k).1)) :
    x.F.energy.P (Ici b) v = v := by
  rw [x.F.totalEnergy (Ici b) measurableSet_Ici]
  apply wave_extensionality x.F
  intro n
  filter_upwards [hv n, x.F.particles (Prod.fst ⁻¹' Ici b) (measurable_fst measurableSet_Ici) n v] with k hk hWave
  rw [hWave]
  split_ifs with he
  · rfl
  · funext σ
    exact (not_ne_iff.mp (fun hNZ => he (hk σ hNZ))).symm

/-- At polynomially bounded signed times, the actual installed radial
product changes free flight on either propagated shell by a rapid norm
error. The same large-scale cutoff works for all shell-supported vectors
and all such times. -/
theorem shifted_shell_radial_flight (R : RadialProduct.Data pack collision f)
    {C C₀ ρ θ : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hρ : 0 ≤ ρ)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000)
    {N p : ℝ} (_hN : 0 ≤ N) (_hp : 0 ≤ p) :
    ∀ᶠ d : ℝ in atTop, ∀ v : x.H.E,
      Supported x v (fun _ k σ => ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ) →
      ∀ t : ℝ, |t| ≤ d^p →
        ‖f.radial.symm (x.F.free t (f.radial v)) - x.F.free t v‖ ≤ d^(-N) * ‖v‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((p+N)/(9/10 : ℝ))
  have hm' : p-(9/10 : ℝ)*m < -N := by linarith only [(div_lt_iff₀ (by norm_num : (0:ℝ) < 9/10)).mp hm]
  obtain ⟨K, hK, hComparison⟩ := shifted_shell_radial_cell_comparison R m
  let A := R.upper.fit.region
  have hMass := upperMass_pos c
  have hCpos := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually_ge_atTop (c.mass*R.M.B),
    shell_impulse_eventual_rpow_le (A := 2) (B := c.mass/C)
      (show (9/10 : ℝ) < 1-ρ by linarith) (by positivity),
    shell_impulse_eventual_rpow_le (A := 2*K/c.hbar) (B := 1) hm' zero_lt_one,
    shifted_shell_carrier_exclusions c R.d.windows A.stage_min A.profiles A.a_pos
      A.carrierStart R.V.blocks.trialPower hC hC₀ hρ hρθ hθ hθ'] with d hd hAbove hFloor hRate hMiss
  intro v hv t ht
  let r := d^(9/10 : ℝ)
  have hdpos := zero_lt_one.trans_le hd
  have hr : 0 < r := Real.rpow_pos_of_pos hdpos _
  have hFloor' {n : ℕ} (k : Shell n) (σ : Spins n)
      (hk : ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ) :
      2*r ≤ (freeTotal c.hbar k).1 := by
    have hFilling : d^(1-ρ)/C ≤ Body.energy c k := by
      rcases hk with hf | hh
      · exact hf.1.1
      · have hExp : d^(1-ρ) ≤ d := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (show 1-ρ ≤ 1 by linarith)
        exact (div_le_div_of_nonneg_right hExp hCpos.le).trans (shell_hard_total hd hθ.le hh).1
    calc
      _ ≤ (c.mass/C) * d^(1-ρ) := hFloor
      _ = c.mass * (d^(1-ρ)/C) := by ring
      _ ≤ c.mass * Body.energy c k := mul_le_mul_of_nonneg_left hFilling hMass.le
      _ = _ := by
        rw [← fitted_energy_eq_body c k]
        change c.mass * ((freeTotal c.hbar k).1 / c.mass) = _
        field_simp
  have hV : x.F.energy.P (Ici (2*r)) v = v := shell_radial_supported_floor (by
    intro n
    filter_upwards [hv n] with k hk σ hNZ
    exact hFloor' k σ (hk σ hNZ))
  have hActive : A.active v = 0 := by
    apply wave_extensionality x.F
    intro n
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have hZero : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa [S] using S.wave_smul n 0 v
    filter_upwards [A.wave n v, hv n, hZero] with k hA hk hz
    rw [hA, hz]
    split_ifs with hIn
    · funext σ
      by_contra hNZ
      exact (hMiss k σ (hk σ hNZ)).2.2.1 hIn
    · rfl
  have hPulse (w : x.H.E) (hw : Supported x w (fun _ k σ =>
      ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ)) : R.pulse.apply w = w := by
    apply rareReturn_outgoing_pulse_fixes_off_windows R.pulse
    intro n
    filter_upwards [hw n] with k hk hWindow
    funext σ
    by_contra hNZ
    exact (hMiss k σ (hk σ hNZ)).2.1 hWindow
  let U := R.pulse.apply.symm.trans f.radial
  have hRemove (w : x.H.E) (hw : R.pulse.apply w = w) : U w = f.radial w := by
    have he : R.pulse.apply.symm w = w := R.pulse.apply.symm_apply_eq.mpr hw.symm
    simp only [U, LinearIsometryEquiv.trans_apply, he]
  have hComp := hComparison hr (hAbove.trans (by linarith : r ≤ 2*r)) v hV hActive t
  change ‖x.F.free t (U v) - U (x.F.free t v)‖ ≤ _ at hComp
  rw [hRemove v (hPulse v hv), hRemove _ (hPulse _ (shell_radial_free_supported hv t))] at hComp
  have hRate' : 2 * (|t| / c.hbar * (K / r^m)) ≤ d^(-N) := calc
    _ ≤ 2 * (d^p / c.hbar * (K / r^m)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht c.quantum.le)
        (div_nonneg hK (pow_nonneg hr.le m))) (by norm_num)
    _ = (2*K/c.hbar) * d^(p-(9/10 : ℝ)*m) := by
      rw [Real.rpow_sub hdpos, Real.rpow_mul hdpos.le, Real.rpow_natCast]
      dsimp only [r]
      ring
    _ ≤ _ := by simpa only [one_mul] using hRate
  calc
    _ = ‖x.F.free t (f.radial v) - f.radial (x.F.free t v)‖ := by
      rw [← f.radial.norm_map (f.radial.symm (x.F.free t (f.radial v)) - x.F.free t v), map_sub,
        LinearIsometryEquiv.apply_symm_apply]
    _ ≤ _ := hComp.trans (mul_le_mul_of_nonneg_right hRate' (norm_nonneg _))

end QG.Scalar.Dynamics.Radiation
