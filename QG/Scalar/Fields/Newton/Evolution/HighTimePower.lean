import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertionPower
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Polynomial graph bounds for the radial time insertion on broad inputs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Dynamics.Radiation
open RadialRegistration (base before)
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The raw radial energy differs from the free action by a column of
polynomially bounded graph norm at each fixed comoving order. -/
theorem high_time_power {c : Constants} {σ : Comparison completedHilbert}
    {F : Factors (before c σ)} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := before c σ) F.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := before c σ) F.radial.symm d₀)
    (hOrders : ∀ m : ℕ, QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial univ m m ∧
      QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy F.radial.symm univ m m)
    {L R D : ℕ → ℝ} {y : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (hv : BroadInputs (base c) L R D v) (p : ℕ) :
    ∀ᶠ n in atTop,
      let V := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      ∃ a err, Graph (base c).F.energy.operator (V (v n)) (V a) ∧
        Graph (base c).F.energy.operator (F.radial (V (v n))) (F.radial (V (a + err))) ∧
        (base c).F.energy.graphBound p err ((L n)^(4*(2*p+1)) * D n) := by
  let E := (before c σ).F.energy
  have hF : (before c σ).F = completedSectors.fock c.hbar := rfl
  obtain ⟨M, hM, hBound⟩ := hy.bounded
  obtain ⟨C, _, hPower⟩ := softEnergy_insertion_power completedSectors hF hd₀ p
    hRadial hRadialInv (hOrders (p+1)).1 (hOrders p).2
  filter_upwards [hy.smooth, hBound, hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (2*C),
    hL.eventually (softLabel_maximum M), hL.eventually (softLabel_radius c M hM (p+3) one_pos),
    hL.eventually (softLabel_radius c M hM (p+2) one_pos), hv.1, hv.2 (p+1)]
    with n hValid hBound hL₁ hCAbs hMax hLabel₁ hLabel₂ hRange hTop
  have hL₀ := zero_lt_one.trans_le hL₁
  have hD := (norm_nonneg (v n)).trans hRange.2.2
  let g := L n • toAmp c (y n)
  let s := 1 + (L n)^2 * normAmp (y n)^2
  obtain ⟨hg, hPair, hValid₁, hNorm₁⟩ := hLabel₁ hValid.1 hBound hValid.2
  obtain ⟨_, _, hValid₂, hNorm₂⟩ := hLabel₂ hValid.1 hBound hValid.2
  have hsBound : s * L n ≤ (L n)^4 := by
    have hMax' : s ≤ (L n)^3 := by
      rw [← Real.rpow_natCast]
      exact hMax hBound
    simpa only [← pow_succ] using mul_le_mul_of_nonneg_right hMax' hL₀.le
  have hRBound : R n ≤ (L n)^4 := calc
    _ ≤ (L n)^(41/100 : ℝ) := hRange.2.1
    _ ≤ (L n)^(4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    _ = _ := Real.rpow_natCast (L n) 4
  have hTop' : E.graphBound (↑(p+1 : ℕ)) (v n) ((2*D n)*((L n)^4)^(p+1)) := by
    obtain ⟨z, hz, hzN⟩ := hTop
    exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hRange.1) hRBound _) (by positivity))⟩
  have hPair' : 1 + (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re ≤ (L n)^4 := by
    have hs₀ : 0 ≤ s := by dsimp only [s]; positivity
    exact hPair.le.trans ((le_mul_of_one_le_right hs₀ hL₁).trans hsBound)
  have hSqrt : Real.sqrt (s * (L n)^(1 : ℝ)) ≤ Real.sqrt ((L n)^4) :=
    Real.sqrt_le_sqrt (by rwa [Real.rpow_one])
  obtain ⟨a, err, ha, he, z, hz, hzN⟩ := hPower hL₀ (one_le_pow₀ hL₁) hg hPair'
    hValid₁ (hNorm₁.trans hSqrt) hValid₂ (hNorm₂.trans hSqrt)
    (hRange.2.2.trans (le_mul_of_one_le_left hD (by norm_num))) hTop'
  refine ⟨a, err, ha, he, z, hz, hzN.trans ?_⟩
  have hC' : (2*C) * (L n)⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one hL₀]
  calc
    _ = ((2*C) * (L n)⁻¹) * ((L n)^(4*(2*p+1)) * D n) := by rw [pow_mul]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hC'

end QG.Scalar.Fields
