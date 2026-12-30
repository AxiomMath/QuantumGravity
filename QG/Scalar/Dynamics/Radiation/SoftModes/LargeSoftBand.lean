import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Uniform subpower propagation of a comoving energy band through the moving radial clock. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private graphBound_add_rare graphBound_free_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softBand_cap_power {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 1+R ≤ ρ)
    (N : ℕ) {v : x.H.E} (hv : boundedEnergy x R v) :
    x.F.energy.graphBound N v (‖v‖ * ρ^N) := by
  obtain ⟨z, hz, hzN⟩ := reached_wait_capped_power x.F.energy (freeOrbit x.F c.quantum).positive
    hR (Nat.cast_nonneg N) (show x.F.energy.P (Iic R) v = v from hv)
  refine ⟨z, hz, hzN.trans ?_⟩
  rw [Real.rpow_natCast, mul_comm ‖v‖]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρ N) (norm_nonneg _)

/-- The moving radial clock pays an arbitrarily small power loss on each
comoving energy band up to (L^{91/100}). The smallness threshold is chosen
before the smooth bounds, graph order, loss and signed time cap. -/
theorem softBand_moving_clock (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R₀ S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ (N : ℕ),
        (QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ N N ∧
          QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ N N) →
        (QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ (↑(2*N : ℕ)) (↑(2*N : ℕ)) ∧
          QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ (↑(2*N : ℕ)) (↑(2*N : ℕ))) →
        ∀ {ξ : ℝ}, 0 < ξ → ∀ D : ℝ, ∀ᶠ L : ℝ in atTop,
        ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
          xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L^5) : ℝ)) ≤ ε →
          ∀ {R : ℝ}, 1 ≤ R → R ≤ L^(91/100 : ℝ) →
          ∀ {v : x.H.E}, boundedEnergy x R v → ∀ {T : ℝ}, |T| ≤ D →
            x.F.energy.graphBound N (softMovingClock f S L T (L • toAmp c y) v)
              (L^ξ * R^N * ‖v‖) := by
  obtain ⟨ε, hε, hSmooth⟩ := soft_radial_smooth R₀ S hF hLower hUpper
  refine ⟨ε, hε, ?_⟩
  intro M hM N hOrders hOrders₂ ξ hξ D
  let η := min (ξ / (4 * ((N : ℝ)+1))) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηN : 2*η*(N : ℝ) ≤ ξ/2 := by
    have hLimit : η * (4*((N : ℝ)+1)) ≤ ξ :=
      (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    nlinarith
  obtain ⟨K, hK, hRapid⟩ := hSmooth M hM hη (8*N)
  obtain ⟨C, hC, hBall⟩ := softBall_moving_clock S hF hd₀ N hRadial hRadialInv hOrders
  obtain ⟨C₂, hC₂, hBall₂⟩ := softBall_moving_clock S hF hd₀ (2*N) hRadial hRadialInv hOrders₂
  let A := K * (1+max D 0/c.hbar)
  have hA : 0 ≤ A := by dsimp only [A]; positivity [c.quantum]
  let B := Real.sqrt (A*(C₂+1))
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  filter_upwards [eventually_ge_atTop (2 : ℝ), softLabel_maximum M, hRapid,
    softLabel_radius c M hM (N+2) hη,
    softLabel_radius c M hM (2*N+2) (by norm_num : (0 : ℝ) < 1),
    (tendsto_rpow_atTop (by positivity : 0 < ξ/2)).eventually_ge_atTop (max (C*2^N) (B+2^N))]
    with L hL₂ hMax hRapid hLabel hLabel₂ hAbsorb
  intro y hy hY ha hSmall R hR hRtop v hv T hT
  let g := L • toAmp c y
  let d := 1 + L^2 * normAmp y^2
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans hL₂
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨hg, hdPair, hw, hwN⟩ := hLabel hy hY ha
  change 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re = d at hdPair
  by_cases hCase : L^η < d ∧ R ≤ d*L^(-η)
  · obtain ⟨_, _, hw₂, hwN₂⟩ := hLabel₂ hy hY ha
    have hdMax : d ≤ L^3 := by rw [← Real.rpow_natCast L 3]; exact hMax hY
    have hRleL : R ≤ L := hRtop.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num : (91/100 : ℝ) ≤ 1))
    have hCap₄ : 1+R ≤ L^4 := by
      have hCap₂ : 1+R ≤ L^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL₂) hL₀.le]
      exact hCap₂.trans (pow_le_pow_right₀ hL (by decide))
    have hd₄ : d ≤ L^4 := hdMax.trans (pow_le_pow_right₀ hL (by decide))
    have hw₄ : normAmp (weightAmp (softConcentrationWeight c (2*N+2)) g) ≤ Real.sqrt (L^4) := by
      refine hwN₂.trans (Real.sqrt_le_sqrt ?_)
      rw [Real.rpow_one, show L^(4 : ℕ) = L^3*L by ring]
      exact mul_le_mul_of_nonneg_right hdMax hL₀.le
    have hTop₂ := softBand_cap_power hR₀ hCap₄ (2*N) hv
    have hClock₂ := hBall₂ hL₀ T (one_le_pow₀ hL) hg (hdPair.trans_le hd₄)
      hw₂ hw₄ le_rfl hTop₂
    let u := softMovingClock f S L T g v
    let w := u - x.F.free T v
    have hCap := boundedEnergy_mono (le_min hCase.2 hRtop) hv
    have hFast : ‖w‖ ≤ A * L^(-((8*N : ℕ) : ℝ)) * ‖v‖ := by
      change ‖softMovingClock f S L T g v - x.F.free T v‖ ≤ _
      rw [softMovingClock_sub_free_norm f S hF hL₀ T hg]
      refine (hRapid hy hY ha hSmall hCase.1 hCap T).trans ?_
      have hTime : 1+|T|/c.hbar ≤ 1+max D 0/c.hbar :=
        add_le_add_right (div_le_div_of_nonneg_right (hT.trans (le_max_left D 0)) c.quantum.le) 1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTime hK) (by positivity)) (norm_nonneg _)
    obtain ⟨a, ha', haN⟩ := hClock₂
    obtain ⟨b, hb, hbN⟩ := graphBound_free_rare T hTop₂
    have hw₂Graph : Graph (E.power (↑(2*N : ℕ))) w (a-b) := graphSub ha' hb
    have hw₂Norm : ‖a-b‖ ≤ (C₂+1) * (L^4)^(2*N) * ‖v‖ := by
      refine (norm_sub_le _ _).trans ((add_le_add haN hbN).trans_eq ?_)
      ring
    obtain ⟨z, hz, hzN⟩ := powerMidpoint hE (Nat.cast_nonneg (2*N))
      ((powerZero E w w).mpr rfl) hw₂Graph
    rw [show (0 + (↑(2*N : ℕ) : ℝ))/2 = (N : ℝ) by push_cast; ring] at hz
    have hCancel : L^(-((8*N : ℕ) : ℝ)) * (L^4)^(2*N) = 1 := by
      rw [← pow_mul, show (4 : ℕ)*(2*N) = 8*N by omega, ← Real.rpow_natCast,
        ← Real.rpow_add hL₀, neg_add_cancel, Real.rpow_zero]
    have hzNorm : ‖z‖ ≤ B * ‖v‖ := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      calc
        ‖z‖^2 ≤ ‖w‖ * ‖a-b‖ := hzN
        _ ≤ (A * L^(-((8*N : ℕ) : ℝ)) * ‖v‖) *
            ((C₂+1) * (L^4)^(2*N) * ‖v‖) :=
          mul_le_mul hFast hw₂Norm (norm_nonneg _) (by positivity)
        _ = (B * ‖v‖)^2 := by
          rw [mul_pow, show B^2 = A*(C₂+1) from Real.sq_sqrt (by positivity)]
          rw [show (A * L^(-((8*N : ℕ) : ℝ)) * ‖v‖) * ((C₂+1) * (L^4)^(2*N) * ‖v‖) =
            A*(C₂+1)*(L^(-((8*N : ℕ) : ℝ)) * (L^4)^(2*N))*‖v‖^2 by ring, hCancel, mul_one]
    have hFree := graphBound_free_rare T (softBand_cap_power hR₀
      (show 1+R ≤ 2*R by linarith) N hv)
    have hSum := graphBound_add_rare (v := w) ⟨z, hz, hzNorm⟩ hFree
    rw [show w + x.F.free T v = u from sub_add_cancel _ _] at hSum
    obtain ⟨a', ha'', ha'N⟩ := hSum
    refine ⟨a', ha'', ha'N.trans ?_⟩
    calc
      _ ≤ (B+2^N) * R^N * ‖v‖ := by
        rw [mul_pow, add_mul, add_mul]
        have hR₁ : 1 ≤ R^N := one_le_pow₀ hR
        have hB : B * ‖v‖ ≤ B * R^N * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.sqrt_nonneg _) hR₁) (norm_nonneg _)
        exact add_le_add hB (le_of_eq (by ring))
      _ ≤ L^(ξ/2) * R^N * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans hAbsorb) (by positivity)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL (show ξ/2 ≤ ξ by linarith))
        (by positivity)) (norm_nonneg _)
  · have hdPay : d ≤ R * L^η := by
      by_cases hD : L^η < d
      · have hr : d * L^(-η) ≤ R := (lt_of_not_ge fun h => hCase ⟨hD,h⟩).le
        calc
          d = (d * L^(-η)) * L^η := by
            rw [mul_assoc, ← Real.rpow_add hL₀, neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
      · exact (le_of_not_gt hD).trans
          (le_mul_of_one_le_left (by positivity) hR)
    let ρ := 2*R*L^(2*η)
    have hLη : 1 ≤ L^(2*η) := Real.one_le_rpow hL (by positivity)
    have hCapρ : 1+R ≤ ρ := (by linarith : 1+R ≤ 2*R).trans
      (le_mul_of_one_le_right (by positivity) hLη)
    have hρ : 1 ≤ ρ := (le_add_of_nonneg_right hR₀).trans hCapρ
    have hρW : d*L^η ≤ ρ := by
      calc
        _ ≤ (R*L^η)*L^η := mul_le_mul_of_nonneg_right hdPay (by positivity)
        _ = R*L^(2*η) := by rw [mul_assoc, two_mul, Real.rpow_add hL₀]
        _ ≤ _ := by dsimp only [ρ]; gcongr; linarith
    have hdρ := (le_mul_of_one_le_right hd (Real.one_le_rpow hL hη.le)).trans hρW
    obtain ⟨z, hz, hzN⟩ := hBall hL₀ T hρ hg (hdPair.trans_le hdρ) hw
      (hwN.trans (Real.sqrt_le_sqrt hρW)) le_rfl (softBand_cap_power hR₀ hCapρ N hv)
    have hρPow : ρ^N = 2^N * R^N * L^(2*η*(N : ℝ)) := by
      dsimp only [ρ]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (L^(2*η)) N,
        ← Real.rpow_mul hL₀.le]
    refine ⟨z, hz, hzN.trans ?_⟩
    calc
      _ = ((C*2^N) * L^(2*η*(N : ℝ))) * (R^N * ‖v‖) := by rw [hρPow]; ring
      _ ≤ (L^(ξ/2) * L^(ξ/2)) * (R^N * ‖v‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_left _ _).trans hAbsorb)
          (Real.rpow_le_rpow_of_exponent_le hL hηN) (by positivity)
          (by positivity)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hL₀, show ξ/2+ξ/2 = ξ by ring]; ring

end QG.Scalar.Dynamics.Radiation
