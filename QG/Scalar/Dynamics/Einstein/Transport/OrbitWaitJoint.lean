import QG.Scalar.Dynamics.Einstein.Fluctuations.JointFree
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount

/-! Joint propagation for soft waits at a sequence of signed dates. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open private broadWait_column_marginals broadWait_displacement_number broadWait_number_scaling
  broadWait_weyl_cost broadWait_weyl_cost_pos broadWait_radial_number broadWait_number_subpower
  from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {S : Sectors x.H} {L : ℕ → ℝ}

private theorem orbit_wait_comoving_number (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) (T : ℕ → ℝ)
    {a g : ℕ → Amp} (ha : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = freeFlight (T n) (a n))
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hEnergy : ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
      x.F.energy.graphBound m (pulseLabFrame x S (L n) (a n) (v n))
        ((L n)^ξ * (1 + normAmp (a n))^p))
    (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n * T n))).trans
      (pulseLabFrame x S (L n) (g n)).symm
    ∃ C > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
      x.F.number.graphBound m (U n (v n)) (C * (L n)^ξ * (1 + normAmp (a n))^p) := by
  intro U
  obtain ⟨j, D, hD, hWait⟩ := broadWait_radial_number S hF hOrder (m+1)
  obtain ⟨p, hEnergy⟩ := hEnergy j ξ hξ
  let k := max (2*j) p
  let C := 1 + broadWait_weyl_cost j
  have hCj := broadWait_weyl_cost_pos j
  have hCm := broadWait_weyl_cost_pos m
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨broadWait_weyl_cost m * (D * C), by positivity, k + 2*m, ?_⟩
  filter_upwards [ha, hg, hL.eventually_gt_atTop 0, hEnergy,
    broadWait_column_marginals S hF hL hv (j+1) hξ]
    with n ha hg hl hE hGraphs
  let R := 1 + normAmp (a n)
  have hR : 1 ≤ R := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hD_eq (a : Amp) : x.F.D a = S.displacement a := by rw [hF]; rfl
  let w := pulseLabFrame x S (L n) (a n) (v n)
  let B := C * (L n)^ξ * R^k
  have hDisp := broadWait_displacement_number j ha hGraphs.1
  have hN : x.F.number.graphBound j w B := by
    apply (transportBound (broadWait_number_scaling (x := x) hl) j _ B).mp
    rw [← hD_eq]
    apply graphBound_mono_carry _ hDisp
    dsimp only [B, R]
    calc
      _ = broadWait_weyl_cost j * (L n)^ξ * (1 + normAmp (a n))^(2*j) := by ring
      _ ≤ C * (L n)^ξ * (1 + normAmp (a n))^k :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (by positivity)) (pow_le_pow_right₀ hR (le_max_left _ _)) (by positivity) (by positivity)
  have hE' : x.F.energy.graphBound j w B := by
    apply graphBound_mono_carry _ hE
    dsimp only [B, R]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hCj.le))
      (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity) (by positivity)
  let z := pulseRadialWait f (L n * T n) w
  have hZ : x.F.number.graphBound (m+1 : ℕ) z (D * B) := hWait (L n * T n) hN hE'
  have hScale := (transportBound (transportSymm (broadWait_number_scaling (x := x) hl))
    (m+1 : ℕ) z (D * B)).mp hZ
  have hg' : Amplitude (g n) := hg.symm ▸ freeFlight_valid (T n) ha
  have hNorm : normAmp (-(g n)) = normAmp (a n) := by
    rw [← neg_one_smul ℂ, normAmp_smul_eq hg', norm_neg, norm_one, one_mul, hg, normAmp_flight]
  have hOut := broadWait_displacement_number m (amplitude_neg hg') hScale
  rw [hNorm, hD_eq] at hOut
  change x.F.number.graphBound m ((S.displacement (g n)).symm ((x.F.scaling (L n)).symm z)) _
  rw [S.displacement_symm hg']
  apply graphBound_mono_carry _ hOut
  dsimp only [B, R]
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Soft waits at arbitrary signed dates preserve joint columns when the free
comparison is rapid on the large-displacement range. The laboratory energy
cost may grow by a fixed power of the displacement at each graph order. -/
theorem orbit_wait_joint (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) (T : ℕ → ℝ)
    {a g : ℕ → Amp} (ha : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = freeFlight (T n) (a n))
    (hPoly : ∀ᶠ n in atTop, normAmp (a n) ≤ (L n)^2)
    (hEnergy : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∃ p : ℕ, ∀ᶠ n in atTop,
        x.F.energy.graphBound m (pulseLabFrame x S (L n) (a n) (v n))
          ((L n)^ξ * (1 + normAmp (a n))^p)) :
    let E := S.jointEnergy c.hbar 1
    let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n * T n))).trans
      (pulseLabFrame x S (L n) (g n)).symm
    let V := fun n => translations x.F.charge c.hbar (-(T n), 0)
    PulseTransport x L U →
    (∀ v, JointColumn E L v → ∀ ξ > (0 : ℝ), ∀ k : ℕ, ∀ᶠ n in atTop,
      (L n)^ξ ≤ normAmp (a n) → ‖U n (v n) - V n (v n)‖ ≤ (L n)^(-(k : ℝ))) →
    ∀ v, JointColumn E L v → JointColumn E L (fun n => U n (v n)) := by
  intro E U V hTrans hLarge v hv
  have hRef : JointColumn E L (fun n => V n (v n)) := by
    simpa only [V, translations_time] using
      (show JointColumn E L (fun n => x.F.free (T n) (v n)) from hv.responseFree hF T)
  have hCost := orbit_wait_comoving_number S hF hL hOrder T ha hg hv (hEnergy v hv)
  have hN := broadWait_number_subpower hL hPoly hCost
    (fun m ξ hξ => (broadWait_column_marginals S hF hL hRef m hξ).mono fun _ h => h.1)
    (hLarge v hv)
  intro m ξ hξ
  obtain ⟨j, _, hTrans⟩ := hTrans (m+1) (by omega) (ξ/2) (half_pos hξ)
  refine ⟨2^m * 2, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hTrans, hN m ξ hξ,
    broadWait_column_marginals S hF hL hv 0 (half_pos hξ),
    broadWait_column_marginals S hF hL hv j (half_pos hξ)]
    with n hn hTrans hN h0 hJ
  have hNorm : ‖v n‖ ≤ (L n)^(ξ/2) :=
    graphBound_to_norm_rare (by simpa only [Nat.cast_zero] using h0.2)
  have hTop : x.F.energy.graphBound j (v n) ((L n)^(ξ/2) * (1:ℝ)^j) := by
    simpa only [one_pow, mul_one] using hJ.2
  obtain ⟨e, he, heN⟩ := hTrans le_rfl (Real.one_le_rpow hn (by norm_num)) hNorm hTop
  obtain ⟨w, hw, hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (by push_cast; linarith : (m:ℝ) ≤ (m+1:ℕ)) he
  have hwPrice : ‖w‖ ≤ (L n)^ξ := hwN.trans (heN.trans_eq (by
    rw [one_pow, mul_one, ← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]))
  obtain ⟨z, hz, hzN⟩ := hN
  rw [hF] at hw hz
  refine graphBound_mono_carry _ (rareReturn_incident_joint_of_marginal_graphs S c.quantum m hw hz) ?_
  rw [mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hwPrice hzN) (by positivity)

end QG.Scalar.Dynamics.Einstein
