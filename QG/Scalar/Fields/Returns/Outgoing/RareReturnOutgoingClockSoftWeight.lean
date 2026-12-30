import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCompensated
import QG.Scalar.Fields.Returns.Sharp.SharpReturnModeSupport

/-! A marked energy gain on the arbitrary-count dressed clock input. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Boson QG.Spectral
open private closing_nonlinear_lab_inputs
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private energy_bounded_wave from QG.Boson.JointFlight
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private configuration_support from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private closing_soft_weight from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerCompensated

variable {c : Constants} {x : Realized c}

/-- The exact first-kick centre, including the ordinary drift, has only
laboratory momenta of size at most `2*M/L`. -/
theorem rareReturn_outgoing_first_kick_centre_support (A : Shear c)
    {f : Amp} (hf : Amplitude f) {δ M L : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hL : 0 < L) (hfSupp : ∀ k, ‖k‖ ∉ Icc δ M → f k = 0) (b : ℝ) :
    Amplitude (rareReturnOutgoingFirstKickCentre A f L b) ∧
      (∀ᵐ k ∂volume, 2*M/L < ‖k‖ → rareReturnOutgoingFirstKickCentre A f L b k = 0) := by
  let g := L • dilate L f
  let a := (L*b) • dilate L f
  let d := (A.form (shift a)).drift (-1/c.hbar)
  have ha : Amplitude a := line_valid (dilate_valid hL hf) _
  obtain ⟨_, _, hgBand, _, _, _⟩ := closing_nonlinear_lab_inputs hf hfSupp 0 hL
  have hLabel : a = (b : ℂ) • g := by
    change ((↑(L*b) : ℂ) • dilate L f) = (b : ℂ) • ((L : ℂ) • dilate L f)
    rw [Complex.ofReal_mul, smul_smul, mul_comm (L : ℂ) (b : ℂ)]
  have haBand (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : a k = 0 := by
    rw [hLabel]
    simp only [Pi.smul_apply, show g k = 0 from hgBand k hk, smul_zero]
  obtain ⟨_, _, hDrift⟩ := rareReturn_closing_two_annular_drift_bound A hδ hM
  have hd := configuration_support (hDrift hL (shift a) (-1/c.hbar) (shift_support ha haBand)).2
  refine ⟨amplitude_add ha (config_valid d), ?_⟩
  filter_upwards [hd] with k hk hLarge
  have haZero : a k = 0 := haBand k fun h =>
    (not_lt_of_ge (h.2.trans (div_le_div_of_nonneg_right (by linarith) hL.le))) hLarge
  have hdZero : configuration d k = 0 := hk fun h => (not_lt_of_ge h.2) hLarge
  change a k + configuration d k = 0
  rw [haZero, hdZero, zero_add]

/-- The dressed cap has an exact one-leg ceiling on its entire signed
free orbit. The statement imposes no restriction on the number of legs. -/
theorem rareReturn_outgoing_capped_first_kick_soft (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Amplitude f) {δ M L K : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L) (hK : c.hbar*(2*M) ≤ K)
    (hfSupp : ∀ k, ‖k‖ ∉ Icc δ M → f k = 0) (b t : ℝ)
    {w : x.H.E} (hw : x.F.energy.P (Iic K) w = w) :
    let u := rareReturnOutgoingFirstKickFrame A S f L b w
    ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, K/L < c.hbar*‖k i‖) →
      S.wave n (x.F.free t u) k = 0 := by
  let a := rareReturnOutgoingFirstKickCentre A f L b
  let V := x.F.scaling L
  let v := V w
  let U := {k : Space3 | c.hbar*‖k‖ ≤ K/L}
  have hU : MeasurableSet U := measurableSet_le
    (measurable_const.mul continuous_norm.measurable) measurable_const
  obtain ⟨ha, haSupp⟩ := rareReturn_outgoing_first_kick_centre_support A hf hδ hM hL hfSupp b
  have hLabel : ∀ᵐ k ∂volume, ∀ i, a k i ≠ 0 → k ∈ if i = sc then U else U := by
    filter_upwards [haSupp] with k hk i hi
    have hSmall : ‖k‖ ≤ 2*M/L := le_of_not_gt fun h => hi (congrFun (hk h) i)
    simp only [ite_self]
    change c.hbar*‖k‖ ≤ K/L
    calc
      _ ≤ c.hbar*(2*M/L) := mul_le_mul_of_nonneg_left hSmall c.quantum.le
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK hL.le
  have hCap : (S.fock c.hbar).energy.P (Iic (K/L)) v = v := by
    have h := rareReturn_reached_comoving_cap S hF hL K v
    change V (x.F.energy.P (Iic K) (V.symm (V w))) = x.F.energy.P (Iic (K/L)) (V w) at h
    rw [V.symm_apply_apply, hw, hF] at h
    exact h.symm
  have hv (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      ∀ j, k j ∈ if σ j = sc then U else U := by
    have hProj := energy_bounded_wave S (h := c.hbar) (indBB (measurableSet_Iic (a := K/L))) n v
    have h := (boundedInd (S.fock c.hbar).energy (measurableSet_Iic (a := K/L)))
    rw [h, hCap] at hProj
    filter_upwards [hProj] with k hk σ hne j
    simp only [ite_self]
    change c.hbar*‖k j‖ ≤ K/L
    have hTotal : (freeTotal c.hbar k).1 ≤ K/L := by
      by_contra! hx'
      have hOutside : (freeTotal c.hbar k).1 ∉ Iic (K/L) := not_le.mpr hx'
      have hZero : S.wave n v k = 0 := by
        simpa only [ind, indicator_of_notMem hOutside, zero_smul] using hk
      exact hne (congrFun hZero σ)
    rw [freeTotal_time] at hTotal
    exact (Finset.single_le_sum (fun i _ => show 0 ≤ c.hbar*‖k i‖ by positivity [c.quantum])
      (Finset.mem_univ j)).trans hTotal
  have hDisp := sharpReturn_displacement_preserves_modes S hU hU ha hLabel hv
  intro u n
  have hFree := energy_bounded_wave S (h := c.hbar) (forwardBB c.hbar t) n (S.displacement a v)
  rw [hF]
  filter_upwards [hDisp n, hFree] with k hk hFwave hBad
  obtain ⟨j, hj⟩ := hBad
  have hZero : S.wave n (S.displacement a v) k = 0 := by
    funext σ
    by_contra hne
    have hj' := hk σ hne j
    simp only [ite_self] at hj'
    exact (not_le_of_gt hj) hj'
  change S.wave n ((S.fock c.hbar).energy.bounded (forward c.hbar t) (S.displacement a v)) k = 0
  rw [hFwave, hZero, smul_zero]

/-- If the reached vector retains its one-leg ceiling, the marked
generator multiplier has the lower gain at every real nonnegative
energy order. Large total energy and arbitrarily many spectators are
allowed. -/
theorem rareReturn_outgoing_clock_soft_weight {H : Hilbert} (S : Sectors H)
    {h B p : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hp : 0 ≤ p) (j : ℕ)
    (hj : p ≤ j) {u : H.E}
    (hSupport : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < h*‖k i‖) → S.wave n u k = 0) :
    ∃ z, Graph (((markedEnergyOccupation h).spectral S).mult
      (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) u z ∧ ‖z‖ ≤ B^p*‖u‖ := by
  obtain ⟨z, hz, hzn⟩ := closing_soft_weight S hh hB hp j 0 (by simpa only [Nat.cast_zero, add_zero] using hj)
    hSupport
  refine ⟨z, hz, ?_⟩
  have hSym : closingInverseNumberSymbol 0 = (1 : ℝ → ℂ) := by
    funext q
    simp [closingInverseNumberSymbol]
  simpa only [closingInverseNumber, hSym, boundedOne] using hzn

end QG.Scalar.Fields
