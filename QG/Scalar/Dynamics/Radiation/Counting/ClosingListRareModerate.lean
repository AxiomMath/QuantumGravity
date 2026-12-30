import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareSpectralCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

/-! The positive-slack carry on the moderate rare scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields Canonical
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
open private spectralCoordinates graphBound_add_rare graphBound_smul_rare graphBound_radius_rare normalizedLeading_bounded
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private closingList_homogeneous_of_fixed from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareSpectralCarry

variable {c : Constants} {x : Realized c}

private theorem closingList_scaledOp_apply (U : Unitary x.H x.H) (L : ℝ) (v : x.H.E) :
    comoving x L (unitaryOp U) v = (x.F.scaling L).symm (U (x.F.scaling L v)) := rfl

private theorem closingList_carryColumn_assigned (w : Field x) (d : History)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle v = v ∧ f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial r)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm r)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hLow : ClosingListLowPrices x.F.energy
      (fun n => comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))) L)
    (hGlobal : ClosingListGlobalPrices x.F.energy
      (fun n => comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))))
    {M : ℝ} (hM : 0 ≤ M) {v : ℕ → x.H.E}
    (hv : ClosingListCarryColumn x.F.energy L M v) :
    ClosingListCarryColumn x.F.energy L M (fun n => closingSpectralRun w d (L n) (b n) (v n)) := by
  have hE := (freeOrbit x.F c.quantum).positive
  have hP := hFactors f.particle (by simp)
  have hR := hFactors f.radial (by simp)
  obtain ⟨hPlo, hPglob⟩ := closingList_scaledFactor_prices S hF f.particle ha
    (closingList_homogeneous_of_fixed f.particle (fun u hu => (hParticle u hu).1)) hP.1 hL
  obtain ⟨hPilo, hPiglob⟩ := closingList_scaledFactor_prices S hF f.particle.symm ha
    (closingList_homogeneous_of_fixed f.particle.symm (fun u hu => (hParticle u hu).2)) hP.2 hL
  obtain ⟨hRlo, hRglob⟩ := closingList_scaledFactor_prices S hF f.radial hr hRadial hR.1 hL
  obtain ⟨hRilo, hRiglob⟩ := closingList_scaledFactor_prices S hF f.radial.symm hr hRadialInv hR.2 hL
  have h₁ := closingList_carryColumn_map x.F.energy hE hL hM hv hRilo hRiglob
  have h₂ := closingList_carryColumn_map x.F.energy hE hL hM h₁ hPlo hPglob
  have h₃ := closingList_carryColumn_map x.F.energy hE hL hM h₂ hLow hGlobal
  have h₄ := closingList_carryColumn_map x.F.energy hE hL hM h₃ hPilo hPiglob
  have h₅ := closingList_carryColumn_map x.F.energy hE hL hM h₄ hRlo hRglob
  convert h₅ using 1
  funext n
  rw [closingSpectralRun_apply]
  simp only [closingList_scaledOp_apply, spectralCoordinates, hAssigned.1,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

private theorem closingList_vacuum_carryColumn (L : ℕ → ℝ) :
    ClosingListCarryColumn x.F.energy L 0 (fun _ => x.F.o) := by
  have hz (p : ℝ) : Graph (x.F.energy.power p) x.F.o x.F.o := by
    rw [← x.Q.vacuum]
    exact vacuum_power x p
  constructor
  · intro p hp
    exact ⟨‖x.F.o‖, Eventually.of_forall fun _ => ⟨_, hz p, le_rfl⟩⟩
  · intro p hp
    exact ⟨‖x.F.o‖, Eventually.of_forall fun _ => ⟨_, hz p, by rw [Real.rpow_zero, mul_one]⟩⟩

private theorem closingList_carryColumn_of_expansion (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L b : ℕ → ℝ} (hsmall : SmallSignal L b)
    {M : ℝ} (hScale : ∀ᶠ n in atTop, (L n)^(-M) ≤ closingRareScale L b n)
    {d : History} (hd : closing c d) {r : Amp} (hr : Canonical.ReturnWave B d r)
    {q : ℕ → ℂ} {v u : x.H.E} (hCols : ClosingListRareColumns S d r v u)
    (hExp : ClosingListRareExpansion w d L b q v u)
    (hExit : ClosingListCarryColumn x.F.energy L 0
      (fun n => closingSpectralRun w d (L n) (b n) x.F.o)) :
    ClosingListCarryColumn x.F.energy L M (closingRareDifference w d L b q) := by
  constructor
  · intro p hp
    obtain ⟨C, hC⟩ := normalizedLeading_bounded S hF hd hr hCols hsmall hp
    refine ⟨1+C, ?_⟩
    filter_upwards [hC, hExp.remainder p hp 1 one_pos] with n hn hR
    simpa only [sub_add_cancel] using graphBound_add_rare (x := x) hR hn
  · intro p hp
    obtain ⟨C, hC⟩ := hExit.high p hp
    refine ⟨C + ‖x.F.o‖, ?_⟩
    filter_upwards [hC, hScale, hsmall.1.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hScale hL
    rw [Real.rpow_zero, mul_one] at hn
    have hv : x.F.energy.graphBound p x.F.o ‖x.F.o‖ := by
      refine ⟨x.F.o, ?_, le_rfl⟩
      rw [← x.Q.vacuum]
      exact vacuum_power x p
    have hq := graphBound_smul_rare (x := x) (q n) hn
    rw [hExp.unit_phase n, one_mul] at hq
    have hv' := graphBound_smul_rare (x := x) (-1) hv
    rw [norm_neg, norm_one, one_mul, neg_one_smul] at hv'
    have hC₀ : 0 ≤ C := by obtain ⟨y, _, hy⟩ := hn; exact (norm_nonneg y).trans hy
    have hDiff := graphBound_add_rare (x := x) hq hv'
    rw [← sub_eq_add_neg] at hDiff
    have hb₀ : 0 < closingRareScale L b n := (Real.rpow_pos_of_pos hL _).trans_le hScale
    have hInv : ‖((closingRareScale L b n : ℂ)⁻¹)‖ ≤ (L n)^M := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb₀]
      calc
        _ ≤ ((L n)^(-M))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hL _) hScale
        _ = (L n)^M := by rw [← Real.rpow_neg hL.le, neg_neg]
    apply graphBound_radius_rare (graphBound_smul_rare (x := x) _ hDiff)
    rw [mul_comm (C + ‖x.F.o‖)]
    exact mul_le_mul_of_nonneg_right hInv (add_nonneg hC₀ (norm_nonneg _))

/-- On the moderate scale the tested carry follows by transporting the
moderate column first through inverse spectral coordinates, then the physical
suffix, then forward spectral coordinates. The same price bounds the pulse exit
on vacuum, which supplies all polynomial upper graph bounds after normalization. -/
theorem closingList_rareSuffixCarry_moderate (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle v = v ∧ f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial r)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) {M : ℝ} (hM : 0 ≤ M)
    (hScale : ∀ᶠ n in atTop, (L n)^(-M) ≤ closingRareScale L b n)
    (hPrices : ∀ (d : History), closing c d → scalarList c d →
      let U := fun n => comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))
      ClosingListLowPrices x.F.energy U L ∧ ClosingListGlobalPrices x.F.energy U) :
    ClosingListRareSuffixCarry w B S L b := by
  intro d hd hs T z hz hzS r₀ v u q hr₀ hCols hExp p hp
  let e := closingPulse c T z hz
  have he := closingPulse_closing c T z hz
  have heS := closingPulse_scalarList c T z hz hzS
  have hCarry (d : History) (hd : closing c d) (hs : scalarList c d) {m : ℝ} (hm : 0 ≤ m)
      {v : ℕ → x.H.E} (hv : ClosingListCarryColumn x.F.energy L m v) :
      ClosingListCarryColumn x.F.energy L m (fun n => closingSpectralRun w d (L n) (b n) (v n)) :=
    closingList_carryColumn_assigned w d S hF hAssigned hFactors ha hr hParticle hRadial hRadialInv
      hsmall.1 (hPrices d hd hs).1 (hPrices d hd hs).2 hm hv
  have hPulse := hCarry e he heS le_rfl (closingList_vacuum_carryColumn (x := x) L)
  have hDiff := closingList_carryColumn_of_expansion w B S hF hsmall hScale he hr₀ hCols hExp hPulse
  exact (hCarry d hd hs hM hDiff).low p hp

end QG.Scalar.Dynamics.Radiation
