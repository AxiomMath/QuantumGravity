import QG.Scalar.Dynamics.Radiation.SoftModes.PulseVariationRates
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetFitted
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseVacuumOriented
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumIdentify

/-! The fitted displacement and common variation suffice for the scalar
comparison. The derivative is that of the physical spectral word. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

variable {c : Constants} {x : Realized c} {f : Factors x} {N : ℕ}

private theorem pulseVacuumRemainder_distance (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (Z : Unitary x.H x.H) {T : ℝ} {a : Amp}
    {L b : ℝ} {g : Amp} (F : PulseFrames A T a L b g) (P : Unitary x.H x.H) (W : x.H.E) :
    ‖cis (-F.phase) • W - P (S.displacement g (pulseVacuumRemainder x A S B Z T a F))‖ =
      ‖W - P (innerPulse x A S B Z T a L b S.vac)‖ := by
  rw [pulseVacuumRemainder,LinearIsometryEquiv.apply_symm_apply,map_smul,← smul_sub,
    norm_smul,show ‖cis (-F.phase)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul]

private theorem pulse_variation_restore {H : Hilbert} {a Ω Y u : H.E} {L b J : ℝ}
    (hY : ‖Y-u‖ ≤ L^(-(1/3:ℝ)))
    (ha : ‖a-Ω-b • Y‖ ≤ J*(b^2+L^(-(24:ℝ))+|b| * L^(-(2:ℝ))))
    (hRate : J*(b^2+L^(-(24:ℝ))+|b| * L^(-(2:ℝ))) + |b| * L^(-(1/3:ℝ)) ≤
      L^(1/8:ℝ)*b^2/2 + |b| * L^(-(1/4:ℝ))) :
    ‖a-Ω-b • u‖ ≤ L^(1/8:ℝ)*b^2/2 + |b| * L^(-(1/4:ℝ)) := by
  have h : ‖b • (Y-u)‖ ≤ |b| * L^(-(1/3:ℝ)) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hY (abs_nonneg b)
  rw [show a-Ω-b • u = a-Ω-b • Y+b • (Y-u) by rw [smul_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add ha h).trans hRate)

set_option maxHeartbeats 1700000 in
/-- The eleven-letter expansion at two strengths uses a single
derivative, after removing the nonzero displacement and scalar phase.
The true opening is fixed before selecting the auxiliary samples. -/
theorem scalarPulseComparison_of_coefficient (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (P : WickVertexCubeFamily N) (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (win : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ win) (hd : 25 ≤ win.d)
    (Z : Unitary x.H x.H) (hZ : win.Rotation P R₀ ρ S Z)
    (hBounds : InnerBounds x A S B Z)
    (hC : ∀ B₀, PulseContacts P R₀ ρ win S B₀ → PulseCoefficientLimit e win S B₀ A) :
    ScalarPulseComparison w e S Z := by
  intro T z hz hScalar L b hSmall hs hRange d U u v hv
  let a := amplitude c.hbar z
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have hb := boundedCounts_of_tendsto hs
  obtain ⟨B₀,hB⟩ := pulseContacts_exists P R₀ hρ hρ₀ hρ₁ win S
  obtain ⟨M,F,G,X,W,hSamples,hAux⟩ :=
    pulseSamples_exists P R₀ hρ hρ₀ hρ₁ win S A B T hz hB hSmall.1 hb
  have hG := hSamples.2.1
  obtain ⟨J,hJ,hVar⟩ := pulse_vacuum_variation x A S B hF P R₀ hρ hρ₀ hρ₁
    win hw hd Z hZ hB T hz M hSamples.1 hG
  have hLow := innerPulse_small_vacuum w A S B hx ha T z hz Z hBounds.vacuum hBounds.clock
  have hAll := innerPulse_vacuum w A S B hx ha T z hz Z hBounds.vacuum hBounds.clock
    hSmall.1 (hBounds.wait hz hSmall.1 hb)
  have hID := closingList_idealVacuum_identify ha w A S B hx T z hz hScalar
  refine ⟨_,fun n => cis (-(W n).phase),hSamples.fitted hSmall.1 hb hz (hC B₀ hB),
    fun n => (hSamples.2.2.1 n).2,fun n => Complex.norm_exp_I_mul_ofReal _,?_⟩
  have hL := hSmall.1
  filter_upwards [hL.eventually_ge_atTop 1,hSamples.2.2.2,hL.eventually hAux,
    hL.eventually hVar,hL.eventually (pulse_variation_auxiliary_rates hG hJ),
    hL.eventually (pulse_variation_moderate_rates hJ),hL.eventually hID,hL.eventually hLow,
    hs.eventually_lt_const zero_lt_one,hAll,hRange,hv]
    with n hL₁ ⟨hJet,hTrack⟩ hAux ⟨Y,hY,hVar⟩ ⟨ht,hLt,hGL,hJt⟩ hRate hID hLow hCount
      hAll hRange ⟨hv,hvN,hApprox⟩
  let l := L n
  let t := l^(-(8:ℝ))
  have hl := zero_lt_one.trans_le hL₁
  have hU := innerIdentification_vacuum S hF ha Z hBounds.vacuum hl
  obtain ⟨X₀,W₀,hJet₀,hTrack₀⟩ := hAux ht
  have hNorm : normAmp (dilate l⁻¹ X₀) ≤ l^2*t^2 := by
    have h := hJet₀.firstError
    rw [smul_zero,sub_zero] at h
    rw [normAmp_dilate (inv_pos.mpr hl),pow_two l]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGL hl.le) (sq_nonneg _))
  have hY' : ‖Y - (U n).symm (u n)‖ ≤ l^(-(1/3:ℝ)) := by
    refine hID (U n) hU (v n) Y (pulseVacuumRemainder x A S B Z T a W₀)
      (cis (-W₀.phase)) (dilate l⁻¹ X₀) hv hvN hApprox hY (Complex.norm_exp_I_mul_ofReal _)
      (dilate_valid (inv_pos.mpr hl) hJet₀.valid) hNorm ?_ ((hVar ht W₀ hTrack₀).trans hJt)
    rw [pulseVacuumRemainder_distance]
    exact hLow t hLt
  refine ⟨pulseVacuumRemainder x A S B Z T a (W n),?_,
    pulse_variation_restore hY' (hVar hCount.le (W n) hTrack) (hRate hCount.le hRange)⟩
  have hg : l • toAmp c (pulseEnergy c l (X n)) = dilate l⁻¹ (X n) :=
    (idealCentre_energy c _ hL₁ hJet.valid hJet.support).2.2.1
  rw [hg,pulseVacuumRemainder_distance]
  exact hAll

end QG.Scalar.Dynamics.Radiation
