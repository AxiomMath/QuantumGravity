import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLettersImpulse
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingInstalled

/-! Transport of the signed installed colours and impulses along sampled pulse frames. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private innerPulseComoving innerPulseComoving_apply
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
open private innerPulseColour_letter innerPulseColour_time
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private innerPulse_cases from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ} {L b : ℕ → ℝ}

private theorem pulseMovingLetter_undilate (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {l : ℝ} (hl : 0 < l) (U : Unitary x.H x.H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (v : x.H.E) :
    (S.scaling l).symm (pulseMovingLetter S U (dilate l f) (dilate l g) (S.scaling l v)) =
      pulseMovingLetter S (innerPulseComoving x l U) f g v := by
  have hScale : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hComm : (S.displacement g).trans (S.scaling l) =
      (S.scaling l).trans (S.displacement (dilate l g)) := by
    ext w
    exact S.scaling_displacement hl hg w
  have hBack (w : x.H.E) :
      (S.scaling l).symm ((S.displacement (dilate l g)).symm w) =
        (S.displacement g).symm ((S.scaling l).symm w) := by
    simpa only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply] using
      (congrArg (fun D : Unitary x.H x.H => D.symm w) hComm).symm
  simp only [pulseMovingLetter, LinearIsometryEquiv.trans_apply, hBack, innerPulseComoving_apply,
    hScale, S.scaling_displacement hl hf]

set_option maxHeartbeats 1400000 in
/-- The same installed colours serve all graph orders and both signed
appearances of each colour. The fitted endpoints also give the two impulse prices. -/
theorem pulseTransport_sample_letters (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (Z : Unitary x.H x.H) (hZ : w.Rotation P R₀ ρ S Z)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (T : ℝ) {a : Amp} (ha : Annular a)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀)
    {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ} {X : ℕ → Amp}
    (W : ∀ n, PulseFrames A T a (L n) (b n) (dilate (L n)⁻¹ (X n)))
    (h : PulseSamples w S B₀ M F G X W) :
    ∃ V : Fin 2 → ℝ → Unitary x.H x.H,
      Z = (V 0 1).trans (V 1 1) ∧
      ∀ j < 11, j ≠ 5 →
        PulseTransport x L (fun n => pulseMovingLetter S (innerPulseLetter x A S B V T a (L n) (b n) j)
          ((W n).labels j) ((W n).labels (j+1))) := by
  obtain ⟨U, V₀, V, hRows, hWindow, hColour, hProduct⟩ := hZ
  refine ⟨V, hProduct, ?_⟩
  intro j hj hj5
  rcases innerPulse_cases hj with hImp | hWait | ⟨i, t, hSlot⟩
  · exact pulseTransport_impulse A S B hF V T ha hL hb W hImp
  · exact (hj5 hWait).elim
  intro m hm ξ hξ
  obtain ⟨D, hD⟩ := hb
  obtain ⟨K, hK, hInstalled⟩ :=
    idealColourFinite_moving_installed_graph x S P R₀ hρ hρ₀ hρ₁ w hw hd
      U V₀ V hRows hWindow hColour hB M pulseExtent m hm h.1 (le_max_left 1 D)
  have hInv (i : Fin 2) : (V i 1).symm = V i (-1) :=
    splitting_timeOne_inverse P R₀ hρ hρ₀ hρ₁ w hd S i (U i) (V₀ i) (V i)
      (hRows i) (hWindow i) (hColour i)
  have hCost := ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop (2*K)
  refine ⟨2000*m, by omega, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually hInstalled, h.2.2.2, hCost]
    with n hn hRun hTrack hCost
  intro R hR hRange v B₁ hNorm hv
  have hLp := zero_lt_one.trans_le hn
  obtain ⟨Y, hIn, hOut, _, _, hY⟩ := hTrack.2.colours hj hSlot
  have hTest : ∀ᶠ q : ℕ in atTop, ∀ s ∈ uIcc 0 t,
      let J := wickVertexDyadic_colourBlockPrefix w.d i q
      let Z := pulseContactBlock S B₀ J
      PulseSymbolTest S c Z (L n) (Y.centre s) (Y.velocity s) (Y.scalar s) ∧
        (∀ᵐ k ∂volume, k ∉ pulseRegion (L n) pulseExtent →
          (idealColourVelocity S c Z (Y.amplitude s) - Y.velocity s) k = 0) :=
    hY.test.mono fun _ hZ s hs => ⟨(hZ s hs).1, (hZ s hs).2.1⟩
  have hRange' : R ≤ (L n)^(901/1000 : ℝ) :=
    hRange.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hNorm' : ‖S.scaling (L n) v‖ ≤ 2*B₁ := by
    rw [LinearIsometryEquiv.norm_map]
    linarith [(norm_nonneg v).trans hNorm]
  have hAll (p : ℕ) (hp : p ≤ 2000*m) :
      (S.fock (L n*c.hbar)).energy.graphBound p (S.scaling (L n) v) (2*B₁*R^p) := by
    have hLow := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive hR hNorm hv
      (p := (p : ℝ)) (Nat.cast_nonneg p) (by exact_mod_cast hp)
    rw [hF, Real.rpow_natCast] at hLow
    obtain ⟨z, hz, hzN⟩ := hLow
    refine ⟨S.scaling (L n) z, ?_, by simpa only [LinearIsometryEquiv.norm_map] using hzN⟩
    apply (rareReturn_ordered_scaledGraph S c hLp p _ _).mpr
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hz
  have hLab := hRun i (innerPulseColour_time hj hSlot).le
    (show L n * (b n)^2 ≤ max 1 D from (hD n).trans (le_max_right _ _))
    Y hY.centre hY.support hTest hR hRange' hNorm' hAll
  have hComov := rareReturn_ordered_scaledPrice S c hLp hLab
  change (S.fock c.hbar).energy.graphBound m
    ((S.scaling (L n)).symm (pulseMovingLetter S (V i t) (Y.centre 0) (Y.centre t)
      (S.scaling (L n) v))) _ at hComov
  rw [hIn, hOut, pulseMovingLetter_undilate S hF hLp (V i t) ((W n).valid j hj.le)
    ((W n).valid (j+1) (by omega)) v, ← innerPulseColour_letter A S B V hInv T a (L n) (b n) hj hSlot]
    at hComov
  rw [hF]
  obtain ⟨z, hz, hzN⟩ := hComov
  refine ⟨z, hz, hzN.trans ?_⟩
  calc
    K * (2*B₁) * R^m = (2*K) * (B₁*R^m) := by ring
    _ ≤ (L n)^ξ * (B₁*R^m) := mul_le_mul_of_nonneg_right hCost
      (mul_nonneg ((norm_nonneg v).trans hNorm) (pow_nonneg (zero_le_one.trans hR) _))
    _ = (L n)^ξ * B₁ * R^m := by ring

end QG.Scalar.Dynamics.Radiation
