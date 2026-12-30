import QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunCentre
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetFrames

/-! The symbols, supports and comoving energy estimates on one
and the same trajectory of the two signed impulses. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {N : ℕ}

structure PowerRunTrack (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (M : ℕ → ℝ) (δ : ℝ) (p : ℕ) (F L b K : ℝ) (X : ℕ → Amp) (θ : ℕ → ℝ) : Prop where
  positions : ∀ j ≤ 11, ∃ y, MovingPowerCentre c L M δ y ∧ powerLabel L X j = L • toAmp c y
  colours : ∀ {j i t}, j < 11 → innerPulseColourSlot j = some (i,t) →
    ∃ Z : IdealColourFinitePath (-1/c.hbar) t,
      Z.centre 0 = dilate L (powerLabel L X j) ∧ Z.centre t = dilate L (powerLabel L X (j+1)) ∧
      Z.action 0 = 0 ∧ θ j = -Z.action t ∧
      (∀ s ∈ uIcc 0 t, ∃ y, MovingPowerCentre c L M δ y ∧
        Z.centre s = dilate L (L • toAmp c y)) ∧
      (∀ s ∈ uIcc 0 t, normAmp (Z.centre s) ≤ F*L*|b| ∧
        ∀ k ∉ pulseRegion L p, Z.centre s k = 0) ∧
      ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
        let J := wickVertexDyadic_colourBlockPrefix w.d i n
        let R := pulseContactBlock S B J
        PulseSymbolTest S c R L (Z.centre s) (Z.velocity s) (Z.scalar s) ∧
          (∀ᵐ k ∂volume, k ∉ pulseRegion L p →
            (idealColourVelocity S c R (Z.amplitude s) - Z.velocity s) k = 0) ∧
          pulseQuadraticCost w L (Z.centre s) J ≤ |K| *|b|

private def powerTrackCost (w : SplittingWindows N c) (p : ℕ) (F L : ℝ) :=
  pulsePrefixPrice L p * F * (pulseShellWidth w + pulseWidth L^p)

private theorem powerTrackCost_rate (w : SplittingWindows N c) (p : ℕ) (F : ℝ) :
    subpower atTop id (powerTrackCost w p F) 0 :=
  radialSubpower_mul (radialSubpower_mul (pulsePrefixPrice_subpower _)
    (radialSubpower_const F)) (freePrice_add (radialSubpower_const _) (pulseWidth_pow _))

private theorem powerTrackCost_le (w : SplittingWindows N c)
    {L F b : ℝ} (hL : 1 ≤ L) (hF : 1 ≤ F) {q p : ℕ} (hq : q+1 ≤ p)
    {X : Amp} (hX : normAmp X ≤ F*L*|b|) :
    pulsePrefixPrice L q / L * normAmp X * (pulseShellWidth w + pulseWidth L^(q+1)) ≤
      |powerTrackCost w p F L| * |b| := by
  have hl := zero_lt_one.trans_le hL
  have ht := pulseWidth_one hL
  have hs := pulseShellWidth_one w
  have hX₀ : 0 ≤ normAmp X := Real.sqrt_nonneg _
  have hp := pulsePrefixPrice_one hL p
  have hmp : pulsePrefixPrice L q ≤ pulsePrefixPrice L p := by
    unfold pulsePrefixPrice
    gcongr
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  unfold powerTrackCost
  calc
    _ ≤ pulsePrefixPrice L p/L*(F*L*|b|)*(pulseShellWidth w + pulseWidth L^p) := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1700000 in
/-- The bound covers the continuous signed colour paths and every
discrete position, uniformly over admissible incoming second variations. -/
theorem powerRunTrack_exists {P : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    (hB : PulseContacts P R ρ w S B) (A : Shear c) (T : ℝ) {a : Amp} (ha : Annular a)
    (q d : ℕ) (hd : 64 ≤ d) {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    ∃ (M : ℕ → ℝ) (F : ℝ) (K : ℝ → ℝ), (∀ i, 1 ≤ M i) ∧ 1 ≤ F ∧ subpower atTop id K 0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) →
        ∀ {Y v X θ}, PulsePowerRun w S B A T a L b (G L) q d 11 Y v X θ →
          PowerRunTrack w S B M (8/(d:ℝ)) (q+d*11+1) F L b (K L) X θ := by
  let p := q+d*11+1
  let F := normAmp a+1+1
  have ha₀ : 0 ≤ normAmp a := Real.sqrt_nonneg _
  have hF : 1 ≤ F := by dsimp only [F]; linarith
  obtain ⟨M,hM,hCentre⟩ := powerCentre_region c p d hd hF
  obtain ⟨δ,E,_,_,hBand⟩ := ha.2.2
  refine ⟨M,F,_,hM,hF,powerTrackCost_rate w p F,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),hCentre,pulseWidth_eventually p,
    pulse_subpower_power d (by omega) hG] with L hL₄ hCentre hSize hSmall
  intro b hb Y v X θ h
  have hL : 1 ≤ L := by linarith
  have hl := zero_lt_one.trans_le hL
  have hδ := (powerCentre_exponent hd).1
  have hOne := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hδ.le)
  have hb₁ := (powerCentre_strength hL hb).trans hOne
  have hb₂ : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg b) hb₁ 2
  have hTiny : G L * |b| ≤ 1 := by
    rw [← neg_div] at hOne
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans ((hSmall hb).trans hOne)
  have hDepth {j : ℕ} (hj : j ≤ 11) : q+d*j+1 ≤ p :=
    Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_left d hj) q)
  have hN (j : ℕ) (hj : j ≤ 11) : normAmp (X j) ≤ (normAmp a+1)*L*|b| := by
    obtain ⟨hv,hn,_⟩ := pulseLeading_data T ha.1 hBand j
    apply (h.jet j hj).bound hl.le hTiny
    rw [pulseLab_norm hl hv,mul_comm L]
    exact mul_le_mul_of_nonneg_right hn hl.le
  constructor
  · intro j hj
    have hJ := h.jet j hj
    exact ⟨_,hCentre hb hJ.valid (fun k hk => hJ.support k
      (mt (@pulseRegion_mono L hL _ _ (Nat.le_of_succ_le (hDepth hj)) k) hk))
      ((hN j hj).trans (by unfold F; gcongr; linarith))⟩
  intro j i t hj hs
  obtain ⟨hx,Z,hZ,hY,hθ⟩ := (h.path j hj).colour hs
  have hq := hDepth (show j+1 ≤ 11 from hj)
  have hS (s : ℝ) (ht : s ∈ uIcc 0 t) (k : Space3) (hk : k ∉ pulseRegion L p) :
      Z.centre s k = 0 :=
    (hZ.support s ht k (mt (@pulseRegion_mono L hL _ _ (Nat.le_of_succ_le hq) k) hk)).1
  have hN' (s : ℝ) (ht : s ∈ uIcc 0 t) : normAmp (Z.centre s) ≤ F*L*|b| := by
    have he := normAmp_add_bound (amplitude_sub (Z.amplitude s) hx) hx
    rw [sub_add_cancel] at he
    have hChange := mul_le_of_le_one_left (show 0 ≤ L*|b| by positivity) hTiny
    rw [show G L*|b| *(L*|b|) = G L*L*b^2 by rw [← sq_abs b]; ring] at hChange
    refine he.trans ((add_le_add ((hZ.change s ht).trans hChange) (hN j hj.le)).trans_eq ?_)
    unfold F
    ring
  refine ⟨Z,hZ.entry.trans (dilate_inverse hl _).symm,hY.symm.trans (dilate_inverse hl _).symm,
    hZ.initial,hθ,?_,fun s ht => ⟨hN' s ht,hS s ht⟩,?_⟩
  · intro s ht
    obtain ⟨hy,he⟩ := hCentre hb (Z.amplitude s) (hS s ht) (hN' s ht)
    exact ⟨_,hy,by rw [← he,dilate_inverse hl]⟩
  filter_upwards [hZ.test hρ₀ hρ₁ hB hL₄ hb₂ (pulseRegion_size_mono hL hq hSize)]
    with n hn
  intro s ht
  obtain ⟨hTest,_,hSupp,hPrice⟩ := hn s ht
  refine ⟨hTest,?_,hPrice.trans (powerTrackCost_le w hL hF hq (hN' s ht))⟩
  filter_upwards [hSupp] with k hk hk'
  exact hk (mt (@pulseRegion_mono L hL _ _ hq k) hk')

end QG.Scalar.Dynamics.Radiation
