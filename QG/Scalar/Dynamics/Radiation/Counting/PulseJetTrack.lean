import QG.Scalar.Dynamics.Radiation.Counting.PulseJetFrames

/-! Common age and support bounds at every point of the signed path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

variable {c : Constants} {H : Hilbert} {N : ℕ} {L b F : ℝ}

private theorem pulseExtent_bound {j : ℕ} (hj : j ≤ 11) : pulseDepth j+1 ≤ pulseExtent := by
  unfold pulseExtent pulseDepth
  omega

private def pulseTrackCost (w : SplittingWindows N c) (F L : ℝ) :=
  pulsePrefixPrice L pulseExtent * F * (pulseShellWidth w + pulseWidth L^pulseExtent)

private theorem pulseTrackCost_rate (w : SplittingWindows N c) (F : ℝ) :
    subpower atTop id (pulseTrackCost w F) 0 :=
  radialSubpower_mul (radialSubpower_mul (pulsePrefixPrice_subpower _)
    (radialSubpower_const F)) (freePrice_add (radialSubpower_const _) (pulseWidth_pow _))

private theorem pulseTrackCost_le (w : SplittingWindows N c)
    (hL : 1 ≤ L) (hF : 1 ≤ F) {q : ℕ} (hq : q+1 ≤ pulseExtent)
    {X : Amp} (hX : normAmp X ≤ F*L*|b|) :
    pulsePrefixPrice L q / L * normAmp X * (pulseShellWidth w + pulseWidth L^(q+1)) ≤
      pulseTrackCost w F L * |b| := by
  have hl := zero_lt_one.trans_le hL
  have ht := pulseWidth_one hL
  have hs := pulseShellWidth_one w
  have hX₀ : 0 ≤ normAmp X := Real.sqrt_nonneg _
  have hp := pulsePrefixPrice_one hL pulseExtent
  have hmp : pulsePrefixPrice L q ≤ pulsePrefixPrice L pulseExtent := by
    unfold pulsePrefixPrice
    gcongr
    omega
  unfold pulseTrackCost
  calc
    _ ≤ pulsePrefixPrice L pulseExtent/L*(F*L*|b|)*(pulseShellWidth w + pulseWidth L^pulseExtent) := by
      gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1600000 in
/-- The same frames and leading term work on the vacuum and on each
incident band. This statement is uniform before choosing a strength. -/
theorem pulseTrack_exists (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (A : Shear c) (B₀ : WhiteBasis)
    (T : ℝ) {a : Amp} (ha : Annular a) {D : ℝ} (hD : 1 ≤ D) :
    ∃ (M : ℕ → ℝ) (F : ℝ) (G : ℝ → ℝ), 1 ≤ F ∧ subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ G L ∧ ∀ {B}, PulseContacts P R ρ w S B →
        ∀ {b : ℝ}, L*b^2 ≤ D → ∃ (X : Amp) (P₀ : PulseFrames A T a L b (dilate L⁻¹ X)),
          PulseJet L b (G L) (pulseDepth 11) 0 (pulseSecond w S B A T a L 11) X ∧
          PulseTrack w S B M F (G L) P₀ := by
  obtain ⟨δ,E,hδ,hE,hBand⟩ := ha.2.2
  have hd := zero_le_one.trans hD
  obtain ⟨G,hG,hRun⟩ := pulseRun_exists P R hρ hρ₀ hρ₁ w S A B₀ T ha hd 11 le_rfl
  let F := normAmp a+1
  have hF : 1 ≤ F := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hF' : normAmp a ≤ F := le_add_of_nonneg_right zero_le_one
  have hF₁ : 1 ≤ F+1 := le_add_of_nonneg_left (zero_le_one.trans hF)
  have hg := radialSubpower_mul (radialSubpower_const 2) hG
  obtain ⟨M,hM⟩ := idealCentre_pulse c pulseExtent hg hF hD hδ hE.le
  let H₀ (L : ℝ) := 2*G L + pulseTrackCost w (F+1) L
  refine ⟨M,F+1,H₀,hF₁,freePrice_add hg (pulseTrackCost_rate w (F+1)),?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop D,hRun,hM,
    pulseWidth_eventually pulseExtent,pulseRegion_fixed (M := E) hδ,
    pulse_subpower_bounded hg hd] with L hL₄ hLD hRun hM hSize hFixed hSmall
  obtain ⟨hL,hCentre⟩ := hM
  obtain ⟨hG₁,hRun⟩ := hRun
  have hl := zero_lt_one.trans_le hL
  have hCost : 0 ≤ pulseTrackCost w (F+1) L := by
    unfold pulseTrackCost
    positivity [pulsePrefixPrice_one hL pulseExtent,pulseShellWidth_one w,pulseWidth_one hL]
  have hG₂ : 2*G L ≤ H₀ L := le_add_of_nonneg_right hCost
  have hG₃ : G L ≤ 2*G L := by linarith
  refine ⟨hG₁.trans (hG₃.trans hG₂),?_⟩
  intro B hB b hb
  obtain ⟨X,θ,h⟩ := hRun hB hb
  have hB₁ : b^2 ≤ 1 := by
    exact le_of_mul_le_mul_left ((hb.trans hLD).trans_eq (mul_one L).symm) hl
  have hTiny : 2*G L * |b| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans (hSmall hb)
  have hCover (j : ℕ) {u : Amp} (hu : Amplitude u)
      (hs : ∀ k ∉ pulseRegion L pulseExtent, u k = 0)
      (he : normAmp (u - b • pulseLab L (pulseLeading T a j)) ≤ 2*G L*L*b^2) :
      ∃ y, PulseCentre c L M y ∧ dilate L⁻¹ u = L • toAmp c y := by
    obtain ⟨hv,hn,hvS⟩ := pulseLeading_data T ha.1 hBand j
    exact ⟨_,hCentre hb hu hs ⟨pulseLeading T a j,hv,hn.trans hF',hvS,
      he.trans (by gcongr; exact le_abs_self _)⟩,(idealCentre_energy c _ hL hu hs).2.2.1.symm⟩
  refine ⟨X 11,h.frames hL,?_,?_,?_⟩
  · have he := (h.jet 11 le_rfl).mono hl.le (hG₃.trans hG₂)
    rw [show pulseLeading T a 11 = 0 from rfl,pulseLab_zero] at he
    exact he
  · intro j hj
    have hJ := h.jet j hj
    exact hCover j hJ.valid (fun k hk => hJ.support k
      (mt (@pulseRegion_mono L hL _ _ (Nat.le_of_succ_le (pulseExtent_bound hj)) k) hk))
      (hJ.firstError.trans (by gcongr))
  intro j i t hj hs
  obtain ⟨hx,Z,hZ,hY,hθ⟩ := (h.path j hj).colour hs
  have hq := pulseExtent_bound hj
  let u := pulseLab L (pulseLeading T a j)
  have hu : Amplitude u := (h.jet j hj.le).linear
  obtain ⟨hv,hn,hvS⟩ := pulseLeading_data T ha.1 hBand j
  have hN : normAmp u ≤ F*L := by
    rw [show u = pulseLab L (pulseLeading T a j) from rfl,pulseLab_norm hl hv,mul_comm L]
    exact mul_le_mul_of_nonneg_right (hn.trans hF') hl.le
  have hS (s : ℝ) (ht : s ∈ uIcc 0 t) (k : Space3) (hk : k ∉ pulseRegion L pulseExtent) :
      Z.centre s k = 0 :=
    (hZ.support s ht k (mt (@pulseRegion_mono L hL _ _ (Nat.le_of_succ_le hq) k) hk)).1
  have hN' (s : ℝ) (ht : s ∈ uIcc 0 t) :=
    pulse_track_norm hl hTiny hu hN (Z.amplitude s) (h.near hj hZ s ht)
  refine ⟨Z,?_,?_,hZ.initial,hθ,⟨hu,hN.trans (by gcongr; linarith),?_⟩,?_,
    fun s ht => ⟨hN' s ht,hS s ht⟩,fun s ht => (h.near hj hZ s ht).trans (by gcongr),?_⟩
  · exact hZ.entry.trans (dilate_inverse hl _).symm
  · exact hY.symm.trans (dilate_inverse hl _).symm
  · intro k hk
    exact pulseLab_support hl hFixed hvS k
      (mt (@pulseRegion_mono L hL 2 pulseExtent (by decide) k) hk)
  · intro s ht
    obtain ⟨y,hy,hy'⟩ := hCover j (Z.amplitude s) (hS s ht) (h.near hj hZ s ht)
    exact ⟨y,hy,by rw [← hy',dilate_inverse hl]⟩
  filter_upwards [hZ.test hρ₀ hρ₁ hB hL₄ hB₁ (pulseRegion_size_mono hL hq hSize)]
    with n hn
  intro s ht
  obtain ⟨hTest,hVel,hSupp,hPrice⟩ := hn s ht
  refine ⟨hTest,?_,hVel,hPrice.trans ((pulseTrackCost_le w hL hF₁ hq (hN' s ht)).trans ?_)⟩
  · filter_upwards [hSupp] with k hk hk'
    exact hk (mt (@pulseRegion_mono L hL _ _ hq k) hk')
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

end QG.Scalar.Dynamics.Radiation
