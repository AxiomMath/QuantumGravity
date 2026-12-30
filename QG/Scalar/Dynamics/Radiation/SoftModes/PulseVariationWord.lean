import QG.Scalar.Dynamics.Radiation.SoftModes.PulseVariationBase

/-! One variation on all frames at a fixed scale. Both the requested
strength and the auxiliary strength use the same vector. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private graphBound_radius_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c} {N : ℕ} {A : Shear c}
    {T : ℝ} {a : Amp} {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ}

def pulseVacuumRemainder (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (Z : Unitary x.H x.H) (T : ℝ) (a : Amp)
    {L b : ℝ} {g : Amp} (f : PulseFrames A T a L b g) : x.H.E :=
  (S.displacement g).symm (cis (-f.phase) • innerPulse x A S B Z T a L b S.vac)

theorem pulseVacuumRemainder_exact (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    {V : Fin 2 → ℝ → Unitary x.H x.H}
    (hZ : Z = (V 0 1).trans (V 1 1)) {L b : ℝ} {g : Amp}
    (hL : 0 < L) (f : PulseFrames A T a L b g) :
    idealWordPrefix (idealMovingLetter S (innerPulseLetter x A S B V T a L b)
      f.labels f.angle) 11 S.vac = pulseVacuumRemainder x A S B Z T a f := by
  rw [idealWordPrefix_moving,f.finish,f.start,S.displacement_zero,
    innerPulseLetter_word A S B hF hZ T a hL,pulseVacuumRemainder,PulseFrames.phase,neg_neg]

set_option maxHeartbeats 1600000 in
theorem pulse_vacuum_variation (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (P : WickVertexCubeFamily N) (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (Z : Unitary x.H x.H) (hZ : w.Rotation P R₀ ρ S Z)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀) (T : ℝ) {a : Amp} (ha : Annular a)
    (M : ℕ → ℝ) {F : ℝ} (hF₀ : 1 ≤ F) {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    ∃ J : ℝ → ℝ, subpower atTop id J 0 ∧ ∀ᶠ L : ℝ in atTop,
      ∃ Y : x.H.E, ⟪S.vac,Y⟫_ℂ = 0 ∧
      ∀ {b : ℝ}, L*b^2 ≤ 1 → ∀ {g : Amp} (f : PulseFrames A T a L b g),
        PulseTrack w S B₀ M F (G L) f →
        ‖pulseVacuumRemainder x A S B Z T a f - S.vac - b • Y‖ ≤
          J L * (b^2+L^(-(24:ℝ))+|b| * L^(-(2:ℝ))) := by
  obtain ⟨U,W,V,hRows,hWindow,hColour,hZ⟩ := hZ
  let p := pulseCutOrder 2
  obtain ⟨C,hC,hBase⟩ := pulse_variation_base x A S B hF P R₀ hρ hρ₀ hρ₁
    w hw hd U W V hRows hWindow hColour T a p
  obtain ⟨I,hI,hVac⟩ := pulse_variation_vacuum x A S B hF P R₀ hρ hρ₀ hρ₁
    w hw hd U W V hRows hWindow hColour hB T ha M hF₀ hG p
  obtain ⟨K,hK,hDiff⟩ := pulse_variation_step x A S B hF P R₀ hρ hρ₀ hρ₁
    w hw hd U W V hRows hWindow hColour hB T ha M F hG
  let D L := 1+(|I L|+|K L|)
  have hDs : subpower atTop id D 0 := freePrice_add (radialSubpower_const 1)
    (freePrice_add (pulse_abs_subpower hI) (pulse_abs_subpower hK))
  have hD₂ : subpower atTop id (fun L => (D L)^2) 0 := by
    simpa only [pow_two] using radialSubpower_mul hDs hDs
  refine ⟨fun L => (11:ℕ)*(2*(C+1)^11*D L^2),radialSubpower_mul (radialSubpower_const _)
    (radialSubpower_mul (radialSubpower_const _) hD₂),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hVac,hDiff] with L hL hVac hDiff
  obtain ⟨Y,hY⟩ := hVac
  have hD : 1 ≤ D L := le_add_of_nonneg_right (by positivity)
  have hDI : |I L| ≤ D L := (le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hDK : |K L| ≤ D L := (le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_left zero_le_one)
  obtain ⟨v,hv,_,hBound⟩ := idealMovingWord_vacuum_variation S x.F.energy
    (freeOrbit x.F c.quantum).positive S.vac 11 p hC hD
    (by positivity : 0 ≤ L^(-(2:ℝ))) (by positivity : 0 ≤ L^(-(24:ℝ)))
    (innerPulseLetter x A S B V T a L 0) Y (fun j hj =>
      ⟨(hBase hL j hj).1,(hBase hL j hj).2,(hY j hj).1,
        graphBound_radius_rare (hY j hj).2.1 hDI⟩)
  refine ⟨v,hv,?_⟩
  intro b hb g f h
  rw [← pulseVacuumRemainder_exact x A S B hF Z hZ (zero_lt_one.trans_le hL) f]
  apply hBound
  intro j hj
  refine ⟨((hY j hj).2.2 hb f h).trans (mul_le_mul_of_nonneg_right hDI (by positivity)),?_⟩
  intro u B₁ hu
  exact (hDiff hb f h j hj u B₁ hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDK (by positivity)) ((norm_nonneg _).trans hu.choose_spec.2))

end QG.Scalar.Dynamics.Radiation
