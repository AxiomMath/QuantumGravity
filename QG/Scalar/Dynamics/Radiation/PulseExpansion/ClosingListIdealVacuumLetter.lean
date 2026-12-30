import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumInstalled

/-! The common vacuum variation in each signed comoving colour frame. -/

noncomputable section

open Filter NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private innerPulseColour_time innerPulseColour_letter
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private innerPulseComoving_apply from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {c : Constants} {N : ℕ}

/-- The installed variation transported through the literal signed colour slot.
The comoving variation is chosen before the strength and the moving frames. -/
theorem innerPulseColour_vacuum_variation (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (P : WickVertexCubeFamily N) (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (U : Fin 2 → ℕ → ℕ → Op x.H) (W : Fin 2 → ℕ → ℝ → Unitary x.H x.H)
    (V : Fin 2 → ℝ → Unitary x.H x.H)
    (hRows : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R₀ ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v)
    (hWindow : ∀ i M (s : ℝ) (u : x.H.E), Tendsto
      (fun k => exp (((s : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) u)
      atTop (𝓝 (W i M s u)))
    (hColour : ∀ i (u : x.H.E), TendstoUniformly
      (fun M s => W i M (-s/c.hbar) u) (fun s => V i s u) atTop)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀) (T : ℝ) (a : Amp)
    (M : ℕ → ℝ) (k p : ℕ) {F : ℝ} (hF₀ : 1 ≤ F) {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {j : ℕ}, j < 11 → ∀ {i : Fin 2} {t : ℝ}, innerPulseColourSlot j = some (i,t) →
      ∃ Y : x.H.E, ⟪S.vac,Y⟫_ℂ = 0 ∧ ‖Y‖ ≤ |K L| ∧ x.F.energy.graphBound k Y (|K L|) ∧
      ∀ {b : ℝ}, |b| ≤ 1 → ∀ {g : Amp} (f : PulseFrames A T a L b g),
        PulseTrack w S B₀ M F (G L) f →
        ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) f.labels f.angle j S.vac
          - S.vac - b • Y‖ ≤ |K L| * (b^2+L^(-(p:ℝ))) := by
  have hInv (i : Fin 2) : (V i 1).symm = V i (-1) :=
    splitting_timeOne_inverse P R₀ hρ hρ₀ hρ₁ w hd S i
      (U i) (W i) (V i) (hRows i) (hWindow i) (hColour i)
  obtain ⟨K,hK,hVar⟩ := idealVacuumOrbit_installed_variation x S P R₀ hρ hρ₀ hρ₁ w hw hd
    U W V hRows hWindow hColour hB M p k hF₀ hG
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hVar] with L hL hVarL
  intro j hj i t hSlot
  let D := S.scaling L
  have hL₀ := zero_lt_one.trans_le hL
  have hVac : D S.vac = S.vac := S.scaling_vac hL₀
  obtain ⟨Y,hOrth,hNorm,hGraph,hVarY⟩ := hVarL i (innerPulseColour_time hj hSlot).le
    (pulseLab L (pulseLeading T a j))
  have hDy : D (D.symm Y) = Y := D.apply_symm_apply Y
  refine ⟨D.symm Y, ?_, ?_, ?_, ?_⟩
  · rw [← D.inner_map_map, hVac, hDy, hOrth]
  · exact (D.symm.norm_map Y).le.trans hNorm
  · rw [hF]
    apply (idealColourFinite_moving_orbit_scaling S c hL₀ k (D.symm Y) (|K L|)).mp
    rwa [hDy]
  · intro b hb g f hTrack
    obtain ⟨Z,hIn,hOut,hAction,hAngle,hZ⟩ := hTrack.colours hj hSlot
    have hScale (v : x.H.E) : x.F.scaling L v = D v := by rw [hF]; rfl
    have hInvScale (v : x.H.E) : (x.F.scaling L).symm v = D.symm v := by rw [hF]; rfl
    have hPull (v : x.H.E) : D ((S.displacement (f.labels (j+1))).symm v) =
        (S.displacement (dilate L (f.labels (j+1)))).symm (D v) := by
      apply (S.displacement (dilate L (f.labels (j+1)))).injective
      rw [LinearIsometryEquiv.apply_symm_apply, ← S.scaling_displacement hL₀ (f.valid (j+1) (by omega)),
        LinearIsometryEquiv.apply_symm_apply]
    have hFrame : D (idealMovingLetter S (innerPulseLetter x A S B V T a L b)
        f.labels f.angle j S.vac) = (S.displacement (Z.centre t)).symm
          (cis (-Z.action t) • V i t (S.displacement (Z.centre 0) S.vac)) := by
      rw [idealMovingLetter, hPull, hAngle, innerPulseColour_letter A S B V hInv T a L b hj hSlot,
        innerPulseComoving_apply, hScale, hInvScale, map_smul, LinearIsometryEquiv.apply_symm_apply,
        S.scaling_displacement hL₀ (f.valid j hj.le), hVac, ← hIn, ← hOut]
    rw [← D.norm_map, map_sub, map_sub, LinearMapClass.map_smul_of_tower D, hFrame, hVac, hDy]
    exact hVarY hb Z hZ hAction

end QG.Scalar.Dynamics.Radiation
