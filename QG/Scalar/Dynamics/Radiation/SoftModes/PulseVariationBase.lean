import QG.Scalar.Dynamics.Radiation.SoftModes.PulseVariationStep
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumLetter
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumImpulse
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumProduct
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

/-! The zero-strength letters fix the vacuum, and the eight colour
letters, the two impulses and the free wait have common linear terms. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private innerPulseLetter_zero_graph innerPulseComoving_apply
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
open private innerPulse_cases from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private graphBound_radius_rare graphBound_zero_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c} {N : ℕ} {A : Shear c}
    {T : ℝ} {a : Amp} {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ}

private theorem pulse_zero_vacuum (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {V : Fin 2 → ℝ → Unitary x.H x.H}
    (hFix : ∀ i t, V i t S.vac = S.vac)
    (T : ℝ) (a : Amp) {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : j < 11) :
    innerPulseLetter x A S B V T a L 0 j S.vac = S.vac := by
  have hScale : x.F.scaling L S.vac = S.vac := by rw [hF]; exact S.scaling_vac hL
  have hInv (i : Fin 2) : (V i 1).symm S.vac = S.vac :=
    (V i 1).symm_apply_eq.mpr (hFix _ _).symm
  have hScale' := (x.F.scaling L).symm_apply_eq.mpr hScale.symm
  have hWait : translations x.F.charge c.hbar (-T,0) S.vac = S.vac := by
    rw [hF]
    exact vacuum_character (S.fock c.hbar) _
  interval_cases j <;>
    simp only [innerPulseLetter, innerPulseComoving_apply,hScale,hScale',hFix,hInv,hWait,
      rareReturnOutgoingClosingLast,mul_zero,zero_smul,freeFlight_zero_amp,neg_zero,A.W_zero]

set_option maxHeartbeats 1400000 in
theorem pulse_variation_base (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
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
    (T : ℝ) (a : Amp) (p : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ j < 11,
      let U₀ := innerPulseLetter x A S B V T a L 0 j
      U₀ S.vac = S.vac ∧
        ∀ u D, x.F.energy.graphBound p u D → x.F.energy.graphBound p (U₀ u) (C*D) := by
  have hcap (n : ℕ) :
      w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ := (hw.cap n).le
  have hFix := idealVacuumInstalled_fixes S w U W V
    (idealVacuumInstalled_prefix_kills P R₀ w S U hRows) hWindow hColour
  have hInv (i : Fin 2) : (V i 1).symm = V i (-1) :=
    splitting_timeOne_inverse P R₀ hρ hρ₀ hρ₁ w hd S i (U i) (W i) (V i)
      (hRows i) (hWindow i) (hColour i)
  obtain ⟨K,hK,hRun⟩ := idealColourFinite_scaledFlows_through P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows p
  refine ⟨K,hK,?_⟩
  intro L hL j hj U₀
  have hl := zero_lt_one.trans_le hL
  refine ⟨pulse_zero_vacuum A S B hF hFix T a hl hj,?_⟩
  have hFlow (i : Fin 2) : RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) p K := by
    intro s hs v z hz
    let E := (S.fock (L*c.hbar)).energy
    have hE : E.nonnegative := (S.energyScale (mul_pos hl c.quantum)).nonnegative
    apply wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg p)
      ((hColour i v).tendsto_at s)
    refine Eventually.of_forall fun n => ?_
    have hConv : Tendsto (fun k => idealColourFiniteGroup w S U i n k s v)
        atTop (𝓝 (W i n (-s/c.hbar) v)) := by
      simp only [idealColourFiniteGroup_apply]
      exact hWindow i n (-s/c.hbar) v
    exact wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg p) hConv
      (Eventually.of_forall fun k => hRun hl i n k p le_rfl s hs hz)
  rintro u D ⟨z,hz,hzN⟩
  exact graphBound_radius_rare (innerPulseLetter_zero_graph A S B hF hInv T a hl hK hFlow hj hz)
    (mul_le_mul_of_nonneg_left hzN (zero_le_one.trans hK))

theorem pulse_abs_subpower {K : ℝ → ℝ} (hK : subpower atTop id K 0) :
    subpower atTop id (fun L => |K L|) 0 := by simpa only [subpower,abs_abs] using hK

set_option maxHeartbeats 1400000 in
theorem pulse_variation_vacuum (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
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
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B₀) (T : ℝ) {a : Amp} (ha : Annular a)
    (M : ℕ → ℝ) {F : ℝ} (hF₀ : 1 ≤ F) {G : ℝ → ℝ} (hG : subpower atTop id G 0)
    (p : ℕ) :
    ∃ J : ℝ → ℝ, subpower atTop id J 0 ∧ ∀ᶠ L : ℝ in atTop,
      ∃ Y : ℕ → x.H.E, ∀ j < 11,
        ⟪S.vac,Y j⟫_ℂ = 0 ∧ x.F.energy.graphBound p (Y j) (|J L|) ∧
        ∀ {b : ℝ}, L*b^2 ≤ 1 → ∀ {g : Amp} (f : PulseFrames A T a L b g),
          PulseTrack w S B₀ M F (G L) f →
          ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) f.labels f.angle j S.vac -
            S.vac - b • Y j‖ ≤ |J L| * (b^2+L^(-(24:ℝ))) := by
  obtain ⟨K,hK,hColourStep⟩ := innerPulseColour_vacuum_variation x A S B hF P R₀ hρ hρ₀ hρ₁
    w hw hd U W V hRows hWindow hColour hB T a M p 24 hF₀ hG
  obtain ⟨I,hI,hImpulse⟩ := innerPulseImpulse_vacuum_variation A S B hF T ha p
  refine ⟨_,freePrice_add (pulse_abs_subpower hK) (pulse_abs_subpower hI),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hColourStep,hImpulse] with L hL hColourStep hImpulse
  have hKJ : |K L| ≤ |(|K L| + |I L|)| :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
  have hIJ : |I L| ≤ |(|K L| + |I L|)| :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)
  have h (j : ℕ) : ∃ Y : x.H.E, j < 11 →
      ⟪S.vac,Y⟫_ℂ = 0 ∧ x.F.energy.graphBound p Y (|(|K L| + |I L|)|) ∧
      ∀ {b : ℝ}, L*b^2 ≤ 1 → ∀ {g : Amp} (f : PulseFrames A T a L b g),
        PulseTrack w S B₀ M F (G L) f →
        ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) f.labels f.angle j S.vac -
          S.vac - b • Y‖ ≤ |(|K L| + |I L|)| * (b^2+L^(-(24:ℝ))) := by
    by_cases hj : j < 11
    swap
    · exact ⟨0,fun hn => (hj hn).elim⟩
    rcases innerPulse_cases hj with hKick | rfl | ⟨i,t,hSlot⟩
    · obtain ⟨Y,hY,_,hGraph,hStep⟩ := hImpulse hKick
      refine ⟨Y,fun _ => ⟨hY,graphBound_radius_rare hGraph hIJ,?_⟩⟩
      intro b _ g f _
      exact (hStep V b g f).trans (mul_le_mul hIJ (le_add_of_nonneg_right (by positivity))
        (sq_nonneg _) (abs_nonneg _))
    · refine ⟨0,fun _ => ⟨inner_zero_right _,graphBound_zero_rare _ (abs_nonneg _),?_⟩⟩
      intro b _ g f _
      have hVac : x.F.free T S.vac = S.vac := by
        rw [hF,← translations_time]
        exact vacuum_character (S.fock c.hbar) _
      rw [innerPulseWait_exact A S B hF V T a L b f.labels f.angle
        (f.valid 5 (by decide)) f.wait.1 f.wait.2,hVac,sub_self,smul_zero,sub_zero,norm_zero]
      positivity
    obtain ⟨Y,hY,_,hGraph,hStep⟩ := hColourStep hj hSlot
    refine ⟨Y,fun _ => ⟨hY,graphBound_radius_rare hGraph hKJ,?_⟩⟩
    intro b hb g f hf
    have hb' : |b| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
      rw [sq_abs,one_pow]
      exact (le_mul_of_one_le_left (sq_nonneg _) hL).trans hb)
    have he := hStep hb' f hf
    rw [show ((24:ℕ):ℝ) = 24 by norm_num] at he
    exact he.trans (mul_le_mul_of_nonneg_right hKJ (by positivity))
  choose Y hY using h
  exact ⟨Y,hY⟩

end QG.Scalar.Dynamics.Radiation
