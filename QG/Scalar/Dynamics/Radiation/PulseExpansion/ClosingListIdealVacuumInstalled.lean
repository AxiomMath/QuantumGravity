import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumInstalledCompare
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumInstalledLimits
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumInstalledSource

/-! One signed first variation on the installed colour, independent of pulse strength. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {H : Hilbert} {c : Constants} {N : ℕ}

private theorem idealVacuumInstalled_abs_subpower {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    subpower atTop id (fun L => |G L|) 0 := by
  intro ε hε
  simpa only [abs_abs] using hG ε hε

private theorem idealVacuumInstalled_graph_mono (E : Spectrum H) {r B C : ℝ} {u : H.E}
    (hu : E.graphBound r u B) (hBC : B ≤ C) : E.graphBound r u C := by
  obtain ⟨z, hz, hzN⟩ := hu
  exact ⟨z, hz, hzN.trans hBC⟩

private theorem idealVacuumInstalled_inner_limit {u : H.E} {Y : ℕ → H.E} {y : H.E}
    (h : Tendsto Y atTop (𝓝 y)) (hZero : ∀ᶠ n in atTop, ⟪u, Y n⟫_ℂ = 0) :
    ⟪u, y⟫_ℂ = 0 := by
  apply tendsto_nhds_unique (((innerSL ℂ u).continuous.tendsto y).comp h)
  exact tendsto_const_nhds.congr' (hZero.mono fun _ hn => hn.symm)

/-- The terminal variation depends on the leading label and signed installed
colour. The same vector and graph price work at every pulse strength. -/
theorem idealVacuumOrbit_installed_variation (x : Realized c) (S : Sectors x.H)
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
    {B : ℕ → Op x.H} (hB : PulseContacts P R₀ ρ w S B)
    (A : ℕ → ℝ) (j m : ℕ) {F : ℝ} (hF : 1 ≤ F) {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (i : Fin 2) {t : ℝ}, |t| ≤ 1 → ∀ u : Amp, ∃ Y : x.H.E,
        ⟪S.vac,Y⟫_ℂ = 0 ∧ ‖Y‖ ≤ |K L| ∧ (S.fock (L*c.hbar)).energy.graphBound m Y (|K L|) ∧
        ∀ {b : ℝ}, |b| ≤ 1 → ∀ Z : IdealColourFinitePath (-1/c.hbar) t,
          PulseTrackColour w S B i A L b F (G L) u Z → Z.action 0 = 0 →
          ‖(S.displacement (Z.centre t)).symm
            (cis (-Z.action t) • V i t (S.displacement (Z.centre 0) S.vac)) - S.vac - b • Y‖ ≤
            |K L| * (b^2+L^(-(j:ℝ))) := by
  let κ : ℝ := -1/c.hbar
  let p := pulseExtent
  let q := max m (pulseCutOrder j)
  have hκ : κ ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hcap (n : ℕ) : w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ :=
    (hw.cap n).le
  have h₁ : 1 ≤ q := by
    have : 1 ≤ pulseCutOrder j := by unfold pulseCutOrder; omega
    exact this.trans (le_max_right _ _)
  obtain ⟨V₀,T,hRef,hLimit,hApprox⟩ := pulseColour_approx P R₀ hρ hρ₀ hρ₁ w hw S U hRows
  obtain ⟨C,hC,hFlow⟩ :=
    idealColourFinite_scaledFlows_through P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows q
  obtain ⟨_,_,hPrefix⟩ := pulse_prefix_price P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef
  obtain ⟨G₀,G₁,hG₀,hG₁,hSource⟩ := idealVacuumSource_price P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef p hF
  let price₀ (L : ℝ) := |κ| * |G₀ L|
  let price (r : ℕ) (L : ℝ) := |κ| * C * |G₁ r L|
  let G₂ (L : ℝ) := |G L| + price₀ L + price 1 L + price (pulseCutOrder j) L
  have hPrice₀ : subpower atTop id price₀ 0 := radialSubpower_mul (radialSubpower_const _)
    (idealVacuumInstalled_abs_subpower hG₀)
  have hPrice (r : ℕ) : subpower atTop id (price r) 0 := radialSubpower_mul (radialSubpower_const _)
    (idealVacuumInstalled_abs_subpower (hG₁ r))
  have hG₂ : subpower atTop id G₂ 0 := freePrice_add (freePrice_add (freePrice_add
    (idealVacuumInstalled_abs_subpower hG) hPrice₀) (hPrice 1)) (hPrice (pulseCutOrder j))
  obtain ⟨K₀,hK₀,hDefect⟩ := idealVacuumOrbit_pointwise_defect P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef T
    hLimit U hApprox p j A hF hG₂
  let K (L : ℝ) := price₀ L + price m L + |K₀ L|
  refine ⟨K, freePrice_add (freePrice_add hPrice₀ (hPrice m)) (idealVacuumInstalled_abs_subpower hK₀), ?_⟩
  filter_upwards [hSource, hDefect, pulseWidth_eventually p] with L hSource hDefect hSize
  obtain ⟨hL,hSource⟩ := hSource
  intro i t ht u
  let E := (S.fock (L*c.hbar)).energy
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hCal : 0 < L*c.hbar := mul_pos hL₀ c.quantum
  have hE : E.nonnegative := (S.energyScale hCal).nonnegative
  have hP₀ : 0 ≤ price₀ L := by dsimp only [price₀]; positivity
  have hP (r : ℕ) : 0 ≤ price r L := by dsimp only [price]; positivity [zero_le_one.trans hC]
  have hKnorm : price₀ L ≤ |K L| := (show price₀ L ≤ K L by
    dsimp only [K]; linarith [hP m, abs_nonneg (K₀ L)]).trans (le_abs_self _)
  have hKgraph : price m L ≤ |K L| := (show price m L ≤ K L by
    dsimp only [K]; linarith [abs_nonneg (K₀ L)]).trans (le_abs_self _)
  have hKerr : |K₀ L| ≤ |K L| := (show |K₀ L| ≤ K L by
    dsimp only [K]; linarith [hP m]).trans (le_abs_self _)
  have hG₂norm : price₀ L ≤ |G₂ L| := (show price₀ L ≤ G₂ L by
    dsimp only [G₂]
    linarith [abs_nonneg (G L), hP 1, hP (pulseCutOrder j)]).trans (le_abs_self _)
  have hG₂first : price 1 L ≤ |G₂ L| := (show price 1 L ≤ G₂ L by
    dsimp only [G₂]
    linarith [abs_nonneg (G L), hP (pulseCutOrder j)]).trans (le_abs_self _)
  have hG₂top : price (pulseCutOrder j) L ≤ |G₂ L| := (show price (pulseCutOrder j) L ≤ G₂ L by
    dsimp only [G₂]
    linarith [abs_nonneg (G L), hP 1]).trans (le_abs_self _)
  by_cases hu : Amplitude u ∧ normAmp u ≤ F*L ∧ ∀ k ∉ pulseRegion L p, u k = 0
  swap
  · refine ⟨0, inner_zero_right _, by simpa only [norm_zero] using abs_nonneg (K L), ?_, ?_⟩
    · exact ⟨0, graphMem.mpr ((E.power (m : ℝ)).graph.zero_mem), by simp⟩
    · intro b hb Z hTrack _
      exact (hu hTrack.leading).elim
  obtain ⟨hu,huN,huSupp⟩ := hu
  have huW := idealVacuumInstalled_leading_weight c hL hu huSupp
  obtain ⟨f,hStable⟩ := idealVacuumInstalled_source_stable P R₀ hρ hρ₀ hρ₁ w S hB V₀ hRef T hLimit
    hL hSize i hu huW huSupp
  let Y := idealVacuumOrbit (V i) κ f t
  let YW (M : ℕ) := idealVacuumOrbit (fun s => W i M (-s/c.hbar)) κ f t
  let YU (M k : ℕ) (s : ℝ) := idealVacuumOrbit (idealColourFiniteGroup w S U i M k) κ f s
  have hYUlim (M : ℕ) : Tendsto (fun k => YU M k t) atTop (𝓝 (YW M)) :=
    (idealVacuumInstalled_orbit_limits S w U W V hWindow hColour i f t).1 M
  have hYWlim : Tendsto YW atTop (𝓝 Y) :=
    (idealVacuumInstalled_orbit_limits S w U W V hWindow hColour i f t).2
  have hBound : ‖f‖ ≤ |G₀ L| ∧ ∀ r : ℕ, E.graphBound r f (|G₁ r L|) := by
    obtain ⟨M,hf⟩ := hStable.exists
    obtain ⟨hN,_,hGraph⟩ := hSource i M (T M i) (hLimit M i) hu huW huSupp huN
    rw [hf] at hN hGraph
    exact ⟨hN,hGraph⟩
  have hGroup (M k : ℕ) (s : ℝ) (v : x.H.E) : idealColourFiniteGroup w S U i M k s v =
      exp ((((κ*s : ℝ) : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) v := by
    rw [idealColourFiniteGroup_apply, show κ*s = -s/c.hbar by dsimp only [κ]; ring]
  have hKill (M k : ℕ) := idealVacuumInstalled_prefix_kills P R₀ w S U hRows i M k
  have hYUgraph {r : ℕ} (hr : r ≤ q) (hf : E.graphBound r f (|G₁ r L|))
      (M k : ℕ) {s : ℝ} (hs : |s| ≤ 1) : E.graphBound r (YU M k s) (price r L) :=
    idealVacuumOrbit_graph (idealColourFinitePrefix_selfAdjoint w S U i M k) (hGroup M k)
      S (L*c.hbar) f r hC (abs_nonneg _) (hFlow hL₀ i M k r hr) hf hs
  have hYUfirst (M k : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
      E.graphBound 1 (YU M k s) (price 1 L) := by
    simpa only [Nat.cast_one] using hYUgraph h₁ (hBound.2 1) M k hs
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · apply idealVacuumInstalled_inner_limit hYWlim
    filter_upwards [hStable] with M hf
    have hfOrth : ⟪S.vac,f⟫_ℂ = 0 := by
      rw [← hf]
      exact idealColourQuadratic_vacuum_orthogonal S c (T M i) (hPrefix i M (T M i) (hLimit M i)).2.2.1 hu huW
        (idealVacuumSource_vacuum S c) rfl
    apply idealVacuumInstalled_inner_limit (hYUlim M)
    exact Eventually.of_forall fun k => idealVacuumOrbit_orthogonal
      (idealColourFinitePrefix_selfAdjoint w S U i M k) (hGroup M k)
      (idealVacuumInstalled_group_fixes S w U i M k (hKill M k)) hfOrth t
  · refine le_trans (show ‖Y‖ ≤ price₀ L from ?_) hKnorm
    apply le_of_tendsto hYWlim.norm
    apply Eventually.of_forall
    intro M
    apply le_of_tendsto (hYUlim M).norm
    exact Eventually.of_forall fun k => (idealVacuumOrbit_norm _ κ f t).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound.1 (abs_nonneg κ))
        (abs_nonneg t)).trans (mul_le_of_le_one_right hP₀ ht))
  · apply idealVacuumInstalled_graph_mono _ _ hKgraph
    apply wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg m) hYWlim
    apply Eventually.of_forall
    intro M
    apply wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg m) (hYUlim M)
    exact Eventually.of_forall fun k => hYUgraph (le_max_left _ _) (hBound.2 m) M k ht
  · intro b hb Z hTrack hAction
    let a := S.displacement (Z.centre 0) S.vac
    let out (v : x.H.E) := (S.displacement (Z.centre t)).symm (cis (-Z.action t) • v)
    have hOut : Continuous out := (S.displacement (Z.centre t)).symm.continuous.comp
      (continuous_const.smul continuous_id)
    let err := |K₀ L| * (b^2+L^(-(j:ℝ)))
    have hErr₀ : 0 ≤ b^2+L^(-(j:ℝ)) := add_nonneg (sq_nonneg _) (Real.rpow_nonneg hL₀.le _)
    change ‖out (V i t a) - S.vac - b • Y‖ ≤ _
    refine le_trans (show _ ≤ err from ?_) (mul_le_mul_of_nonneg_right hKerr hErr₀)
    apply le_of_tendsto ((((hOut.tendsto _).comp ((hColour i a).tendsto_at t)).sub
      tendsto_const_nhds).sub (hYWlim.const_smul b)).norm
    filter_upwards [hStable, hTrack.test] with M hf hTest
    have hWindow' : Tendsto (fun k => idealColourFiniteGroup w S U i M k t a) atTop
        (𝓝 (W i M (-t/c.hbar) a)) := by
      simpa only [idealColourFiniteGroup_apply] using hWindow i M (-t/c.hbar) a
    apply le_of_tendsto ((((hOut.tendsto _).comp hWindow').sub tendsto_const_nhds).sub
      ((hYUlim M).const_smul b)).norm
    filter_upwards [hDefect M] with k hDefectM
    refine idealVacuumInstalled_finite_compare S hCal hκ
      (idealColourFinitePrefix_selfAdjoint w S U i M k) (hGroup M k) (hKill M k) f hb ht Z hAction
      (mul_nonneg (abs_nonneg _) hErr₀) (fun s hs => hYUfirst M k
        (abs_le.mpr (ordered_signed_interval ht hs))) ?_
    intro s hs z hz
    obtain ⟨hSymbol,_,hδN,_⟩ := hTest s hs
    obtain ⟨hX,hXW,hr,hδW,_⟩ := hSymbol
    obtain ⟨y,hy,hEq⟩ := hTrack.centre s hs
    obtain ⟨hXN,hXSupp⟩ := hTrack.support s hs
    have hs₁ : |s| ≤ 1 := abs_le.mpr (ordered_signed_interval ht hs)
    have hNear : normAmp (Z.centre s - b • u) ≤ |G₂ L| * L*b^2 := by
      have hG₂G : G L ≤ |G₂ L| := (le_abs_self _).trans ((show |G L| ≤ G₂ L by
        dsimp only [G₂]; linarith [hP 1, hP (pulseCutOrder j)]).trans (le_abs_self _))
      exact (hTrack.near s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG₂G hL₀.le) (sq_nonneg _))
    have hN : ‖YU M k s‖ ≤ |G₂ L| := ((idealVacuumOrbit_norm _ κ f s).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound.1 (abs_nonneg κ))
        (abs_nonneg s)).trans (mul_le_of_le_one_right hP₀ hs₁))).trans hG₂norm
    have hFirst : E.graphBound 1 (YU M k s) (|G₂ L|) := idealVacuumInstalled_graph_mono E
      (hYUfirst M k hs₁) hG₂first
    have hTop : E.graphBound (pulseCutOrder j) (YU M k s) (|G₂ L|) := idealVacuumInstalled_graph_mono E
      (hYUgraph (le_max_right _ _) (hBound.2 (pulseCutOrder j)) M k hs₁) hG₂top
    simpa only [hr, hf] using hDefectM i hb hu huW hX hXW huSupp hXSupp huN hXN hNear hy hEq
      (Z.velocity_amplitude s hs).1 hδW hδN hN hFirst hTop hz

end QG.Scalar.Dynamics.Radiation
