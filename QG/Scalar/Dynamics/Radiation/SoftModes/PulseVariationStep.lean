import QG.Scalar.Dynamics.Radiation.Counting.PulseJetTrack
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSymbolMotion

/-! Compare every moving letter on a first variation of the preceding
prefix. The high graph of this variation suffices at radius one. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private innerPulseColour_time from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
open private innerPulse_cases from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames

variable {c : Constants} {x : Realized c} {N : ℕ} {A : Shear c}
    {T : ℝ} {a : Amp} {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ}

private theorem pulse_variation_lower {u : x.H.E} {D : ℝ}
    (hu : x.F.energy.graphBound (pulseCutOrder 2) u D)
    (m : ℕ) (hm : m ≤ pulseCutOrder 2) : x.F.energy.graphBound m u ((1:ℝ)^m*D) := by
  rw [one_pow,one_mul]
  obtain ⟨v,hv,hN⟩ := hu
  obtain ⟨w,hw,hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (Nat.cast_le.mpr hm) hv
  exact ⟨w,hw,hwN.trans hN⟩

set_option maxHeartbeats 1600000 in
theorem pulse_variation_step (x : Realized c) (A : Shear c) (S : Sectors x.H)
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
    (M : ℕ → ℝ) (F : ℝ) {G : ℝ → ℝ} (hG : subpower atTop id G 0) :
    ∃ J : ℝ → ℝ, subpower atTop id J 0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {b : ℝ}, L*b^2 ≤ 1 → ∀ {g : Amp} (f : PulseFrames A T a L b g),
        PulseTrack w S B₀ M F (G L) f →
        ∀ j < 11, ∀ u D, x.F.energy.graphBound (pulseCutOrder 2) u D →
          ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) f.labels f.angle j u -
            innerPulseLetter x A S B V T a L 0 j u‖ ≤ |J L| * (|b|+L^(-(2:ℝ))) * D := by
  have hcap (n : ℕ) :
      w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ := (hw.cap n).le
  obtain ⟨δ,E,hδ,hE,hSupp⟩ := ha.2.2
  obtain ⟨C₁,I,hC₁,hI,hC₁s,hIs,hImpulse⟩ :=
    innerPulseImpulse_prices A S B hF ha.1 hδ (hδ.trans hE).le hSupp 0
  obtain ⟨V₀,U₀,hV₀,hU₀,hApprox⟩ :=
    pulseColour_approx P R₀ hρ hρ₀ hρ₁ w hw S U hRows
  obtain ⟨C,hC,hPrice⟩ := innerPulseColour_finite_prices P R₀ hρ hρ₀ hρ₁ w hd hcap
    A S B hF U W V hRows hWindow hColour
  obtain ⟨K,hK,hRun⟩ := idealColourFinite_scaledFlows_through P R₀ hρ hρ₀ hρ₁ w hd hcap
    S U hRows (pulseCutOrder 2)
  obtain ⟨H,hH,hShift⟩ := pulse_wick_shift P R₀ hρ hρ₀ hρ₁ w S hB V₀ hV₀
  let J L := |H*G L| + K*(1+2*|-1/c.hbar|)
  have hHs : subpower atTop id (fun L => |H*G L|) 0 := by
    simpa only [subpower,abs_abs] using radialSubpower_mul (radialSubpower_const H) hG
  have hJs : subpower atTop id J 0 := freePrice_add hHs (radialSubpower_const _)
  refine ⟨_,freePrice_add hIs (radialSubpower_mul (radialSubpower_const C) hJs),?_⟩
  have hp : 3 ≤ pulseCutOrder 2 := by unfold pulseCutOrder; omega
  filter_upwards [eventually_ge_atTop (1:ℝ),pulse_subpower_bounded hC₁s zero_le_one,
    hApprox.orbit hF M hC hK hRun,hShift] with L hL hSmall hOrbit hShift
  intro b hb g f h j hj u D hu
  have hD := (norm_nonneg _).trans hu.choose_spec.2
  have hJ : 0 ≤ J L := by dsimp [J]; positivity
  have hi := zero_le_one.trans (hI L)
  have hc := zero_le_one.trans hC
  have hAll := pulse_variation_lower hu
  rw [abs_of_nonneg (show 0 ≤ I L + C*J L by positivity)]
  rcases innerPulse_cases hj with hKick | rfl | ⟨i,t,hSlot⟩
  · have ht : C₁ L * |b| ≤ 1 := by
      rw [← abs_of_nonneg (hC₁ L)]
      exact hSmall hb
    obtain ⟨hIn,hOut,hLetter⟩ := f.impulse_label S hL ha.1 hKick
    rw [hLetter]
    let labels := Function.update f.labels (j+1)
      (idealImpulseExit A L (f.labels j) ((b : ℂ) • innerPulseImpulseEdge T a L j))
    have hKick' := (hImpulse V T (zero_lt_one.trans_le hL) b ht labels f.angle hKick
      (by unfold labels; rw [hIn]; exact f.valid j hj.le) (by unfold labels; rw [hIn]; exact hOut)
      (by unfold labels; rw [hIn]; exact (f.impulse hL j hKick).2)
      (fun m hm => hAll m (hm.trans ((by decide : max 1 0 ≤ 3).trans hp)))).2.1
    rw [mul_one] at hKick'
    exact hKick'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity)) (abs_nonneg b) (by positivity)) hD)
  · have he := (innerPulseWait_prices A S B hF V T a L b f.labels f.angle
      (f.valid 5 (by decide)) f.wait.1 f.wait.2 (hAll 0 (Nat.zero_le _))).1
    rw [he,sub_self,norm_zero]
    positivity
  obtain ⟨X,hIn,hOut,hStart,hEnd,hX⟩ := h.colours hj hSlot
  have hR : (1:ℝ) ≤ 2*L^(1/100:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hL (by norm_num))
  have hStep := hPrice T a hL b f.labels f.angle hj hSlot X
    (f.valid j hj.le) (f.valid _ hj) hIn hOut hStart hEnd hJ
    (fun m hm => hAll m (hm.trans hp))
  refine le_trans (hStep ?_) ?_
  · filter_upwards [hX.test] with n hn
    filter_upwards [hOrbit n] with k hk
    intro s hs
    obtain ⟨y,hy,hyX⟩ := hX.centre s hs
    have hCost := (hn s hs).2.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    have hQ : PulseWickShift S c (U₀ n i) L (X.centre s) (X.velocity s) (X.scalar s)
        (|H*G L| * |b|) (L^(-(2:ℝ))) := by
      rw [abs_mul,abs_of_nonneg hH,mul_assoc]
      exact hShift i n _ (hU₀ n i) (X.velocity_amplitude s hs).1 (hn s hs).1 hCost
    intro z y₁ hz hy₁
    exact hk i (ordered_signed_interval (innerPulseColour_time hj hSlot).le hs)
      hy hyX hQ le_rfl hR hD hAll hz hy₁
  rw [mul_one,one_pow,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hi) (by positivity)) hD

end QG.Scalar.Dynamics.Radiation
