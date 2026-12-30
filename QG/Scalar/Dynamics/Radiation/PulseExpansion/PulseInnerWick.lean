import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerOrbit

/-! Apply a single family of classical colour paths to the installed product.
The truncation index of the uncut Wick contact can depend on the dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private innerPulseColour_time from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

variable {c : Constants} {x : Realized c} {N : ℕ} {L b : ℕ → ℝ}

/-- Only the uncut cubic enters the path tests. They are uniform in the
position on a colour and precede the choice of an incident vector. -/
def PulseWickMotion (S : Sectors x.H) {A : Shear c} {T : ℝ} {a : Amp}
    {g : ℕ → Amp} (F : ∀ n, PulseFrames A T a (L n) (b n) (g n))
    (U : ℕ → Fin 2 → (((S.fock c.hbar).energy.power 253).domain →ₗ[ℂ] x.H.E)) : Prop :=
  ∃ (B : ℕ → ℝ) (G : ℕ → ℝ), subpower atTop L G 0 ∧
    ∀ᶠ n in atTop, ∀ {j i t}, j < 11 → innerPulseColourSlot j = some (i,t) →
      ∃ X : IdealColourFinitePath (-1/c.hbar) t,
        X.centre 0 = dilate (L n) ((F n).labels j) ∧
        X.centre t = dilate (L n) ((F n).labels (j+1)) ∧
        X.action 0 = 0 ∧ (F n).angle j = -X.action t ∧
        (∀ s ∈ uIcc 0 t, ∃ y, PulseCentre c (L n) B y ∧
          X.centre s = dilate (L n) (L n • toAmp c y)) ∧
        ∀ᶠ M in atTop, ∀ s ∈ uIcc 0 t, PulseWickShift S c (U M i) (L n)
          (X.centre s) (X.velocity s) (X.scalar s) (|G n| * |b n|) ((L n)^(-(2:ℝ)))

set_option maxHeartbeats 1800000 in
/-- Remove the physical cutoffs at the same finite prefix on both
columns and telescope at the zero-strength prefixes. The signed colour
endpoints fix one phase for the entire comoving ball. -/
theorem innerBall_of_wick_motion (P : WickVertexCubeFamily N)
    (R₀ : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W₀ : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W₀ j₀ w) (hd : 25 ≤ w.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (Z : Unitary x.H x.H) (hZ : w.Rotation P R₀ ρ S Z)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (T : ℝ) {a : Amp} (ha : Annular a)
    {g : ℕ → Amp} (F : ∀ n, PulseFrames A T a (L n) (b n) (g n))
    (hMotion : ∀ (V : ℕ → ℕ → Op x.H)
      (U : ℕ → Fin 2 → (((S.fock c.hbar).energy.power 253).domain →ₗ[ℂ] x.H.E)),
      (∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
        IdealColourCutRow P R₀ ρ w S d n (idealColourCutReferenceCap w d n)
          (idealColourCutReferenceProfile w d n) (V k n)) →
      (∀ M i (v : ((S.fock c.hbar).energy.power 253).domain),
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : x.H.E))
        atTop (𝓝 (U M i v))) → PulseWickMotion S F U) :
    InnerBall x A S B Z T a g L b (fun n => (F n).phase) := by
  obtain ⟨U,W,V,hRows,hWindow,hColour,hZ⟩ := hZ
  have hcap (n : ℕ) :
      w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊ := (hw.cap n).le
  have hInv (i : Fin 2) : (V i 1).symm = V i (-1) :=
    splitting_timeOne_inverse P R₀ hρ hρ₀ hρ₁ w hd S i (U i) (W i) (V i)
      (hRows i) (hWindow i) (hColour i)
  have hFinite := idealColourFinite_scaledFlows_through P R₀ hρ hρ₀ hρ₁ w hd hcap S U hRows
  have hFlow (m : ℕ) : ∃ C > (0 : ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ i,
      RareReturnOrderedPowerFlow (S.fock (l*c.hbar)).energy (V i) m C := by
    obtain ⟨C,hC,hRun⟩ := hFinite m
    refine ⟨C,zero_lt_one.trans_le hC,?_⟩
    intro l hl i s hs v z hz
    let E := (S.fock (l*c.hbar)).energy
    have hl₀ := zero_lt_one.trans_le hl
    have hE : E.nonnegative := (S.energyScale (mul_pos hl₀ c.quantum)).nonnegative
    apply wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg m)
      ((hColour i v).tendsto_at s)
    refine Eventually.of_forall fun M => ?_
    have hConv : Tendsto (fun k => idealColourFiniteGroup w S U i M k s v)
        atTop (𝓝 (W i M (-s/c.hbar) v)) := by
      simp only [idealColourFiniteGroup_apply]
      exact hWindow i M (-s/c.hbar) v
    exact wickVertexDyadic_powerBound_strongLimit E hE (Nat.cast_nonneg m) hConv
      (Eventually.of_forall fun k => hRun hl₀ i M k m le_rfl s hs hz)
  obtain ⟨V₀,U₀,hV₀,hU₀,hApprox⟩ :=
    pulseColour_approx P R₀ hρ hρ₀ hρ₁ w hw S U hRows
  obtain ⟨M₀,G,hG,hPaths⟩ := hMotion V₀ U₀ hV₀ hU₀
  obtain ⟨C,hC,hPrice⟩ := innerPulseColour_finite_prices P R₀ hρ hρ₀ hρ₁ w hd hcap
    A S B hF U W V hRows hWindow hColour
  obtain ⟨K,hK,hRun⟩ := hFinite (pulseCutOrder 2)
  have hOrbit := hApprox.orbit hF M₀ hC hK hRun
  let D₀ := K*(1+2*|-1/c.hbar|)
  let H n := |G n| + D₀
  have hD₀ : 0 ≤ D₀ := mul_nonneg (zero_le_one.trans hK) (by positivity)
  have hConst (r : ℝ) : subpower atTop L (fun _ => r) 0 := by
    intro ε hε
    simpa only [Function.comp_apply,zero_add] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |r|
  have hH : subpower atTop L H 0 := by
    simpa only [H,abs_of_nonneg hD₀] using subpower_zero_add hL hG (hConst D₀)
  have hp : 3 ≤ pulseCutOrder 2 := by unfold pulseCutOrder; omega
  refine innerBall_of_colour_steps A S B hF hZ hInv hFlow hL hb T ha F
    ((by decide : 1 ≤ 3).trans hp) (closing_pair_subpower_mul hL (hConst C) hH) ?_
  filter_upwards [hL.eventually hOrbit, hPaths, hL.eventually_ge_atTop 1] with n hn hP hl
  intro j i t hj hSlot R D hR hR' hD u hu
  obtain ⟨X,hIn,hOut,hStart,hEnd,hY,hShift⟩ := hP hj hSlot
  have hH₀ : 0 ≤ H n := add_nonneg (abs_nonneg _) hD₀
  rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans hC) hH₀)]
  apply hPrice T a hl (b n) (F n).labels (F n).angle hj hSlot X
    ((F n).valid j hj.le) ((F n).valid _ hj) hIn hOut hStart hEnd hH₀
    (fun m hm => hu m (hm.trans hp))
  filter_upwards [hShift] with M hM
  filter_upwards [hn M] with k hk
  intro s hs
  obtain ⟨y,hy,hyX⟩ := hY s hs
  exact hk i (ordered_signed_interval (innerPulseColour_time hj hSlot).le hs)
    hy hyX (hM s hs) hR hR' hD hu

end QG.Scalar.Dynamics.Radiation
