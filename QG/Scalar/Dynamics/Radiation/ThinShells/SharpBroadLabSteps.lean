import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadLabImpulse

/-! Closure of weighted laboratory sequences under the fitted impulse steps. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Closure under eventual sums and differences propagates the laboratory
property through the fitted kick, its inverse and the kick increment. -/
theorem broad_lab_steps {c : Constants} (A : Shear c) {L b : ℕ → ℝ} (hs : SmallSignal L b)
    (P : (ℕ → RealFrameAmbient) → Prop)
    (hAdd : ∀ {x y z}, P x → P y →
      (∀ᶠ n in atTop, z n = x n + y n ∨ z n = x n - y n) → P z) :
    let W := fun (x : ℕ → Amp) (i : ℕ) =>
      ampLp (weightAmp (labelWeight 2) (dilate (L i) (L i • x i)))
    let D := fun (x : ℕ → Amp) (i : ℕ) => let u := dilate (L i) (L i • x i)
      ampLp (weightAmp (labelWeight 2)
        (responseLargeKickCenterLabel A (show (0 : ℝ) < 1 from zero_lt_one) u - u))
    (∀ z : Label, P (W (fun i => b i • amplitude c.hbar z))) →
    (∀ {x}, MiddleInput (fun i => |b i|) x → P (W x) → P (D x)) →
    ∀ {x}, BroadEntry c L b x → P (W x) →
      P (W (fun i => responseUndo A (L i) (x i))) ∧
      ∀ z : Label, P (W (fun i => scaleKickCentre A (L i) (x i + b i • amplitude c.hbar z))) ∧
        P (W (broadKick A L b z x)) := by
  intro W D hLabel hDrift x hx hX
  have hL := hs.1.eventually_ge_atTop 1
  have hDX := hDrift hx.input hX
  constructor
  · apply hAdd hX hDX
    exact hL.mono fun n hn => Or.inr
      (broad_lab_impulse A hn (b n) (0 : Label) (hx.input.valid n) (hx.input.weighted n)).2.1
  · intro z
    let y (n : ℕ) := b n • amplitude c.hbar z
    let u (n : ℕ) := x n + y n
    let k (n : ℕ) := scaleKickCentre A (L n) (u n)
    have hy := broad_input_label c b z
    have hu := broad_input_add hx.input hy
    have hSum : ∀ᶠ n in atTop, W u n = W x n + W y n := hL.mono fun n hn => by
      simpa only [W, u, y, one_smul] using broad_lab_sum hn
        (hx.input.valid n) (hy.valid n) (hx.input.weighted n 2) (hy.weighted n 2) 1
    have hU : P (W u) := hAdd hX (hLabel z) (hSum.mono fun _ h => Or.inl h)
    have hDU := hDrift hu hU
    have hKick : ∀ᶠ n in atTop, W k n = W x n + W y n + D u n ∧
        W (broadKick A L b z x) n = W x n + W y n + D u n - D x n :=
      hL.mono fun n hn => by
        have h := broad_lab_impulse A hn (b n) z (hx.input.valid n) (hx.input.weighted n)
        exact ⟨h.1, h.2.2⟩
    have hK : P (W k) := hAdd hU hDU <| (hSum.and hKick).mono fun n ⟨hsum, hk, _⟩ =>
      Or.inl (hk.trans (congrArg (· + D u n) hsum.symm))
    exact ⟨hK, hAdd hK hDX (hKick.mono fun n ⟨hk, hInc⟩ =>
      Or.inr (hInc.trans (congrArg (· - D x n) hk.symm)))⟩

/-- Taking absolute values preserves convergence to zero through nonzero strengths. -/
theorem broad_abs_signal {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    SmallSignal L (fun n => |b n|) := by
  obtain ⟨hLim, hNe⟩ := tendsto_nhdsWithin_iff.mp hs.2
  refine ⟨hs.1, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · simpa only [abs_zero] using hLim.abs
  · exact hNe.mono fun _ hn => (abs_pos.mpr hn).ne'

end QG.Scalar.Dynamics.Radiation
