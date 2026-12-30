import QG.ScalarModel.Motion
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactLabels
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadCompactDilation

/-! Totally bounded laboratory menus for small signals from Schwartz labels. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At each rounded scale, compact families of scalar multiples and weighted
dilates give a menu that eventually contains every fixed Schwartz signal. -/
theorem broad_menu_base (c : Constants) :
    ∃ B : ℕ → Set RealFrameAmbient, (∀ n, TotallyBounded (B n)) ∧ (∀ n, 0 ∈ B n) ∧
      ∀ {L b : ℕ → ℝ}, SmallSignal L b → ∀ z : Label, ∀ᶠ i in atTop,
        ampLp (weightAmp (labelWeight 2) (dilate (L i) (L i • (b i • amplitude c.hbar z)))) ∈
          B ⌈L i⌉₊ := by
  obtain ⟨E, _, hCover, hTotal⟩ := broad_compact_labels c 2
  let W := weightAmp (labelWeight 2)
  let Q (n : ℕ) : Set RealFrameAmbient := (fun z => ampLp (W (amplitude c.hbar z))) '' E n
  let S (n : ℕ) : Set RealFrameAmbient := {u | ∃ s ∈ Icc (-(n:ℝ)) (n:ℝ), ∃ f : Amp,
    Amplitude f ∧ ampLp f ∈ Q n ∧ ampLp (s • f) = u}
  let D (n : ℕ) : Set RealFrameAmbient := {u | ∃ l ∈ Icc (1:ℝ) (n:ℝ), ∃ f : Amp,
    Amplitude f ∧ Amplitude (W f) ∧ ampLp (W f) ∈ S n ∧ ampLp (W (dilate l f)) = u}
  have hD (n : ℕ) : TotallyBounded (D n) :=
    broad_compact_dilation (broad_compact_smul (hTotal n) (n:ℝ)) (n:ℝ)
  refine ⟨fun n => {0} ∪ D n, fun n => (totallyBounded_singleton (0 : RealFrameAmbient)).union (hD n),
    fun _ => Or.inl rfl, ?_⟩
  intro L b hSignal z
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hCover z)
  have hb : Tendsto b atTop (𝓝 0) := hSignal.2.mono_right nhdsWithin_le_nhds
  have hAbs : Tendsto (fun i => |b i|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  filter_upwards [hSignal.1.eventually_ge_atTop 1, hSignal.1.eventually_ge_atTop (k:ℝ),
    hAbs.eventually_lt_const zero_lt_one] with i hl hi hSmall
  let l := L i
  let n := ⌈l⌉₊
  let s := l*b i
  let f := amplitude c.hbar z
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hfWeight : Amplitude (W f) := weighted_amplitude_valid 2 c.quantum z
  have hIndex : k ≤ n := Nat.cast_le.mp (hi.trans (Nat.le_ceil l))
  have hBound : |s| ≤ (n:ℝ) := by
    dsimp only [s]
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hl : 0 ≤ l)]
    exact (mul_le_of_le_one_right (zero_le_one.trans hl) hSmall.le).trans (Nat.le_ceil l)
  have hWeightEq : W (s • f) = s • W f := weightAmp_real_smul _ _ _
  have hScaledWeight : Amplitude (W (s • f)) := by
    rw [hWeightEq]
    exact line_valid hfWeight s
  refine Or.inr ⟨l, ⟨hl, Nat.le_ceil l⟩, s • f, line_valid hf s, hScaledWeight, ?_, ?_⟩
  · exact ⟨s, abs_le.mp hBound, W f, hfWeight,
      mem_image_of_mem _ (hk n hIndex), congrArg ampLp hWeightEq.symm⟩
  · change ampLp (W (dilate l (s • f))) = ampLp (W (dilate l (l • (b i • f))))
    rw [smul_smul]

end QG.Scalar.Dynamics.Radiation
