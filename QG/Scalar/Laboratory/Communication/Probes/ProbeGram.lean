import QG.Scalar.Laboratory.Communication.Probes.ProbeCurve
import QG.Scalar.Laboratory.Communication.Probes.ProbeLine

/-! Polarization of the physical Wick correction. All four
graph values are those of the original maximal Stone spectra. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

def symbol (X Y : ProbeTerm) (f g : Amp) : ℂ :=
  X.coefficient Y ((1/2 : ℂ) • (f + g)) ((Complex.I / 2) • (f - g)) Complex.I

variable {X Y : ProbeTerm} {A : Shear c} {S : Sectors H} {B : WhiteBasis}
    {q r : H.E} {f g : Amp} {u v u₀ v₀ : H.E}

theorem gram (hX : X.HasOrbit A S B q) (hY : Y.HasOrbit A S B r)
    (hf : Amplitude f) (hg : Amplitude g)
    (hu : Graph (X.spectrum A S B).operator (S.expVec f) u)
    (hv : Graph (Y.spectrum A S B).operator (S.expVec g) v) :
    ⟪u,v⟫_ℂ = (⟪q,r⟫_ℂ + X.symbol Y f g) * Complex.exp (pairAmp f g) := by
  let a := (1/2 : ℂ) • (f + g)
  let b := (Complex.I / 2) • (f - g)
  obtain ⟨ha,hb,hf',hg'⟩ : Amplitude a ∧ Amplitude b ∧
      a + conj Complex.I • b = f ∧ a + Complex.I • b = g := line_labels hf hg
  obtain ⟨U,hU,hUX⟩ := curve hX ha hb
  obtain ⟨V,hV,hVY⟩ := curve hY ha hb
  have hE := coherent_line S ha hb
  have hPoly : Differentiable ℂ (fun z => ⟪q,r⟫_ℂ + X.coefficient Y a b z) :=
    differentiable_const _ |>.add (X.coefficient_diff Y a b)
  have hDiag (t : ℝ) :
      ⟪U (conj (t : ℂ)), V t⟫_ℂ =
        (⟪q,r⟫_ℂ + X.coefficient Y a b t) *
          ⟪S.expVec (a + conj (t : ℂ) • b), S.expVec (a + (t : ℂ) • b)⟫_ℂ := by
    have ht := amplitude_add ha (amplitude_smul (t : ℂ) hb)
    rw [Complex.conj_ofReal, X.coefficient_real Y ha hb, S.coherent_pair ht ht,
      (hUX t).2.gram (hVY t).2, add_assoc]
  have he := line_ext (inner_line hU hV) (hPoly.mul (inner_line hE hE)) hDiag Complex.I
  have h1 := (hUX (conj Complex.I)).1
  have h2 := (hVY Complex.I).1
  rw [hf'] at h1
  rw [hg'] at h2
  rw [Pi.mul_apply, graphUnique h1 hu, graphUnique h2 hv, hf', hg', S.coherent_pair hf hg] at he
  exact he

/-- With a quadratic factor the one-particle term vanishes on the vacuum.
The subtraction cancels the entire degree-zero coefficient. -/
theorem sub_vacuum (X Y : ProbeTerm) (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    (h0 : X.direction 0 =ᵐ[volume] 0 ∨ Y.direction 0 =ᵐ[volume] 0)
    (hf : Amplitude f) (hg : Amplitude g)
    (hu : Graph (X.spectrum A S B).operator (S.expVec f) u)
    (hv : Graph (Y.spectrum A S B).operator (S.expVec g) v)
    (hu₀ : Graph (X.spectrum A S B).operator S.vac u₀)
    (hv₀ : Graph (Y.spectrum A S B).operator S.vac v₀) :
    ⟪u,v⟫_ℂ - ⟪u₀,v₀⟫_ℂ * Complex.exp (pairAmp f g) =
      X.symbol Y f g * Complex.exp (pairAmp f g) := by
  obtain ⟨q,hq⟩ := X.orbit A S B
  obtain ⟨r,hr⟩ := Y.orbit A S B
  obtain ⟨u',hu',huO⟩ := hq 0 zero_amplitude
  obtain ⟨v',hv',hvO⟩ := hr 0 zero_amplitude
  have hDir : pairAmp (X.direction 0) (Y.direction 0) = 0 := by
    rcases h0 with h | h
    · rw [realFrame_pair_congr h EventuallyEq.rfl]
      simp [pairAmp]
    · rw [realFrame_pair_congr EventuallyEq.rfl h]
      simp [pairAmp]
  have hvac : ⟪u₀,v₀⟫_ℂ = ⟪q,r⟫_ℂ := by
    rw [graphUnique hu₀ hu', graphUnique hv₀ hv', huO.gram hvO, hDir, X.amount_zero]
    simp [pairAmp]
  rw [gram hq hr hf hg hu hv, hvac, add_mul, add_sub_cancel_left]

end QG.Scalar.Measurements.Laboratory.ProbeTerm
