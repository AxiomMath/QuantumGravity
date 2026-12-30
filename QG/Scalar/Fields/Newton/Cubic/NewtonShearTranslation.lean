import QG.Boson.Shear
import QG.Boson.LabelBounds

/-! The spatial translation direction annihilates the cubic shear. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson

set_option maxHeartbeats 800000 in
/-- The momentum multiplier commutes with the real shift and the three
weighted slots cancel on the zero-total-momentum plane. -/
theorem newton_shear_translation {c : Constants} (A : Shear c) {f : Amp}
    (hf : Amplitude f) (j : Fin 3)
    (hfw : Amplitude (weightAmp (fun k : Space3 => c.hbar * k j) f)) :
    A.A (shift f) (shift f)
      (shift (Complex.I • weightAmp (fun k : Space3 => c.hbar * k j) f)) = 0 := by
  let w (k : Space3) := c.hbar * k j
  let d : Amp := Complex.I • weightAmp w f
  let m (k : Space3) := Complex.I * (w k : ℂ)
  let u := shift f
  let v := shift d
  let F := shiftAmp f
  let G : Amp := fun k => m k • F k
  have hd : Amplitude d := amplitude_smul _ hfw
  have hm (k : Space3) : conj (m (-k)) = m k := by
    simp [m, w, PiLp.neg_apply]
  have hrotate (k : Space3) (a : Component) : rotateScalar d k a = m k * rotateScalar f k a := by
    by_cases ha : a = sc <;>
      simp [d, m, weightAmp, rotateScalar, signAmp, undoScalar, ha] <;> ring
  have hshift : shiftAmp d = G := by
    funext k a
    simp only [G, F, shiftAmp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, realMate,
      hrotate, map_mul, hm]
    ring
  have hrepF : frameRep u =ᵐ[volume] F := shift_rep hf
  have hrepG : frameRep v =ᵐ[volume] G :=
    (shift_rep hd).trans (EventuallyEq.of_eq hshift)

  let T (a : Spins 3) (f₁ f₂ f₃ : Amp) :=
    spinTriple (a 0) (a 1) (a 2) (fun k => A.K k a) f₁ f₂ f₃
  have hF : Amplitude F := (shift_real hf).1
  have hG : Amplitude G := hshift ▸ (shift_real hd).1
  have hIntegrable (a : Spins 3) {f₁ f₂ f₃ : Amp}
      (h₁ : Amplitude f₁) (h₂ : Amplitude f₂) (h₃ : Amplitude f₃) :
      Integrable (T a f₁ f₂ f₃) :=
    spinTriple_integrable (a 0) (a 1) (a 2) (A.measurable a)
      ((shellMajorant_mem A.cut.first).const_mul A.C) (fun k => A.bound k a 1) h₁ h₂ h₃
  have hMomentum (p : Space3 × Space3) :
      m p.1 + m p.2 + m (-p.1 - p.2) = 0 := by
    simp only [m, w, PiLp.sub_apply, PiLp.neg_apply, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_neg]
    ring

  have hIntegral (a : Spins 3) :
      (∫ p, T a (frameRep v) (frameRep u) (frameRep u) p) +
        (∫ p, T a (frameRep u) (frameRep v) (frameRep u) p) +
        (∫ p, T a (frameRep u) (frameRep u) (frameRep v) p) = 0 := by
    have hcongr {f₁ f₂ f₃ g₁ g₂ g₃ : Amp}
        (h₁ : f₁ =ᵐ[volume] g₁) (h₂ : f₂ =ᵐ[volume] g₂)
        (h₃ : f₃ =ᵐ[volume] g₃) :
        (∫ p, T a f₁ f₂ f₃ p) = ∫ p, T a g₁ g₂ g₃ p :=
      integral_congr_ae (spinTriple_congr_ae (a 0) (a 1) (a 2) (fun k => A.K k a) h₁ h₂ h₃)
    rw [hcongr hrepG hrepF hrepF, hcongr hrepF hrepG hrepF, hcongr hrepF hrepF hrepG]
    have h₁ := hIntegrable a hG hF hF
    have h₂ := hIntegrable a hF hG hF
    have h₃ := hIntegrable a hF hF hG
    have h₁₂ : Integrable (fun p => T a G F F p + T a F G F p) := h₁.add h₂
    rw [← integral_add h₁ h₂, ← integral_add h₁₂ h₃,
      ← integral_zero (α := Space3 × Space3) (G := ℂ)]
    apply integral_congr_ae
    refine .of_forall fun p => ?_
    change T a G F F p + T a F G F p + T a F F G p = 0
    calc
      _ = (m p.1 + m p.2 + m (-p.1 - p.2)) * T a F F F p := by
        simp only [T, spinTriple, G, Pi.smul_apply, smul_eq_mul]
        ring
      _ = 0 := by rw [hMomentum, zero_mul]

  have hsum : A.A v u u + A.A u v u + A.A u u v = 0 := by
    rw [A.eval v u u, A.eval u v u, A.eval u u v]
    simp only [← Complex.add_re]
    change ((∑ a : Spins 3, ∫ p, T a (frameRep v) (frameRep u) (frameRep u) p) +
      (∑ a : Spins 3, ∫ p, T a (frameRep u) (frameRep v) (frameRep u) p) +
      (∑ a : Spins 3, ∫ p, T a (frameRep u) (frameRep u) (frameRep v) p)).re = 0
    simp only [← Finset.sum_add_distrib, hIntegral, Finset.sum_const_zero, Complex.zero_re]
  rw [A.swap₁ v u u, A.swap₂ u v u] at hsum
  change A.A u u v = 0
  linarith

end QG.Scalar.Fields
