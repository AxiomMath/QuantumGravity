import QG.Scalar.Laboratory.Communication.Probes.ProbeLine
import QG.Boson.Removal.Pair

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def polarShift (f g : Amp) : Amp := fun k i =>
  Complex.I * (legPhase true i * conj (f (-k) i) - legPhase false i * g k i)

private theorem shiftAmp_legs (f : Amp) (k : Space3) (i : Component) :
    shiftAmp f k i =
      Complex.I * (legPhase true i * conj (f (-k) i) - legPhase false i * f k i) := by
  by_cases hi : i = sc <;>
    simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, legPhase, hi, map_mul,
      Complex.conj_I] <;> ring

theorem polarShift_eq {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let a := (1/2 : ℂ) • (f+g)
    let b := (Complex.I/2) • (f-g)
    frameRep (shift a) + Complex.I • frameRep (shift b) =ᵐ[volume] polarShift f g := by
  intro a b
  have ha : Amplitude a := amplitude_smul _ (amplitude_add hf hg)
  have hb : Amplitude b := amplitude_smul _ (amplitude_sub hf hg)
  filter_upwards [shift_rep ha, shift_rep hb] with k hA hB
  funext i
  change frameRep (shift a) k i + Complex.I * frameRep (shift b) k i = polarShift f g k i
  rw [congrFun hA i, congrFun hB i, shiftAmp_legs, shiftAmp_legs,
    ← mul_assoc, ← pow_two, Complex.I_sq]
  simp only [a, b, polarShift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_mul, map_div₀, map_add, map_sub, map_one, map_ofNat, Complex.conj_I]
  ring

theorem quarterShift_eq {d : Amp} (hd : Amplitude d) :
    frameRep (shift (Complex.I • d)) =ᵐ[volume]
      fun k i => legPhase true i * conj (d (-k) i) + legPhase false i * d k i := by
  filter_upwards [shift_rep (amplitude_smul Complex.I hd)] with k h
  funext i
  rw [congrFun h i, shiftAmp_legs]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
  calc
    _ = -(Complex.I ^ 2) *
        (legPhase true i * conj (d (-k) i) + legPhase false i * d k i) := by ring
    _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]

end QG.Scalar.Measurements.Laboratory.ProbeTerm
