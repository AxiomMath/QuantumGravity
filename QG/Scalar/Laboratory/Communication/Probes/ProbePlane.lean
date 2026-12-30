import QG.Scalar.Laboratory.Communication.Probes.ProbeCross
import QG.Boson.Removal.Pair

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral
open private realPlane_memLp from QG.Boson.Removal.Pair.Plane

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def Represents (P : WickForm) (L : Spins 3 → MomentumPair → ℂ) : Prop :=
  (∀ i, MemLp (L i) 2 volume) ∧ ∀ u v : realFrameSpace,
    P.B u v = ∑ i, (∫ p, L i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re

def planes (L : Spins 3 → MomentumPair → ℂ) (F G : Amp) : ℂ :=
  ∑ i, ∫ p, realPlane (L i) p * F p.1 (i 1) * G p.2 (i 2)

private theorem plane_integrable {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    {f g : Space3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p : MomentumPair => realPlane L p * f p.1 * g p.2) volume := by
  let H (p : MomentumPair) := f p.1 * g p.2
  have hH : MemLp H 2 volume := by
    have hm : AEStronglyMeasurable H volume :=
      hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq_norm hm, Measure.volume_eq_prod]
    simpa only [H, Complex.norm_mul, mul_pow] using
      (hf.integrable_norm_pow (by decide)).mul_prod (hg.integrable_norm_pow (by decide))
  refine ((realPlane_memLp hL).integrable_mul hH).congr (Eventually.of_forall fun p => ?_)
  change realPlane L p * (f p.1 * g p.2) = realPlane L p * f p.1 * g p.2
  exact (mul_assoc _ _ _).symm

private theorem planes_add_smul_left {L : Spins 3 → MomentumPair → ℂ}
    (hL : ∀ i, MemLp (L i) 2 volume) {F G H : Amp}
    (hF : Amplitude F) (hG : Amplitude G) (hH : Amplitude H) (z : ℂ) :
    planes L (F + z • G) H = planes L F H + z * planes L G H := by
  unfold planes
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hEq :
      (fun p : MomentumPair => realPlane (L i) p * (F + z • G) p.1 (i 1) * H p.2 (i 2)) =
        fun p => realPlane (L i) p * F p.1 (i 1) * H p.2 (i 2) +
          z * (realPlane (L i) p * G p.1 (i 1) * H p.2 (i 2)) := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq, integral_add (plane_integrable (hL i) (hF.1 (i 1)) (hH.1 (i 2)))
    ((plane_integrable (hL i) (hG.1 (i 1)) (hH.1 (i 2))).const_mul z), integral_const_mul]

private theorem planes_add_smul_right {L : Spins 3 → MomentumPair → ℂ}
    (hL : ∀ i, MemLp (L i) 2 volume) {F G H : Amp}
    (hF : Amplitude F) (hG : Amplitude G) (hH : Amplitude H) (z : ℂ) :
    planes L F (G + z • H) = planes L F G + z * planes L F H := by
  unfold planes
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hEq :
      (fun p : MomentumPair => realPlane (L i) p * F p.1 (i 1) * (G + z • H) p.2 (i 2)) =
        fun p => realPlane (L i) p * F p.1 (i 1) * G p.2 (i 2) +
          z * (realPlane (L i) p * F p.1 (i 1) * H p.2 (i 2)) := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq, integral_add (plane_integrable (hL i) (hF.1 (i 1)) (hG.1 (i 2)))
    ((plane_integrable (hL i) (hF.1 (i 1)) (hH.1 (i 2))).const_mul z), integral_const_mul]

private theorem planes_frame {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}
    (h : Represents P L) (u v : realFrameSpace) :
    planes L (frameRep u) (frameRep v) = (P.B u v : ℂ) := by
  rw [h.2 u v, Complex.ofReal_sum, planes]
  exact Finset.sum_congr rfl fun i _ => realPlane_eval (h.1 i) u v (i 1) (i 2)

theorem Represents.amount {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}
    (h : Represents P L) (a b : Amp) (z : ℂ) :
    let F := frameRep (shift a) + z • frameRep (shift b)
    quadratic_amount P a b z = planes L F F := by
  intro F
  let A := frameRep (shift a)
  let B := frameRep (shift b)
  have hA : Amplitude A := (frameRep_real _).1
  have hB : Amplitude B := (frameRep_real _).1
  change _ = planes L (A + z • B) (A + z • B)
  rw [planes_add_smul_left h.1 hA hB (amplitude_add hA (amplitude_smul z hB)) z,
    planes_add_smul_right h.1 hA hA hB z, planes_add_smul_right h.1 hB hA hB z]
  simp only [A, B, planes_frame h, quadratic_amount]
  rw [P.symm (shift b) (shift a)]
  ring

theorem Represents.cross {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}
    (h : Represents P L) (d a b : Amp) (z : ℂ) :
    let F := frameRep (shift a) + z • frameRep (shift b)
    single P d a b z = planes L F (frameRep (shift (Complex.I • d))) := by
  intro F
  change _ = planes L (frameRep (shift a) + z • frameRep (shift b))
    (frameRep (shift (Complex.I • d)))
  rw [planes_add_smul_left h.1 (frameRep_real _).1 (frameRep_real _).1 (frameRep_real _).1 z,
    planes_frame h, planes_frame h, single]

end QG.Scalar.Measurements.Laboratory.ProbeTerm
