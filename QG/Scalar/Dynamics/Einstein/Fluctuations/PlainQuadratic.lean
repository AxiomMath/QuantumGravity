import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainPlane
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointPair
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalGenerators

/-! The physical quadratic at a general fitted centre. The occupation part
of the incident graph pays for the two contractions, even for centres with
only the undifferentiated amplitude norm at low frequency. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Removal Fields
open private integral_firstLeg from QG.Boson.Removal.Spin
open private frame_normAmp from QG.Boson.SpinForm

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants}

theorem plain_quadratic_control (A : Shear c) (S : Sectors H) (B : WhiteBasis) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ {f : Amp}, Amplitude f →
      (A.form (shift f)).quadraticPart.GraphControl S B (S.jointEnergy c.hbar 1)
        (fun m => C m * normAmp f) := by
  obtain ⟨J, K, hJ, hMeas, _, hKernel, _, hZero, hEval⟩ := rareReturn_supported_shear A
  choose C hC hReal using fun m => realizes_joint_plane S c.quantum m
  choose D hD hPlane using fun m : ℕ => plain_plane_price A.cut hJ (m+1)
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => 3 * n * C m * D m * 2, fun m => by positivity [hC m, hD m], ?_⟩
  intro f hf m
  let d := shift f
  let F (i : Spins 3) := firstLeg (i 0) (fun k => K k i) (frameRep d)
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ p, F i p * frameRep u p.1 (i 1) *
    frameRep v p.2 (i 2)).re : ℂ)
  have hSum (u v : realFrameSpace) : (∑ i, W i u v) = (A.A d u v : ℂ) := by
    rw [hEval, Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [W, F, integral_firstLeg]
  have hN : 0 ≤ normAmp f := Real.sqrt_nonneg _
  let G := graphInverse (S.jointEnergy c.hbar 1)
  have hW (i : Spins 3) : Realizes S G m
      (fun u v => W i u u + -2 * W i u v + W i v v) (C m * (D m * (2 * normAmp f))) := by
    obtain ⟨hF, hCost, hNorm⟩ := hPlane m (hMeas i) (fun k => hKernel k i)
      (fun k => hZero k i) (i 0) (frameRep_real d).1
    refine hReal m (i 1) (i 2) (F i) _ (by positivity [hD m])
      hF hCost (hNorm.trans ?_)
    rw [frame_normAmp]
    exact pow_le_pow_left₀ (mul_nonneg (hD m).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (shift_bound hf) (hD m).le) _
  have h := (realizes_sum (fun i : Spins 3 => hW i)).smul (-3)
  simp only [norm_neg, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  let P := (A.form d).quadraticPart
  have hPrice : 3 * ((Fintype.card (Spins 3) : ℝ) * (C m * (D m * (2 * normAmp f)))) =
      3 * n * C m * D m * 2 * normAmp f := by unfold n; ring
  rw [hPrice] at h
  have hE := S.jointScale c.quantum zero_le_one
  refine extend_realization (X := P.stoneSpectrum S B) c.quantum hE.nonnegative
    (hE.core zero_le_one) h ?_
  intro v
  obtain ⟨y, hy, hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  have hB (s t : realFrameSpace) : P.B s t = 3 * A.A d s t := A.form_B _ _ _
  rw [hCoeff]
  simp only [show P.r = 0 from rfl, show P.L = 0 from rfl, zero_apply, Complex.ofReal_zero,
    mul_zero, sub_zero, zero_sub, hB, Finset.sum_add_distrib, ← Finset.mul_sum, hSum,
    map_sub, sub_apply]
  rw [A.swap₂ d v u]
  push_cast
  ring

end QG.Scalar.Dynamics.Einstein
