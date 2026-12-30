import QG.Scalar.Dynamics.Radiation.SoftModes.BroadHessian

/-! Closure of the displacement commutator identity on the joint energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}

set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

private theorem pairAmp_im_real_smul_right (a : ℝ) (f g : Amp) :
    (pairAmp f (a • g)).im = a * (pairAmp f g).im := by
  simp only [← Complex.coe_smul, pair_smul_right, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

namespace BroadHessian

theorem zero (c : Constants) (f : Amp) : BroadHessian c f 0 0 := by
  refine ⟨0, BroadLine.zero c, ?_⟩
  intro D _
  simp [pairAmp]

theorem add {f g q : Amp} {A B : EndJ} (hf : Amplitude f)
    (h : BroadHessian c f g A) (h' : BroadHessian c f q B) :
    BroadHessian c f (g + q) (A + B) := by
  obtain ⟨R, hg, hA⟩ := h
  obtain ⟨S, hq, hB⟩ := h'
  refine ⟨R + S, hg.add hq, ?_⟩
  intro D hD
  rw [add_mul, hA D hD, hB D hD, ← mul_add,
    pair_add_right hg.amplitude hq.amplitude hf, Complex.add_im, Complex.ofReal_add, add_smul]
  congr 1
  abel

theorem smul {f g : Amp} {A : EndJ} (h : BroadHessian c f g A) (a : ℝ) :
    BroadHessian c f (a • g) ((a : ℂ) • A) := by
  obtain ⟨R, hg, hA⟩ := h
  refine ⟨(a : ℂ) • R, hg.smul a, ?_⟩
  intro D hD
  rw [pairAmp_im_real_smul_right, Complex.ofReal_mul, mul_smul,
    smul_mul_assoc, hA D hD, ← mul_smul_comm]
  simp only [smul_add]

theorem sum {f : Amp} (hf : Amplitude f) (I : Finset ℕ) {A : ℕ → EndJ} {g : ℕ → Amp}
    (h : ∀ i ∈ I, BroadHessian c f (g i) (A i)) :
    BroadHessian c f (∑ i ∈ I, g i) (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using BroadHessian.zero c f
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact BroadHessian.add hf (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end BroadHessian

theorem BroadLine.product {f p q : Amp} {A B : EndJ}
    (h : BroadLine c p A) (h' : BroadLine c q B) (hf : Amplitude f) :
    BroadHessian c f ((2 * (pairAmp f p).im) • q + (2 * (pairAmp f q).im) • p) (A * B) := by
  let α := 2 * (pairAmp f p).im
  let β := 2 * (pairAmp f q).im
  refine ⟨(α : ℂ) • B + (β : ℂ) • A, (h'.smul α).add (h.smul β), ?_⟩
  intro D hD
  have hPair : (pairAmp f (α • q + β • p)).im = α * β := by
    rw [pair_add_right (line_valid h'.amplitude α) (line_valid h.amplitude β) hf,
      Complex.add_im, pairAmp_im_real_smul_right, pairAmp_im_real_smul_right]
    dsimp only [α, β]
    ring
  have hDA : A * D = D * (A + (α : ℂ) • 1) := h.drift hf hD
  have hDB : B * D = D * (B + (β : ℂ) • 1) := h'.drift hf hD
  change (A * B) * D = D * (A * B + ((α : ℂ) • B + (β : ℂ) • A) +
    ((pairAmp f (α • q + β • p)).im : ℂ) • 1)
  rw [mul_assoc, hDB, ← mul_assoc, hDA, mul_assoc, hPair]
  congr 1
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    smul_add, smul_smul, Complex.ofReal_mul, mul_comm, add_assoc]

theorem BroadCharge.hessian {f p : Amp} {l B t : ℝ} {A R : EndJ}
    (h : BroadCharge c l B t p A R) (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    BroadHessian c f (Complex.I • weightAmp (newtonChargeWeight c l B t) f) A := by
  let w := newtonChargeWeight c l B t
  have hMeas := newtonChargeWeight_measurable c l B t
  have hCap := newtonChargeWeight_abs_le_cap c l B t
  have hAmp : Amplitude (Complex.I • weightAmp w f) :=
    amplitude_smul _ (weightAmp_of_bound hf hMeas (sq_nonneg (l*t)) hCap)
  have hWeighted (m : ℕ) : Amplitude (weightAmp (labelWeight m) (Complex.I • weightAmp w f)) := by
    have hEq : weightAmp (labelWeight m) (Complex.I • weightAmp w f) =
        Complex.I • weightAmp w (weightAmp (labelWeight m) f) := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEq]
    exact amplitude_smul _ (weightAmp_of_bound (hw m) hMeas (sq_nonneg (l*t)) hCap)
  obtain ⟨U, hU⟩ := broad_joint_line c hAmp hWeighted
  exact ⟨U, hU, fun _ hD => h.drift hf hw hD hU⟩

end QG.Scalar.Dynamics.Radiation
