import QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! Equivariance of the position read under physical translations of the
Fock vector and all forty position labels. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open private QG.Scalar.Laboratory.labelSectors QG.Scalar.Laboratory.splitHigh_pull QG.Scalar.Laboratory.positionRow_integrable
  from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private positionRow_add frameTranslationPhase
  from QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation
open private Scattering.fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

local notation "S" => physicalS j

private def shiftHeadPhase (c : Constants) (j : ℕ) (a : Space3) (p : Forty) : ℂ :=
  cis (-(physicalS j * c.length * ∑ i, ⟪p i, a⟫_ℝ))

private theorem shift_append_character (a : Space3) (p : Forty) {m : ℕ} (k : Shell m) :
    character c.hbar (0, (S * c.length) • a) (freeTotal c.hbar (Fin.append p k)) =
      shiftHeadPhase c j a p * character c.hbar (0, (S * c.length) • a) (freeTotal c.hbar k) := by
  have hHead : ⟪(S * c.length) • a, ∑ i, c.hbar • p i⟫_ℝ =
      c.hbar * (S * c.length * ∑ i, ⟪p i, a⟫_ℝ) := by
    simp only [inner_sum, Finset.mul_sum, real_inner_smul_right, real_inner_smul_left, real_inner_comm a]
  rw [character, character]
  simp only [freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    zero_mul, zero_sub, inner_add_right, hHead, neg_add, add_div, neg_div,
    mul_div_cancel_left₀ _ c.quantum.ne', shiftHeadPhase, cis,
    Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem shiftOrigin_wave (a : Space3) (v : x.H.E) (m : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave m (shiftOrigin x S a v) k =
      character c.hbar (0, (S * c.length) • a) (freeTotal c.hbar k) • x.F.wave m v k :=
  Scattering.fock_charge_bounded_wave x.F (charBB c.hbar (0, (S * c.length) • a)) v m

private theorem wave_selected_shift (D : Labels x j) (a : Space3) (v : x.H.E) (m : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave m (D.U (shiftOrigin x S a v)) k =
      character c.hbar (0, (S * c.length) • a) (freeTotal c.hbar k) • x.F.wave m (D.U v) k := by
  filter_upwards [D.selects m (shiftOrigin x S a v), D.selects m v, shiftOrigin_wave (j := j) a v m]
    with k hShift hSelected hWave
  funext i
  rw [hShift i, Pi.smul_apply, hSelected i, hWave, Pi.smul_apply]
  split_ifs <;> simp

private theorem momentum_shift (D : Labels x j) (a : Space3) (v : x.H.E) :
    D.momentum (shiftOrigin x S a v) =ᵐ[volume]
      fun p => shiftHeadPhase c j a p • shiftOrigin x S a (D.momentum v p) := by
  have hSector (m : ℕ) : ∀ᵐ p : Forty ∂volume,
      x.F.wave m (D.momentum (shiftOrigin x S a v) p) =ᵐ[volume]
        x.F.wave m (shiftHeadPhase c j a p • shiftOrigin x S a (D.momentum v p)) := by
    filter_upwards [(D.reads (shiftOrigin x S a v)).2.2 m, (D.reads v).2.2 m,
      QG.Scalar.Laboratory.splitHigh_pull (wave_selected_shift D a v (40 + m))] with p hOut hIn hSelected
    filter_upwards [hOut, hIn, hSelected, shiftOrigin_wave (j := j) a (D.momentum v p) m,
      (QG.Scalar.Laboratory.labelSectors x).wave_smul m (shiftHeadPhase c j a p) (shiftOrigin x S a (D.momentum v p))]
      with k hOut hIn hSelected hShift hSmul
    simp only [QG.Scalar.Laboratory.labelSectors] at hSmul
    rw [hOut, hSmul, Pi.smul_apply, hShift, hIn]
    funext i
    simp only [splitHigh, Pi.smul_apply]
    split_ifs
    · rw [hSelected, Pi.smul_apply, shift_append_character]
      simp only [smul_eq_mul]
      ring
    · simp
  exact (ae_all_iff.mpr hSector).mono fun p hp => (QG.Scalar.Laboratory.labelSectors x).ext hp

/-- Translating the Fock input and all forty position labels translates
the position read by the same physical shift on the remaining sector. -/
theorem atFrame_shift (D : ScalarModel.Lab.Labels x j) (a : Space3) (v : x.H.E) (X : Forty) :
    D.atFrame (shiftOrigin x S a v) (X + (fun _ => a)) = shiftOrigin x S a (D.atFrame v X) := by
  unfold Labels.atFrame
  rw [← (shiftOrigin x S a).integral_comp_comm (QG.Scalar.Laboratory.positionRow_integrable D v X)]
  apply integral_congr_ae
  filter_upwards [momentum_shift D a v] with p hp
  have hCancel : frameTranslationPhase c j (fun _ => a) p * shiftHeadPhase c j a p = 1 := by
    simp only [frameTranslationPhase, shiftHeadPhase, cis, ← Complex.exp_add, ← mul_add,
      ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [hp, positionRow_add, map_smul, smul_smul, mul_assoc, hCancel, mul_one]

end QG.Scalar.Measurements.Laboratory
