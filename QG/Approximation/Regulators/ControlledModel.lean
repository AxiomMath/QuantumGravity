import QG.Approximation.Regulators.EnergyPowers
import QG.Approximation.Regulators.PolynomialInsertion

/-! Raw power bounds for an actual finite oscillator. Control the subtracted generator, the whole ground vector and both directions of the variational estimate. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n g s w u : ℕ} {b : HilbertBasis (Occupation n) ℂ H.E}
    {C R hbar δ : ℝ} {D : ℕ → ℝ} {T V : Entries n}
    {O W : ScalarModel.Oscillator H hbar g s}

structure ControlledModel (b : HilbertBasis (Occupation n) ℂ H.E) (w u : ℕ)
    (C : ℝ) (D : ℕ → ℝ) (T : Entries n) (O : ScalarModel.Oscillator H hbar g s) : Prop where
  entries : EntryOrder w u C T
  columns : MatrixColumns O.raw b T
  bound : |O.bottom| ≤ C
  powers : ∃ A : Spectrum H, A.operator = O.raw ∧ EnergyPowers b u D A

def groundBound (C : ℝ) (D : ℕ → ℝ) (p : ℕ) := D p * (1+C)^p

def bottomCost (n w u : ℕ) (C : ℝ) (D : ℕ → ℝ) :=
  sparseCost n w 0 * groundBound C D (0+u)

theorem EntryOrder.reverse (h : EntryOrder w u δ (T-V)) : EntryOrder w u δ (V-T) := by
  refine ⟨h.nonneg,fun i j hij => h.width i j ?_,fun i j => ?_⟩
  · simpa only [Pi.sub_apply,sub_ne_zero,ne_comm] using hij
  rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
  exact h.bound i j

theorem EntryOrder.translate (h : EntryOrder w u C T) {t c : ℝ} (ht : |t| ≤ c) :
    EntryOrder w u (C+c) (translateEntries T t) := by
  have hc := (abs_nonneg _).trans ht
  refine ⟨add_nonneg h.nonneg hc,translateEntries_shift _ h.width,fun i j => ?_⟩
  exact (translateEntries_bound t h.bound (fun i => one_le_pow₀ (shiftLevel_one i)) i j).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (pow_nonneg (shiftLevel_pos _).le _))

theorem EntryOrder.origins (h : EntryOrder w u δ (T-V)) {a c : ℝ} (hr : |a-c| ≤ R) :
    EntryOrder w u (δ+R) (translateEntries T a - translateEntries V c) := by
  have he : translateEntries T a - translateEntries V c = translateEntries (T-V) (a-c) := by
    funext i j
    by_cases hi : i = j
    · subst i
      simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
    simp only [Pi.sub_apply,translateEntries_ne _ _ hi]
  rw [he]
  exact h.translate hr

theorem lower_vacuum (O : ScalarModel.Oscillator H hbar g s) {x y : H.E} {a : ℝ}
    (hx : ‖x‖ = 1) (hy : Graph O.raw x y) : O.bottom - a ≤ ‖y - a • x‖ := by
  have hu := O.lower ⟨x,hy.choose⟩
  rw [hy.choose_spec,hx,one_pow,mul_one] at hu
  have he := (Complex.re_le_norm ⟪x,y - a • x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right,← Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    hx,RCLike.ofReal_one,one_pow,mul_one,Complex.sub_re,Complex.ofReal_re,one_mul,
    Complex.coe_smul] at he
  change O.bottom ≤ (⟪x,y⟫_ℂ).re at hu
  linarith

namespace ControlledModel

variable (h : ControlledModel b w u C D T O) (h' : ControlledModel b w u C D V W)
include h

theorem ground (p : ℕ) : InPower b p O.dyn.S.vacuum (groundBound C D p) := by
  obtain ⟨A,ha,hp⟩ := h.powers
  exact hp.eigen h.bound (by rw [ha]; exact O.attained) (Cutoffs.vacuumNorm _) p

theorem energy :
    ProductEnergy b w u (C+C) (fun p => D p * D p) (translateEntries T (-O.bottom)) O.dyn.energy := by
  obtain ⟨A,ha,hp⟩ := h.powers
  refine ⟨h.entries.translate (by rw [abs_neg]; exact h.bound),?_,hp.flow (κ := O.bottom) O.dyn.positive ?_⟩
  · have ht : MatrixColumns A.operator b T := ha.symm ▸ h.columns
    have he : (addSpectrum A (-O.bottom)).operator = O.dyn.energy.operator := by
      apply Recognition.graphExt
      intro x y
      have hh := addSpectrumGraph A (-O.bottom) x (y+O.bottom • x)
      rw [neg_smul,add_neg_cancel_right,ha] at hh
      exact hh.trans (O.shifted _ _).symm
    rw [← he]
    exact translateEntries_columns _ ht
  intro x y
  rw [ha]
  exact O.shifted _ _

include h'

theorem lower (he : EntryOrder w u δ (T-V)) :
    O.bottom-W.bottom ≤ bottomCost n w u C D * δ := by
  obtain ⟨A,ha,_⟩ := h.powers
  obtain ⟨B,hb,_⟩ := h'.powers
  have ha' : MatrixColumns A.operator b T := ha.symm ▸ h.columns
  have hb' : MatrixColumns B.operator b V := hb.symm ▸ h'.columns
  have hv := h'.ground (0+u)
  obtain ⟨y,hy,_⟩ := h.entries.action ha' hv
  have hz := he.difference ha' hb' hv hy (hb.symm ▸ W.attained)
  rw [ha] at hy
  exact (lower_vacuum O (Cutoffs.vacuumNorm _) hy).trans
    (hz.norm.trans_eq (by unfold bottomCost; ring))

theorem bottoms (he : EntryOrder w u δ (T-V)) :
    |O.bottom-W.bottom| ≤ bottomCost n w u C D * δ :=
  abs_sub_le_iff.mpr ⟨h.lower h' he,h'.lower h he.reverse⟩

theorem close (he : EntryOrder w u δ (T-V)) :
    CloseEnergy b w u (C+C) (fun p => D p * D p) ((1 + bottomCost n w u C D) * δ)
      (translateEntries T (-O.bottom)) (translateEntries V (-W.bottom)) O.dyn.energy W.dyn.energy := by
  rw [add_mul,one_mul]
  exact ⟨h.energy,h'.energy,he.origins (by rw [neg_sub_neg,abs_sub_comm]; exact h.bottoms h' he)⟩

end ControlledModel
end QG.Approximation
