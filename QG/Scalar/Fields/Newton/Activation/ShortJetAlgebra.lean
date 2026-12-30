import QG.Scalar.Fields.Newton.Activation.ShortJets

/-! Linear operations on the simultaneous bounds for the signed clock.
Only the value at the displaced centre enters the moment estimate. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {J : Spectrum H} {L : ℝ} {m : ℕ}

theorem shortWeight_add (hL : 1 ≤ L) (v w : movingEnergyCore J) :
    shortWeight J L m (v+w) ≤ shortWeight J L m v + shortWeight J L m w := by
  simp only [shortWeight, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

theorem shortWeight_smul (a : ℝ) (v : movingEnergyCore J) :
    shortWeight J L m ((a : ℂ) • v) = |a| * shortWeight J L m v := by
  rw [shortWeight,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    shortWeight,mul_left_comm]

namespace ShortJets

variable {q : ℕ} {S : Sectors H} {c : Constants}
    {C D : ℝ} {f : Amp} {T Y : Op H} {t y : Amp → ℝ}

theorem congr (h : ShortJets q S c L f T t C) (e : t f = y f) :
    ShortJets q S c L f T y C := by
  refine ⟨h.1,fun m hm => ?_⟩
  rw [← e]
  exact h.2 m hm

theorem const (q : ℕ) (S : Sectors H) (c : Constants) (hL : 1 ≤ L) (f : Amp) (b : ℝ) :
    ShortJets q S c L f (b • 1) (fun _ => b) |b| := by
  refine ⟨hL,fun m _ => ⟨?_,le_rfl,?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg b) ContinuousLinearMap.norm_id_le
  · intro v
    have hb := mul_nonneg (abs_nonneg b) (shortWeight_nonneg hL (m+1) v)
    refine ⟨0,?_,?_⟩
    · rw [smul_apply,Submodule.coe_zero,map_zero,add_zero]
      let u := S.scaling L (S.displacement (L • f) v.val)
      change ‖b • u - b • u‖ ≤ _
      rwa [sub_self,norm_zero]
    · simpa only [shortWeight,map_zero,norm_zero,mul_zero] using hb

theorem add (h : ShortJets q S c L f T t C) (g : ShortJets q S c L f Y y D) :
    ShortJets q S c L f (T+Y) (t+y) (C+D) := by
  refine ⟨h.1,fun m hm => ?_⟩
  have hT := h.2 m hm
  have hY := g.2 m hm
  refine ⟨(norm_add_le _ _).trans (add_le_add hT.op hY.op),
    (abs_add_le _ _).trans (add_le_add hT.scalar hY.scalar),?_⟩
  intro v
  obtain ⟨w,e,b⟩ := hT.step v
  obtain ⟨z,r,d⟩ := hY.step v
  refine ⟨w+z,?_,?_⟩
  · simp only [add_apply,Pi.add_apply,add_smul,Submodule.coe_add,map_add,add_mul]
    rw [add_add_add_comm (t f • _) _ _ _, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add e r)
  · rw [add_mul]
    exact (shortWeight_add h.1 w z).trans (add_le_add b d)

theorem smul (h : ShortJets q S c L f T t C) (a : ℝ) :
    ShortJets q S c L f (a • T) (a • t) (|a| * C) := by
  refine ⟨h.1,fun m hm => ?_⟩
  have hT := h.2 m hm
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hT.op (abs_nonneg a)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hT.scalar (abs_nonneg a)
  · intro v
    obtain ⟨w,e,b⟩ := hT.step v
    refine ⟨(a:ℂ) • w,?_,?_⟩
    · rw [smul_apply,Pi.smul_apply,smul_eq_mul,← smul_smul,Submodule.coe_smul,map_smul,
        Complex.coe_smul,← smul_add,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left e (abs_nonneg a)
    · rw [shortWeight_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left b (abs_nonneg a)

theorem sub (h : ShortJets q S c L f T t C) (g : ShortJets q S c L f Y y D) :
    ShortJets q S c L f (T-Y) (t-y) (C+D) := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using h.add (g.smul (-1))

end ShortJets

end QG.Scalar.Fields
