import QG.Scalar.Fields.Newton.Activation.NewtonJetColumn

/-! Real linear operations on the displaced Taylor column and its graph bounds. -/

noncomputable section

namespace QG.Scalar.Fields.NewtonJetBounds

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {J : Spectrum H}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)

variable {V : Unitary H H} {T S : Op H} {L b c C D : ℝ}
variable {U Q R X Y Z : Module.End ℂ (movingEnergyCore J)}

/-- A larger common price still bounds the same displaced column. -/
theorem mono (ht : NewtonJetBounds (J := J) V T L b U Q R C) (h : C ≤ D) :
    NewtonJetBounds (J := J) V T L b U Q R D :=
  ⟨ht.op.trans h, ht.scalar.trans h,
    fun m hm => movingCoreBound_mono h (ht.linear m hm),
    fun m hm => movingCoreBound_mono h (ht.quadratic m hm),
    fun m hm => movingCoreBound_mono h (ht.cubic m hm),
    fun v => (ht.error v).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

/-- Columns at the same scale and displacement add with the sum of their prices. -/
theorem add (ht : NewtonJetBounds (J := J) V T L b U Q R C)
    (hs : NewtonJetBounds (J := J) V S L c X Y Z D) :
    NewtonJetBounds (J := J) V (T+S) L (b+c) (U+X) (Q+Y) (R+Z) (C+D) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add ht.op hs.op),
    (abs_add_le _ _).trans (add_le_add ht.scalar hs.scalar),
    fun m hm => movingCoreBound_add (ht.linear m hm) (hs.linear m hm),
    fun m hm => movingCoreBound_add (ht.quadratic m hm) (hs.quadratic m hm),
    fun m hm => movingCoreBound_add (ht.cubic m hm) (hs.cubic m hm), ?_⟩
  have hColumn : newtonJetColumn L (b+c) (U+X) (Q+Y) (R+Z) =
      newtonJetColumn L b U Q R + newtonJetColumn L c X Y Z := by
    simp only [newtonJetColumn, Complex.ofReal_add, add_smul, smul_add]
    abel
  intro v
  rw [hColumn]
  simp only [add_apply, LinearMap.add_apply, Submodule.coe_add,
    map_add, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ht.error v) (hs.error v))

/-- Real scaling changes the price by the absolute value of the scalar. -/
theorem smul (ht : NewtonJetBounds (J := J) V T L b U Q R C) (a : ℝ) :
    NewtonJetBounds (J := J) V (a • T) L (a*b) ((a : ℂ) • U) ((a : ℂ) • Q) ((a : ℂ) • R)
      (|a| * C) := by
  have hScale {F : CoreEnd} {m n : ℕ} (hF : movingCoreBound F m n C) :
      movingCoreBound ((a : ℂ) • F) m n (|a| * C) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using movingCoreBound_smul (a : ℂ) hF
  refine ⟨?_, ?_, fun m hm => hScale (ht.linear m hm),
    fun m hm => hScale (ht.quadratic m hm), fun m hm => hScale (ht.cubic m hm), ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ht.op (abs_nonneg a)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht.scalar (abs_nonneg a)
  · have hColumn : newtonJetColumn L (a*b) ((a : ℂ) • U) ((a : ℂ) • Q) ((a : ℂ) • R) =
        (a : ℂ) • newtonJetColumn L b U Q R := by
      simp only [newtonJetColumn, Complex.ofReal_mul, smul_add, smul_smul]
      rw [mul_comm (((L⁻¹ : ℝ) : ℂ)) (a : ℂ),
        mul_comm (((L⁻¹ : ℝ) : ℂ)^2) (a : ℂ), mul_comm (((L⁻¹ : ℝ) : ℂ)^3) (a : ℂ)]
    intro v
    rw [hColumn, smul_apply, ← Complex.coe_smul a (T (V v.val)),
      LinearMap.smul_apply, Submodule.coe_smul, map_smul, ← smul_sub, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.error v) (abs_nonneg a)

/-- The constant scalar column has zero higher coefficients and zero error. -/
theorem const (V : Unitary H H) (L b : ℝ) :
    NewtonJetBounds (J := J) V (b • 1) L b 0 0 0 |b| := by
  have hZero (m n : ℕ) : movingCoreBound (0 : CoreEnd) m n |b| := by
    intro v
    simp only [LinearMap.zero_apply, map_zero, norm_zero]
    positivity
  refine ⟨?_, le_rfl, fun m _ => hZero m _, fun m _ => hZero m _, fun m _ => hZero m _, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg b) ContinuousLinearMap.norm_id_le
  · have hColumn : newtonJetColumn L b (0 : CoreEnd) 0 0 = (b : ℂ) • 1 := by
      simp [newtonJetColumn]
    intro v
    rw [hColumn, smul_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_smul, map_smul, Complex.coe_smul]
    change ‖b • V v.val - b • V v.val‖ ≤ _
    rw [sub_self, norm_zero]
    positivity

/-- The scalar coefficient acts on every graph order with no loss. -/
theorem scalar_graph (ht : NewtonJetBounds (J := J) V T L b U Q R C) (m : ℕ) :
    movingCoreBound ((b : ℂ) • (1 : CoreEnd)) m m C := by
  intro v
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht.scalar (norm_nonneg _)

end QG.Scalar.Fields.NewtonJetBounds
