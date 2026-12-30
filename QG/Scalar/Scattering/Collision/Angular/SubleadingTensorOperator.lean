import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorGram
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorWeight
import QG.Scalar.Scattering.Collision.Angular.SubleadingRepresentation
import QG.Scalar.Scattering.Collision.Angular.AngularSchur

/-! Ordered tensor-mode kernels with the actual edge and charge. The
transfer endpoints can be set to zero in every input and output integral. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_regular_transfer from QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier
open private regular_cosine from QG.Scalar.Scattering.Collision.Angular.SubleadingTensorGram

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

theorem subleadingTensorBorn_bound (c : Constants) (l a : Angle)
    (ha : subleadingAngle a l ∈ Ioo (0 : ℝ) 1) (i j : Hel) :
    ‖subleadingTensorBorn c l a i j‖ ≤ 2*Real.pi := by
  obtain ⟨h₁,h₂,hz⟩ := regular_cosine ha
  obtain ⟨x,y,hx,_,hf⟩ := subleadingTensorBorn_common_plane c l a h₁ h₂
  let f (p : Bool) (i : Hel) := mixedRestSpinMatrix p x y i.1 i.2
  have h (p : Bool) : ∑ i, f p i ^ 2 = 1 := by
    have hxy := mixedRestBorn_spin_orthonormal x y l.val hx
    cases p
    · exact hxy.2.1
    · exact hxy.1
  have hb (p : Bool) (k : Hel) : |f p k| ≤ 1 := by
    have h₀ : f p k^2 ≤ 1 := (Finset.single_le_sum (f := fun i => f p i ^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (h p)
    nlinarith [sq_abs (f p k)]
  have hm (p : Bool) : |f p i * f p j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd : |f true i * f true j - f false i * f false j| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hm true) (hm false)).trans_eq (by norm_num))
  rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos Real.pi_pos hz)]
  exact (mul_le_mul (mul_le_of_le_one_right Real.pi_pos.le (sub_le_self _ (sq_nonneg _)))
    hd (abs_nonneg _) Real.pi_pos.le).trans_eq (mul_comm _ _)

theorem measurable_subleadingTensorBorn (c : Constants) (i j : Hel) :
    Measurable (fun z : Angle × Angle => subleadingTensorBorn c z.1 z.2 i j) := by
  have hm := (measurable_treeEntry c (fun _ : Fin 2 => sc) ![.inl i,.inl j]).comp
    (by unfold opposite; fun_prop : Measurable (fun z : Angle × Angle =>
      (opposite 1 z.2.val,opposite 1 z.1.val)))
  exact (show Measurable (fun _ : Angle × Angle => c.mass^2) from measurable_const).smul (hm.div_const 2)

def subleadingTensorEntry (c : Constants) (A : CollisionData) (ξ : ℝ) (i j : Hel)
    (l a : Angle) : ℂ :=
  subleadingTensorWeight A ξ (subleadingAngle l a) • subleadingTensorBorn c l a i j

theorem subleadingTensorEntry_bound (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ)
    (i j : Hel) (l a : Angle) :
    ‖subleadingTensorEntry c A ξ i j l a‖ ≤
      (subleadingTensorWeight_bound A).choose * (2 * Real.pi) := by
  have hC := (subleadingTensorWeight_bound A).choose_spec
  by_cases hr : subleadingAngle l a ∈ Ioo (0 : ℝ) 1
  · have ha : subleadingAngle a l ∈ Ioo (0 : ℝ) 1 := by
      rwa [subleadingAngle,real_inner_comm,← subleadingAngle]
    rw [subleadingTensorEntry,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hC.2 _ hξ _ hr) (subleadingTensorBorn_bound c l a ha i j)
      (norm_nonneg _) hC.1
  simp only [subleadingTensorEntry,subleadingTensorWeight,ite_eq_right hr,zero_smul,norm_zero]
  exact mul_nonneg hC.1 (by positivity)

def subleadingTensorOperator (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ)
    (i j : Hel) : BoundedFibreKernel Angle where
  value := subleadingTensorEntry c A ξ i j
  measurable :=
    ((measurable_subleadingTensorWeight A hξ).comp
      (by unfold subleadingAngle; fun_prop : Measurable
        (fun z : Angle × Angle => subleadingAngle z.1 z.2))).smul
      (measurable_subleadingTensorBorn c i j)
  bound := (subleadingTensorWeight_bound A).choose * (2 * Real.pi)
  bound_nonneg := mul_nonneg (subleadingTensorWeight_bound A).choose_spec.1 (by positivity)
  entry_le := subleadingTensorEntry_bound c A hξ i j

theorem subleadingTensorEntry_pairKernel (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ)
    (i j : Hel) (l a : Angle) (hr : subleadingAngle l a ∈ Ioo (0 : ℝ) 1) :
    let m := c.mass * Real.sqrt ξ
    pairKernel A c true (opposite m a.val) (opposite m l.val) (fun _ => sc) ![.inl i,.inl j] =
      (ξ : ℂ) * subleadingTensorEntry c A ξ i j l a := by
  intro m
  rw [pairKernel_eq_subleadingTensorWeight_smul A c true hξ l a hr i j, mul_smul,
    Complex.real_smul]
  rfl

theorem subleadingTensorEntry_essential (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ) :
    let m := c.mass * Real.sqrt ξ
    ∃ C ≥ (0 : ℝ), ∀ i j : Hel, ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo,
      ‖pairKernel A c true (opposite m z.1.val) (opposite m z.2.val)
        (fun _ => sc) ![.inl i,.inl j]‖ ≤ C := by
  intro m
  let C := (subleadingTensorWeight_bound A).choose * (2 * Real.pi)
  have hC : 0 ≤ C := mul_nonneg (subleadingTensorWeight_bound A).choose_spec.1 (by positivity)
  refine ⟨ξ*C, mul_nonneg hξ.le hC, fun i j => ?_⟩
  have hm : Measurable (fun z : Angle × Angle => subleadingAngle z.2 z.1) := by
    unfold subleadingAngle
    fun_prop
  have he : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo,
      subleadingAngle z.2 z.1 ∈ Ioo (0 : ℝ) 1 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z : Angle × Angle =>
      subleadingAngle z.2 z.1 ∈ Ioo (0 : ℝ) 1) (hm measurableSet_Ioo)).mpr (.of_forall fun a => ?_)
    filter_upwards [ae_regular_transfer a] with l hl
    rwa [subleadingAngle,real_inner_comm,← subleadingAngle]
  filter_upwards [he] with z hz
  rw [subleadingTensorEntry_pairKernel c A hξ i j _ _ hz, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hξ.le]
  exact mul_le_mul_of_nonneg_left (subleadingTensorEntry_bound c A hξ i j _ _) hξ.le

end QG.Scalar.Scattering
