import QG.Scalar.Geometry.Dirichlet.PerturbHolder

/-! From mixed-form coefficients to the Dirichlet operator estimate. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel

/-- The eight scalar auxiliary slots are the scalar and three vector
components of each of the potential and multiplier pairs. -/
abbrev AuxiliarySlot := Bool × Option Axis

def auxiliarySlot (a : Aux) : AuxiliarySlot → Function3
  | (false, none) => a.1.1
  | (false, some i) => a.1.2 i
  | (true, none) => a.2.1
  | (true, some i) => a.2.2 i

theorem auxiliarySlot_mem (a : Aux) (i : AuxiliarySlot) : auxiliarySlot a i ∈ auxFields a := by
  rcases i with ⟨(_ | _), (_ | i)⟩
  · simp [auxiliarySlot, auxFields]
  · simp only [auxiliarySlot, auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  · simp [auxiliarySlot, auxFields]
  · simp only [auxiliarySlot, auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inr ⟨i, rfl⟩

abbrev AuxiliaryJet := AuxiliarySlot ⊕ (AuxiliarySlot × Axis)

def auxiliaryJet (a : Aux) : AuxiliaryJet → Function3
  | .inl i => auxiliarySlot a i
  | .inr (i, j) => partialD (auxiliarySlot a i) j

def coefficientExponent : AuxiliaryJet → AuxiliaryJet → ℝ≥0∞
  | .inl _, .inl _ => 3/2
  | .inr _, .inr _ => ∞
  | _, _ => 3

/-- The coefficient fields multiplying each pair of value or gradient slots. -/
abbrev AuxiliaryKernel := AuxiliaryJet → AuxiliaryJet → Function3

/-- Uniform componentwise control in the spaces dual to compact test slots. -/
def AuxiliaryKernelBound (K : AuxiliaryKernel) (ε : ℝ) : Prop :=
  ∀ i j, MemLp (K i j) (coefficientExponent i j) volume ∧
    lpNorm (K i j) (coefficientExponent i j) volume ≤ ε

def auxiliaryKernelDensity (K : AuxiliaryKernel) (v w : Aux) (x : Space3) : ℝ :=
  ∑ i, ∑ j, K i j x * auxiliaryJet v i x * auxiliaryJet w j x

def testSobolevConstant : ℝ := max 1 (3 * compactSobolevConstant)

theorem testSobolevConstant_pos : 0 < testSobolevConstant :=
  zero_lt_one.trans_le (le_max_left _ _)

private theorem kernel_slot_holder {K : AuxiliaryKernel} {ε : ℝ} (hK : AuxiliaryKernelBound K ε)
    {v w : Aux} (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) (i j : AuxiliaryJet) :
    Integrable (K i j * auxiliaryJet v i * auxiliaryJet w j) ∧
      |∫ x, (K i j * auxiliaryJet v i * auxiliaryJet w j) x| ≤
        ε * (testSobolevConstant * dirichlet v) * (testSobolevConstant * dirichlet w) := by
  have hv₀ (i : AuxiliarySlot) := auxField_sobolev hv (auxiliarySlot_mem v i)
  have hw₀ (i : AuxiliarySlot) := auxField_sobolev hw (auxiliarySlot_mem w i)
  have hv₁ (i : AuxiliarySlot) (j : Axis) :
      MemLp (partialD (auxiliarySlot v i) j) 2 volume ∧
        lpNorm (partialD (auxiliarySlot v i) j) 2 volume ≤ dirichlet v :=
    ⟨compact_partialD_memLp ((hv _ (auxiliarySlot_mem v i)).2 1)
      (hv _ (auxiliarySlot_mem v i)).1 2 j,
      auxField_partialD_le_dirichlet hv (auxiliarySlot_mem v i) j⟩
  have hw₁ (i : AuxiliarySlot) (j : Axis) :
      MemLp (partialD (auxiliarySlot w i) j) 2 volume ∧
        lpNorm (partialD (auxiliarySlot w i) j) 2 volume ≤ dirichlet w :=
    ⟨compact_partialD_memLp ((hw _ (auxiliarySlot_mem w i)).2 1)
      (hw _ (auxiliarySlot_mem w i)).1 2 j,
      auxField_partialD_le_dirichlet hw (auxiliarySlot_mem w i) j⟩
  have htest (a : Aux) : dirichlet a ≤ testSobolevConstant * dirichlet a :=
    le_mul_of_one_le_left (dirichlet_nonneg a) (le_max_left _ _)
  have htest' (a : Aux) : (3 * compactSobolevConstant) * dirichlet a ≤
      testSobolevConstant * dirichlet a :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (dirichlet_nonneg a)
  have hε : 0 ≤ ε := lpNorm_nonneg.trans (hK i j).2
  have habs (f g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h)
      (hf' : f ≤ ε) (hg' : g ≤ testSobolevConstant * dirichlet v)
      (hh' : h ≤ testSobolevConstant * dirichlet w) :
      f*g*h ≤ ε*(testSobolevConstant * dirichlet v)*(testSobolevConstant * dirichlet w) :=
    mul_le_mul (mul_le_mul hf' hg' hg hε) hh' hh
      (mul_nonneg hε (mul_nonneg testSobolevConstant_pos.le (dirichlet_nonneg v)))
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · have h := spatial_holder_val_val (hK (.inl i) (.inl j)).1 (hv₀ i).1 (hw₀ j).1
    exact ⟨h.1, h.2.trans (habs _ _ _ lpNorm_nonneg lpNorm_nonneg
      (hK (.inl i) (.inl j)).2 ((hv₀ i).2.trans (htest' v)) ((hw₀ j).2.trans (htest' w)))⟩
  · have h := spatial_holder_val_grad (hK (.inl i) (.inr (j,l))).1 (hv₀ i).1 (hw₁ j l).1
    exact ⟨h.1, h.2.trans (habs _ _ _ lpNorm_nonneg lpNorm_nonneg
      (hK (.inl i) (.inr (j,l))).2 ((hv₀ i).2.trans (htest' v)) ((hw₁ j l).2.trans (htest w)))⟩
  · have h := spatial_holder_val_grad (hK (.inr (i,k)) (.inl j)).1 (hw₀ j).1 (hv₁ i k).1
    have he : K (.inr (i,k)) (.inl j) * auxiliaryJet w (.inl j) * auxiliaryJet v (.inr (i,k)) =
        K (.inr (i,k)) (.inl j) * auxiliaryJet v (.inr (i,k)) * auxiliaryJet w (.inl j) := by ring
    change Integrable (K (.inr (i,k)) (.inl j) * auxiliaryJet w (.inl j) * auxiliaryJet v (.inr (i,k))) ∧
      |∫ x, (K (.inr (i,k)) (.inl j) * auxiliaryJet w (.inl j) * auxiliaryJet v (.inr (i,k))) x| ≤ _ at h
    rw [he] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [mul_right_comm]
    exact habs _ _ _ lpNorm_nonneg lpNorm_nonneg
      (hK (.inr (i,k)) (.inl j)).2 ((hv₁ i k).2.trans (htest v)) ((hw₀ j).2.trans (htest' w))
  · have h := spatial_holder_grad_grad (hK (.inr (i,k)) (.inr (j,l))).1 (hv₁ i k).1 (hw₁ j l).1
    exact ⟨h.1, h.2.trans (habs _ _ _ lpNorm_nonneg lpNorm_nonneg
      (hK (.inr (i,k)) (.inr (j,l))).2 ((hv₁ i k).2.trans (htest v)) ((hw₁ j l).2.trans (htest w)))⟩

/-- Bounds all value/gradient terms in the coefficient kernel uniformly
over both compact smooth test variations. -/
theorem auxiliaryKernel_control {K : AuxiliaryKernel} {ε : ℝ} (hK : AuxiliaryKernelBound K ε)
    {v w : Aux} (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    Integrable (auxiliaryKernelDensity K v w) ∧
      |∫ x, auxiliaryKernelDensity K v w x| ≤
        ((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2 * ε) *
          dirichlet v * dirichlet w := by
  have h := kernel_slot_holder hK hv hw
  let F (i j : AuxiliaryJet) := K i j * auxiliaryJet v i * auxiliaryJet w j
  change Integrable (fun x => ∑ i, ∑ j, F i j x) ∧ |∫ x, ∑ i, ∑ j, F i j x| ≤ _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).1, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (h i j).1)]
  have he (i : AuxiliaryJet) : (∫ x, ∑ j, F i j x) = ∑ j, ∫ x, F i j x :=
    integral_finsetSum _ fun j _ => (h i j).1
  have hs : (∑ i : AuxiliaryJet, ∫ x, ∑ j, F i j x) =
      ∑ i : AuxiliaryJet, ∑ j, ∫ x, F i j x := Finset.sum_congr rfl fun i _ => he i
  change |∑ i : AuxiliaryJet, ∫ x, ∑ j, F i j x| ≤ _
  rw [hs]
  calc
    _ ≤ ∑ i, ∑ j, |∫ x, F i j x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : AuxiliaryJet, ∑ _ : AuxiliaryJet,
        ε * (testSobolevConstant * dirichlet v) * (testSobolevConstant * dirichlet w) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- A coefficient representation with the three spatial norm bounds is
sufficient for closeness of the mixed Dirichlet forms. -/
theorem dirichletFormClose_of_kernel {F G : Aux → ℝ} {a b : Aux} {K : AuxiliaryKernel} {ε : ℝ}
    (hK : AuxiliaryKernelBound K ε)
    (hessian : ∀ v, QG.ScalarModel.variation v → ∀ w, QG.ScalarModel.variation w →
      auxiliaryHessian F a v w - auxiliaryHessian G b v w =
        ∫ x, auxiliaryKernelDensity K v w x) :
    DirichletFormClose F G a b ((Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2 * ε) := by
  intro v hv w hw
  rw [hessian v hv w hw]
  exact (auxiliaryKernel_control hK hv hw).2

end QG.Scalar.Geometry
