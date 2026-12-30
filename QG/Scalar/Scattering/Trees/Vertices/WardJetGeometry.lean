import QG.Scalar.Scattering.Trees.Vertices.WardDifferentialFrame

/-! The differential-ring operations read back the canonical metric and density jets. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

namespace WardJet

def atSlot (A : Finset ι) : WardJet ι →+ ℂ where
  toFun f := f A
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_apply {α : Type} (s : Finset α) (f : α → WardJet ι) (A : Finset ι) :
    (∑ a ∈ s, f a) A = ∑ a ∈ s, f a A := map_sum (atSlot A) f s

theorem sub_apply (f g : WardJet ι) (A : Finset ι) : (f - g) A = f A - g A :=
  map_sub (atSlot A) f g

theorem zsmul_apply (n : ℤ) (f : WardJet ι) (A : Finset ι) : (n • f) A = n • f A :=
  map_zsmul (atSlot A) n f

def atOrigin : WardJet ι →+* ℂ where
  toFun f := f ∅
  map_zero' := rfl
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' f g := wardJetMul_empty f g

theorem mul_eq_zero_of_origin (f g : WardJet ι) (hf : f ∅ ≠ 0) (hfg : f * g = 0) : g = 0 := by
  ext A
  induction A using Finset.strongInductionOn
  rename_i A ih
  {
    have hA : (f * g) A = 0 := congrArg (fun v : WardJet ι => v A) hfg
    change (∑ B ∈ A.powerset, f B * g (A \ B)) = 0 at hA
    rw [Finset.sum_eq_single ∅] at hA
    · simpa using (mul_eq_zero.mp (by simpa using hA : f ∅ * g A = 0)).resolve_left hf
    · intro B hB hB₀
      have hsub : A \ B ⊂ A := Finset.sdiff_ssubset (Finset.mem_powerset.mp hB) (Finset.nonempty_iff_ne_empty.mpr hB₀)
      rw [ih _ hsub, zero_apply, mul_zero]
    · simp
  }

theorem sqrt_unique_of_origin {f g : WardJet ι} (hf : f ∅ = 1) (hg : g ∅ = 1)
    (h : f * f = g * g) : f = g := by
  have hfg : (f + g) * (f - g) = 0 := by linear_combination h
  have hv : (f + g) ∅ ≠ 0 := by simp [hf, hg]
  exact sub_eq_zero.mp (mul_eq_zero_of_origin _ _ hv hfg)

def matrixOfCoefficients (g : JetTensor ι ℂ) : WardFrame.Tensor (WardJet ι) :=
  Matrix.of fun i j A => g A i j

def matrixAtSlot (A : Finset ι) (g : WardFrame.Tensor (WardJet ι)) : CTensor :=
  Matrix.of fun i j => g i j A

omit [DecidableEq ι] in
theorem matrixAtSlot_ofCoefficients (g : JetTensor ι ℂ) (A : Finset ι) :
    matrixAtSlot A (matrixOfCoefficients g) = g A := rfl

theorem matrixAtSlot_mul (A : Finset ι) (G H : WardFrame.Tensor (WardJet ι)) :
    matrixAtSlot A (G * H) = jetMatrixMul (fun B => matrixAtSlot B G) (fun B => matrixAtSlot B H) A := by
  ext i j
  simp only [matrixAtSlot, Matrix.of_apply, Matrix.mul_apply, sum_apply, mul_apply, jetMatrixMul,
    jetMul, Matrix.sum_apply]
  exact Finset.sum_comm

theorem matrixAtSlot_one (A : Finset ι) :
    matrixAtSlot A (1 : WardFrame.Tensor (WardJet ι)) = if A = ∅ then 1 else 0 := by
  ext i j
  by_cases hij : i = j <;> by_cases hA : A = ∅ <;> simp [matrixAtSlot, Matrix.one_apply, hij, hA]

theorem jetMatrixMul_inverse_left (g : JetTensor ι ℂ) (hg : g ∅ = metricEta) (A : Finset ι) :
    jetMatrixMul (inverseMetricJet g) g A = if A = ∅ then 1 else 0 := by
  have hη : (metricEta : CTensor) * metricEta = 1 := by
    rw [metricEta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    split <;> simp
  by_cases hA : A = ∅
  · subst A
    simpa only [wardJetMatrixMul_empty, inverseMetricJet_empty, hg, ite_true] using hη
  · unfold jetMatrixMul
    rw [← Finset.sum_erase_add A.powerset (fun B => inverseMetricJet g B * g (A \ B))
      (Finset.mem_powerset.mpr le_rfl), Finset.sdiff_self, hg,
      inverseMetricJet_nonempty g A (Finset.nonempty_iff_ne_empty.mpr hA)]
    have he : A.powerset.erase A = A.ssubsets := rfl
    rw [he, neg_mul, neg_mul, mul_assoc, hη, mul_one, add_neg_cancel, ite_eq_right hA]

theorem matrixOfCoefficients_inverse_left (g : JetTensor ι ℂ) (hg : g ∅ = metricEta) :
    matrixOfCoefficients (inverseMetricJet g) * matrixOfCoefficients g = 1 := by
  ext i j A
  have h := (matrixAtSlot_mul A (matrixOfCoefficients (inverseMetricJet g))
    (matrixOfCoefficients g)).trans (jetMatrixMul_inverse_left g hg A)
  exact congrArg (fun M : CTensor => M i j) (h.trans (matrixAtSlot_one A).symm)

theorem matrixOfCoefficients_det (g : JetTensor ι ℂ) (A : Finset ι) :
    (matrixOfCoefficients g).det A = metricDeterminantJet g A := by
  simp only [Matrix.det_apply, metricDeterminantJet, sum_apply, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  apply Finset.sum_congr rfl
  intro σ _
  change ((Equiv.Perm.sign σ : ℤ) • (_ : WardJet ι)) A = _
  simp only [zsmul_apply, zsmul_eq_mul, mul_apply, jetMul, matrixOfCoefficients,
    Finset.mul_sum, mul_assoc]
  rfl

theorem volume_square (d : WardJet ι) (hd : d ∅ = -1) :
    let v : WardJet ι := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (fun A => d A)
    v * v = -d := by
  intro v
  ext A
  by_cases hA : A = ∅
  · subst A
    rw [mul_apply, wardJetMul_empty]
    simp [hd]
  · have h₁ : A ∈ A.powerset := Finset.mem_powerset.mpr le_rfl
    have h₂ : ∅ ∈ A.powerset.erase A := by simp [Ne.symm hA]
    change (∑ B ∈ A.powerset, v B * v (A \ B)) = -d A
    rw [← Finset.sum_erase_add _ _ h₁, ← Finset.sum_erase_add _ _ h₂]
    have hv : v ∅ = 1 := volumeFactorJetWithHalf_empty _ _
    simp only [Finset.sdiff_empty, Finset.sdiff_self, hv, one_mul, mul_one]
    have hstep := volumeFactorJetWithHalf_nonempty (2 : ℂ)⁻¹ (fun B => d B) A
      (Finset.nonempty_iff_ne_empty.mpr hA)
    change v A = (-d A - ∑ B ∈ (A.powerset.erase A).erase ∅, v B * v (A \ B)) * (2 : ℂ)⁻¹ at hstep
    rw [hstep]
    ring

end WardJet
end QG.Scalar.Scattering
