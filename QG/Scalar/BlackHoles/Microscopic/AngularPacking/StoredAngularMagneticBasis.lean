import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularAction

/-! Exact expansion of the supplied Haar basis in the even spin matrices. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Binding QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinOrthogonality
open scoped Classical ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Microscopic.StoredAngularMagneticBasis

open MovingSpinCover
open private partnerSpinPolynomialSpace partnerSpinAction_mem partnerSpinPolynomialSpace_one_even
  partnerSpinPolynomialSpace_mul partnerSpinPolynomialSpace_finrank_le partnerFrame_degree_mem
  partnerSpinIndex_card from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan
open private continuous_action from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinOrthogonality

variable {s : IdleLaw.Setting} {μ : Measure Mat3}

def magnetic (a : PartnerSpinIndex s) (R : VacancySO3) : ℂ :=
  (Real.sqrt (2*a.1.val+1 : ℝ) : ℂ) * descended a.1.val R a.2.1 a.2.2

private def pulled (a : PartnerSpinIndex s) (g : SU2) : ℂ := magnetic a (cover g)

private theorem pulled_apply (a : PartnerSpinIndex s) (g : SU2) :
    pulled a g = (Real.sqrt (2*a.1.val+1 : ℝ) : ℂ) *
      MovingSpinOrthogonality.action (2*a.1.val) g a.2.1 a.2.2 := by
  rw [pulled, magnetic, descended_cover]

private theorem pulled_continuous (a : PartnerSpinIndex s) : Continuous (pulled a) := by
  rw [funext (pulled_apply a)]
  exact continuous_const.mul ((continuous_action _).matrix_elem _ _)

private theorem pulled_mem (a : PartnerSpinIndex s) :
    pulled a ∈ partnerSpinPolynomialSpace (2*Jp s) := by
  let l := a.1.val
  let j := Jp s - l
  have hl : l ≤ Jp s := Nat.lt_succ_iff.mp a.1.isLt
  have he : 2*l + 2*j = 2*Jp s := by dsimp [j]; omega
  have h := partnerSpinPolynomialSpace_mul (partnerSpinAction_mem (2*l) a.2.1 a.2.2)
    (partnerSpinPolynomialSpace_one_even j)
  rw [mul_one, he] at h
  convert Submodule.smul_mem _ (Real.sqrt (2*l+1 : ℝ) : ℂ) h using 1
  funext g
  exact pulled_apply a g

private theorem pulled_gram (a b : PartnerSpinIndex s) :
    (∫ g : SU2, pulled a g * conj (pulled b g) ∂haar) = if a = b then 1 else 0 := by
  obtain ⟨⟨l, hl⟩, i, j⟩ := a
  obtain ⟨⟨k, hk⟩, u, v⟩ := b
  simp only [pulled_apply, map_mul, Complex.conj_ofReal]
  simp_rw [show ∀ (A B H K : ℂ), (A*B)*(H*K) = (A*H)*(B*K) by intros; ring,
    integral_const_mul]
  by_cases h : l = k
  · subst k
    have hE := haar_equal l i j u v
    change (∫ g, MovingSpinOrthogonality.action (2*l) g i j *
      conj (MovingSpinOrthogonality.action (2*l) g u v) ∂haar) = _ at hE
    rw [hE]
    have he : (⟨⟨l, hl⟩, i, j⟩ : PartnerSpinIndex s) = ⟨⟨l, hk⟩, u, v⟩ ↔ i = u ∧ j = v := by
      constructor
      · intro h
        have hij := (Sigma.mk.inj_iff.mp h).2
        have hp : (i,j) = (u,v) := eq_of_heq hij
        exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [if_congr he rfl rfl]
    by_cases h' : i = u ∧ j = v
    · simp only [h']
      have hh : (0:ℝ) ≤ 2*l+1 := by positivity
      have hne : (2*(l:ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*l+1 ≠ 0 by omega)
      change ((Real.sqrt (2*l+1 : ℝ) : ℂ) * (Real.sqrt (2*l+1 : ℝ) : ℂ)) *
        (1 / (2*(l:ℂ)+1)) = 1
      have hc : (Real.sqrt (2*l+1 : ℝ) : ℂ) * (Real.sqrt (2*l+1 : ℝ) : ℂ) =
          2*(l:ℂ)+1 := by
        exact_mod_cast Real.mul_self_sqrt hh
      rw [hc]
      field_simp [hne]
    · simp [h']
  · have hE := haar_ne h i j u v
    change (∫ g, MovingSpinOrthogonality.action (2*l) g i j *
      conj (MovingSpinOrthogonality.action (2*k) g u v) ∂haar) = 0 at hE
    rw [hE]
    have hab : (⟨⟨l, hl⟩, i, j⟩ : PartnerSpinIndex s) ≠ ⟨⟨k, hk⟩, u, v⟩ :=
      fun hab => h (congrArg (fun a : PartnerSpinIndex s => a.1.val) hab)
    simp [hab]

private theorem pulled_linearIndependent (s : IdleLaw.Setting) :
    LinearIndependent ℂ (pulled (s := s)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro d h a
  have h0 : (∫ g : SU2, (∑ b, d b * (pulled b g * conj (pulled a g))) ∂haar) = 0 := by
    have he (g : SU2) : ∑ b, d b * pulled b g = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h g
    simp_rw [← mul_assoc, ← Finset.sum_mul, he, zero_mul, integral_zero]
  rw [integral_finsetSum] at h0
  · simp_rw [integral_const_mul, pulled_gram] at h0
    simpa [mul_ite] using h0
  · intro b _
    exact (continuous_const.mul ((pulled_continuous b).mul (pulled_continuous a).star)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def magneticBasis (s : IdleLaw.Setting) :
    Module.Basis (PartnerSpinIndex s) ℂ (partnerSpinPolynomialSpace (2*Jp s)) := by
  let v (a : PartnerSpinIndex s) : partnerSpinPolynomialSpace (2*Jp s) := ⟨pulled a, pulled_mem a⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (partnerSpinPolynomialSpace (2*Jp s)).subtype (pulled_linearIndependent s)
  exact basisOfLinearIndependentOfCardEqFinrank' v hv
    (le_antisymm hv.fintype_card_le_finrank
      ((partnerSpinPolynomialSpace_finrank_le (2*Jp s)).trans_eq (partnerSpinIndex_card s).symm))

private theorem magneticBasis_apply (a : PartnerSpinIndex s) :
    ((magneticBasis s a : partnerSpinPolynomialSpace (2*Jp s)) : SU2 → ℂ) = pulled a := by
  unfold magneticBasis
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank']

private theorem expanded (D : PartnerFrame.Data s μ) (j : Fin D.n) :
    ∃ b : PartnerSpinIndex s → ℂ, ∀ g : SU2,
      D.basis j (cover g).val = ∑ a, b a * pulled a g := by
  let V : partnerSpinPolynomialSpace (2*Jp s) :=
    ⟨fun g => D.basis j (cover g).val, partnerFrame_degree_mem (D.angular j)⟩
  let B := magneticBasis s
  let b := B.repr V
  refine ⟨b, fun g => ?_⟩
  let evalG : partnerSpinPolynomialSpace (2*Jp s) →ₗ[ℂ] ℂ :=
    (LinearMap.proj g).comp (partnerSpinPolynomialSpace (2*Jp s)).subtype
  have he := congrArg evalG (B.sum_repr V)
  rw [map_sum] at he
  simp only [map_smul] at he
  change (∑ a, b a * (B a).val g) = D.basis j (cover g).val at he
  simpa only [B, magneticBasis_apply] using he.symm

/-- The original orthonormal frames use an exact expansion in the
normalized magnetic basis, with each expansion coefficient of norm at most one. -/
theorem magnetic_expansion (hμ : uniformFrames μ) (D : PartnerFrame.Data s μ) (j : Fin D.n) :
    ∃ b : PartnerSpinIndex s → ℂ, (∀ a, ‖b a‖ ≤ 1) ∧
      ∀ R : VacancySO3, D.basis j R.val = ∑ a, b a * magnetic a R := by
  obtain ⟨b, hb⟩ := expanded D j
  have hg : (∫ g : SU2, conj (D.basis j (cover g).val) * D.basis j (cover g).val ∂haar) = 1 := by
    let F (g : Mat3) := conj (D.basis j g) * D.basis j g
    have hmap : Measure.map (fun g : SU2 => (cover g).val) haar = μ := by
      rw [partnerUniformFrames_eq_map hμ, ← map_haar,
        Measure.map_map continuous_subtype_val.measurable continuous_cover.measurable]
      rfl
    have hF : Continuous F := ((StoredAngularAction.degree_smooth (D.angular j)).continuous.star).mul
      (StoredAngularAction.degree_smooth (D.angular j)).continuous
    calc
      _ = ∫ g, F g ∂(Measure.map (fun g : SU2 => (cover g).val) haar) :=
        (integral_map (continuous_subtype_val.comp continuous_cover).measurable.aemeasurable
          hF.aestronglyMeasurable).symm
      _ = ∫ g, F g ∂μ := by rw [hmap]
      _ = 1 := by simpa [F] using D.orthogonal j j
  have hs : (∑ a, ‖b a‖^2) = 1 := by
    have hint (a d : PartnerSpinIndex s) :
        Integrable (fun g : SU2 => conj (b a) * b d * (pulled d g * conj (pulled a g))) haar :=
      (continuous_const.mul ((pulled_continuous d).mul (pulled_continuous a).star)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he (g : SU2) : conj (D.basis j (cover g).val) * D.basis j (cover g).val =
        ∑ a, ∑ d, conj (b a) * b d * (pulled d g * conj (pulled a g)) := by
      rw [hb g, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    simp_rw [he] at hg
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun d _ => hint a d))] at hg
    simp_rw [integral_finsetSum _ (fun d _ => hint _ d), integral_const_mul, pulled_gram] at hg
    have he' (a : PartnerSpinIndex s) :
        (∑ d, conj (b a) * b d * (if d = a then 1 else 0)) = (‖b a‖^2 : ℝ) := by
      rw [Finset.sum_eq_single a]
      · simp only [ite_true, mul_one]
        rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
      · intro d _ hd
        simp [hd]
      · simp
    simp_rw [he'] at hg
    exact_mod_cast hg
  refine ⟨b, fun a => ?_, fun R => ?_⟩
  · have h := (Finset.single_le_sum (f := fun a => ‖b a‖^2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ a)).trans_eq hs
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h)
  · obtain ⟨g, rfl⟩ := cover_surjective R
    exact hb g

end QG.Scalar.Microscopic.StoredAngularMagneticBasis
