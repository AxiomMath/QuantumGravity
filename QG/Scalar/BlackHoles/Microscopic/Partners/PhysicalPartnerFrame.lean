import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan

/-! The normalized spherical frame on the original proper-frame Haar law,
with real polynomial extensions on the entire ambient matrix space. -/

noncomputable section

open MeasureTheory Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding QG.Scalar.Barriers
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic

open private angularIntegrable_pair from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
open private partnerFrameVariable partnerOpticalPolynomial partnerOpticalPolynomial_exists
  partnerOpticalPolynomial_read partnerOpticalPolynomial_rotate from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private partnerSpinPolynomialSpace partnerFrame_degree_mem partnerPulledRotor
  partnerPulledRotorBasis partnerPulledRotorBasis_apply from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan

private abbrev MatrixCoordinates := Axis × Axis

private def matrixVariable (i : Axis) : MvPolynomial MatrixCoordinates CartesianPolynomial :=
  ∑ j : Axis, C (MvPolynomial.X j) * MvPolynomial.X (i, j)

private def matrixSubstitution (P : CartesianPolynomial) :
    MvPolynomial MatrixCoordinates CartesianPolynomial :=
  eval₂ (C.comp C) matrixVariable P

private theorem matrixSubstitution_homogeneous {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) : (matrixSubstitution P).IsHomogeneous l := by
  have hvar (i : Axis) : (matrixVariable i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ =>
      (isHomogeneous_X (R := CartesianPolynomial) (i, j)).C_mul _
  simpa only [matrixSubstitution, one_mul] using
    hP.eval₂ (C.comp C) matrixVariable (fun c => isHomogeneous_C _ _) hvar

private theorem matrixSubstitution_eval (P : CartesianPolynomial) (g : Mat3) :
    eval (fun a : MatrixCoordinates => C (g a.1 a.2)) (matrixSubstitution P) =
      bind₁ (partnerFrameVariable g) P := by
  let ev := eval (fun a : MatrixCoordinates => (C (g a.1 a.2) : CartesianPolynomial))
  have hc : ev.comp (C.comp C) = (C : ℝ →+* CartesianPolynomial) := by
    ext a
    simp [ev]
  have hv (i : Axis) : ev (matrixVariable i) = partnerFrameVariable g i := by
    simp only [ev, matrixVariable, partnerFrameVariable, map_sum, map_mul, eval_C, eval_X]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change ev (matrixSubstitution P) = _
  rw [matrixSubstitution, eval_eval₂]
  change eval₂ (ev.comp (C.comp C)) (fun i => ev (matrixVariable i)) P = _
  rw [hc]
  simp only [hv]
  rfl

private def pairPolynomial (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) :
    CartesianPolynomial →ₗ[ℝ] ℝ where
  toFun P := ∫ n : Angle, polynomialFunction P n.val * H.Y l j n.val ∂solid
  map_add' P Q := by
    simp only [polynomialFunction_add, Pi.add_apply, add_mul]
    exact integral_add
      (angularIntegrable_pair (polynomialFunction_contDiff P 0).continuous (H.smooth l j 0).continuous)
      (angularIntegrable_pair (polynomialFunction_contDiff Q 0).continuous (H.smooth l j 0).continuous)
  map_smul' c P := by
    simp only [polynomialFunction_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, RingHom.id_apply]

private theorem pairPolynomial_optical (H : Harmonics) (l : ℕ) (i j : Fin (2*l+1)) :
    pairPolynomial H l j (partnerOpticalPolynomial H l i) = if i = j then 1 else 0 := by
  change (∫ n : Angle, polynomialFunction (partnerOpticalPolynomial H l i) n.val *
    H.Y l j n.val ∂solid) = _
  rw [partnerOpticalPolynomial_read, H.orthogonal]
  simp [Fin.val_inj]

private def polynomialPairing (L : CartesianPolynomial →ₗ[ℝ] ℝ)
    (P : MvPolynomial MatrixCoordinates CartesianPolynomial) :
    MvPolynomial MatrixCoordinates ℝ :=
  ∑ a ∈ P.support, monomial a (L (P.coeff a))

private theorem polynomialPairing_homogeneous (L : CartesianPolynomial →ₗ[ℝ] ℝ)
    {P : MvPolynomial MatrixCoordinates CartesianPolynomial} {l : ℕ} (hP : P.IsHomogeneous l) :
    (polynomialPairing L P).IsHomogeneous l := by
  apply IsHomogeneous.sum
  intro a ha
  exact isHomogeneous_monomial _ (by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hP (mem_support_iff.mp ha))

private theorem polynomialPairing_eval (L : CartesianPolynomial →ₗ[ℝ] ℝ)
    (P : MvPolynomial MatrixCoordinates CartesianPolynomial) (t : MatrixCoordinates → ℝ) :
    eval t (polynomialPairing L P) = L (eval (fun a => C (t a)) P) := by
  have hmon (a : MatrixCoordinates →₀ ℕ) (Q : CartesianPolynomial) :
      eval (fun a => C (t a)) (monomial a Q) = (a.prod fun j n => t j ^ n) • Q := by
    rw [eval_monomial, Algebra.smul_def]
    simp only [Finsupp.prod, map_prod, map_pow, algebraMap_eq, mul_comm]
  have hP : eval (fun a => C (t a)) P =
      ∑ a ∈ P.support, (a.prod fun j n => t j ^ n) • P.coeff a := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, hmon]
  rw [hP, polynomialPairing, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial, map_smul]
  exact mul_comm _ _

/-- Real polynomial extension of the actual normalized spherical
coefficient, defined on all real matrices. -/
def physicalPartnerFramePolynomial {s : IdleLaw.Setting} (H : Harmonics)
    (a : PartnerSpinIndex s) : MvPolynomial (Axis × Axis) ℝ :=
  polynomialPairing (Real.sqrt (2*a.1.val+1 : ℝ) • pairPolynomial H a.1.val a.2.1)
    (matrixSubstitution (partnerOpticalPolynomial H a.1.val a.2.2))

theorem physicalPartnerFramePolynomial_homogeneous {s : IdleLaw.Setting} (H : Harmonics)
    (a : PartnerSpinIndex s) : (physicalPartnerFramePolynomial H a).IsHomogeneous a.1.val :=
  polynomialPairing_homogeneous _ (matrixSubstitution_homogeneous
    (Classical.choose_spec (partnerOpticalPolynomial_exists H a.1.val a.2.2)).1)

theorem physicalPartnerFramePolynomial_eval {s : IdleLaw.Setting} (H : Harmonics)
    (a : PartnerSpinIndex s) {g : Mat3} (hg : spinFrame g) :
    eval (fun a : Axis × Axis => g a.1 a.2) (physicalPartnerFramePolynomial H a) =
      partnerRotorRead H a g := by
  rw [physicalPartnerFramePolynomial, polynomialPairing_eval, matrixSubstitution_eval,
    partnerOpticalPolynomial_rotate H _ hg, partnerRotorRead, dite_eq_left hg]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  congr 1
  rw [map_sum]
  simp_rw [← smul_eq_C_mul, map_smul, pairPolynomial_optical, smul_eq_mul]
  simp

private theorem physicalFrame_monomial_degree (a : MatrixCoordinates →₀ ℕ) {n : ℕ}
    (hn : a.degree ≤ n) :
    (fun g : Mat3 => a.prod fun j d => (g j.1 j.2 : ℂ)^d) ∈ Driven.degree n := by
  let l := a.toMultiset.toList
  have hl : l.length = a.degree := by
    simp [l, Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum]
  apply Submodule.subset_span
  refine ⟨l.length, hl.le.trans hn, fun j => l[j.val].1, fun j => l[j.val].2, ?_⟩
  funext g
  let z (j : MatrixCoordinates) : ℂ := g j.1 j.2
  change a.prod (fun j d => z j ^ d) = ∏ j : Fin l.length, z l[j.val]
  rw [Fin.prod_univ_fun_getElem]
  change _ = (a.toMultiset.toList.map z).prod
  rw [Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
  exact (Finsupp.prod_mapDomain_index (f := z) (s := a) (h := fun b d => b ^ d)
    (fun b => pow_zero b) (fun b d e => pow_add b d e)).symm

private theorem physicalFrame_polynomial_degree {P : MvPolynomial MatrixCoordinates ℝ} {l n : ℕ}
    (hP : P.IsHomogeneous l) (hl : l ≤ n) :
    (fun g : Mat3 => (eval (fun j : Axis × Axis => g j.1 j.2) P : ℂ)) ∈ Driven.degree n := by
  have he :
      (fun g : Mat3 => (eval (fun j : Axis × Axis => g j.1 j.2) P : ℂ)) =
        ∑ a ∈ P.support, (P.coeff a : ℂ) •
          (fun g : Mat3 => a.prod fun j d => (g j.1 j.2 : ℂ)^d) := by
    funext g
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial, Finsupp.prod, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [he]
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
  have hd : a.degree = l := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hP (mem_support_iff.mp ha)
  exact physicalFrame_monomial_degree a (hd.le.trans hl)

private theorem physicalPartnerRotor_expansion {s : IdleLaw.Setting} (H : Harmonics)
    {u : Mat3 → ℂ} (hu : u ∈ Driven.degree (Jp s)) :
    ∃ c : PartnerSpinIndex s → ℂ, ∀ h, spinFrame h →
      u h = ∑ a, c a * (partnerRotorRead H a h : ℂ) := by
  let S := partnerSpinPolynomialSpace (2*Jp s)
  let B := partnerPulledRotorBasis (s := s) H
  let v : S := ⟨fun g => u (MovingSpinCover.cover g).val, partnerFrame_degree_mem hu⟩
  let c := B.repr v
  refine ⟨c, fun h hh => ?_⟩
  let R : VacancySO3 := ⟨h, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr hh.1, hh.2⟩⟩
  obtain ⟨g, hg⟩ := MovingSpinCover.cover_surjective R
  have hval : (MovingSpinCover.cover g).val = h := congrArg Subtype.val hg
  let atG : S →ₗ[ℂ] ℂ := (LinearMap.proj g).comp S.subtype
  have he := congrArg atG (B.sum_repr v)
  rw [map_sum] at he
  simp only [map_smul] at he
  change (∑ a, c a * (B a).val g) = u (MovingSpinCover.cover g).val at he
  simpa only [B, partnerPulledRotorBasis_apply, partnerPulledRotor, hval] using he.symm

private theorem physicalPartnerRotor_complexGram {s : IdleLaw.Setting} {μ : Measure Mat3}
    (hμ : uniformFrames μ) (H : Harmonics) (a b : PartnerSpinIndex s) :
    (∫ g, (partnerRotorRead H a g : ℂ) * (partnerRotorRead H b g : ℂ) ∂μ) =
      if a = b then 1 else 0 := by
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, partnerRotorRead_gram hμ H]
  split_ifs <;> simp

private theorem physicalPartnerRotor_coefficients {s : IdleLaw.Setting} {μ : Measure Mat3}
    (hμ : uniformFrames μ) (H : Harmonics) {u : Mat3 → ℂ}
    {c : PartnerSpinIndex s → ℂ}
    (hu : ∀ h, spinFrame h → u h = ∑ b, c b * (partnerRotorRead H b h : ℂ))
    (a : PartnerSpinIndex s) :
    (∫ g, (partnerRotorRead H a g : ℂ) * u g ∂μ) = c a := by
  let : IsProbabilityMeasure μ := hμ.1
  have hi (b : PartnerSpinIndex s) :
      Integrable (fun g => c b * ((partnerRotorRead H a g : ℂ) *
        (partnerRotorRead H b g : ℂ))) μ :=
    ((partnerRotorRead_memLp (μ := μ) H a).integrable_mul
      (partnerRotorRead_memLp (μ := μ) H b)).const_mul _
  calc
    _ = ∫ g, ∑ b, c b * ((partnerRotorRead H a g : ℂ) * (partnerRotorRead H b g : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ.2.1] with g hg
      rw [hu g hg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b, c b * (if a = b then 1 else 0) := by
      rw [integral_finsetSum _ (fun b _ => hi b)]
      simp_rw [integral_const_mul, physicalPartnerRotor_complexGram hμ H]
    _ = c a := by simp

/-- Enumeration of the physical spin and magnetic indices. -/
def physicalPartnerFrameIndex (s : IdleLaw.Setting) :
    Fin (Fintype.card (PartnerSpinIndex s)) ≃ PartnerSpinIndex s :=
  (Fintype.equivFin (PartnerSpinIndex s)).symm

/-- The literal partner frame for the original proper-frame Haar measure. -/
def physicalPartnerFrame {s : IdleLaw.Setting} {μ : Measure Mat3}
    (hμ : uniformFrames μ) (H : Harmonics) : PartnerFrame.Data s μ where
  n := Fintype.card (PartnerSpinIndex s)
  positive := Fintype.card_pos_iff.mpr
    ⟨⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩⟩
  basis j g := (eval (fun a : Axis × Axis => g a.1 a.2)
    (physicalPartnerFramePolynomial H (physicalPartnerFrameIndex s j)) : ℝ)
  realBasis := fun _ _ _ => Complex.conj_ofReal _
  angular j := physicalFrame_polynomial_degree (physicalPartnerFramePolynomial_homogeneous H _)
    (Nat.le_of_lt_succ (physicalPartnerFrameIndex s j).1.isLt)
  orthogonal i j := by
    let e := physicalPartnerFrameIndex s
    have h : (∫ g, (partnerRotorRead H (e i) g : ℂ) *
        (partnerRotorRead H (e j) g : ℂ) ∂μ) = if i = j then 1 else 0 := by
      simpa only [e.injective.eq_iff] using physicalPartnerRotor_complexGram hμ H (e i) (e j)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hμ.2.1] with g hg
    simp only [Complex.conj_ofReal, physicalPartnerFramePolynomial_eval H _ hg, e]
  complete u hu h hh := by
    let e := physicalPartnerFrameIndex s
    let basis (j : Fin (Fintype.card (PartnerSpinIndex s))) (g : Mat3) : ℂ :=
      (eval (fun a : Axis × Axis => g a.1 a.2) (physicalPartnerFramePolynomial H (e j)) : ℝ)
    change u h = ∑ j, (∫ g, conj (basis j g) * u g ∂μ) * basis j h
    obtain ⟨c, hc⟩ := physicalPartnerRotor_expansion H hu
    have hb j {g : Mat3} (hg : spinFrame g) :
        basis j g = (partnerRotorRead H (e j) g : ℂ) := by
      change (eval (fun a : Axis × Axis => g a.1 a.2)
        (physicalPartnerFramePolynomial H (e j)) : ℂ) = _
      rw [physicalPartnerFramePolynomial_eval H _ hg]
    have hcoeff j : (∫ g, conj (basis j g) * u g ∂μ) = c (e j) := by
      refine (integral_congr_ae ?_).trans (physicalPartnerRotor_coefficients hμ H hc (e j))
      filter_upwards [hμ.2.1] with g hg
      rw [hb j hg, Complex.conj_ofReal]
    calc
      _ = ∑ a, c a * (partnerRotorRead H a h : ℂ) := hc h hh
      _ = ∑ j, c (e j) * (partnerRotorRead H (e j) h : ℂ) :=
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [hcoeff j, hb j hh]

theorem physicalPartnerFrame_basis {s : IdleLaw.Setting} {μ : Measure Mat3}
    (hμ : uniformFrames μ) (H : Harmonics) (j : Fin (physicalPartnerFrame hμ H).n)
    {g : Mat3} (hg : spinFrame g) :
    (physicalPartnerFrame hμ H).basis j g =
      (partnerRotorRead H (physicalPartnerFrameIndex s j) g : ℂ) := by
  change (eval (fun a : Axis × Axis => g a.1 a.2) (physicalPartnerFramePolynomial H _) : ℂ) = _
  rw [physicalPartnerFramePolynomial_eval H _ hg]

end QG.Scalar.Microscopic
