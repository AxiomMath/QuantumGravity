import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

/-! The finite polynomial frame span on the original rotation group. -/

noncomputable section

open Filter MeasureTheory Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Binding QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinOrthogonality
open scoped Classical BigOperators ComplexConjugate

namespace QG.Scalar.Microscopic

open private partnerCoverRotation partnerCover_intertwiner partnerRotorRead_cover
  partnerRotorRead_cover_gram partnerCoverRotation_continuous from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private quaternionMatrix rotationMatrix spinForm spinLength lengthSq
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover

private abbrev PartnerFramePolynomial := MvPolynomial (Fin 4) ℂ

private def partnerSpinCoordinates (g : SU2) : Fin 4 → ℂ :=
  ![↑(g.val 0 0).re, ↑(g.val 0 0).im, ↑(g.val 0 1).re, ↑(g.val 0 1).im]

private def partnerSpinEvaluate : PartnerFramePolynomial →ₐ[ℂ] (SU2 → ℂ) where
  toFun P g := MvPolynomial.eval (partnerSpinCoordinates g) P
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' P Q := funext fun _ => map_add _ P Q
  map_mul' P Q := funext fun _ => map_mul _ P Q
  commutes' z := funext fun _ => MvPolynomial.eval_C z

private theorem partnerSpinEvaluate_apply (P : PartnerFramePolynomial) (g : SU2) :
    partnerSpinEvaluate P g = MvPolynomial.eval (partnerSpinCoordinates g) P := rfl

private def partnerSpinPolynomialSpace (d : ℕ) : Submodule ℂ (SU2 → ℂ) :=
  (homogeneousSubmodule (Fin 4) ℂ d).map partnerSpinEvaluate.toLinearMap

private theorem partnerSpinPolynomial_mem {d : ℕ} {P : PartnerFramePolynomial}
    (hP : P.IsHomogeneous d) : partnerSpinEvaluate P ∈ partnerSpinPolynomialSpace d :=
  ⟨P,hP,rfl⟩

private theorem partnerSpinPolynomialSpace_mul {d e : ℕ} {f g : SU2 → ℂ}
    (hf : f ∈ partnerSpinPolynomialSpace d) (hg : g ∈ partnerSpinPolynomialSpace e) :
    f * g ∈ partnerSpinPolynomialSpace (d+e) := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  change partnerSpinEvaluate P * partnerSpinEvaluate Q ∈ _
  rw [← map_mul partnerSpinEvaluate]
  exact partnerSpinPolynomial_mem (IsHomogeneous.mul hP hQ)

private theorem partnerSpinPolynomialSpace_prod {I : Type*} (s : Finset I) {f : I → SU2 → ℂ}
    (d : ℕ) (hf : ∀ i ∈ s, f i ∈ partnerSpinPolynomialSpace d) :
    (∏ i ∈ s, f i) ∈ partnerSpinPolynomialSpace (d*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (partnerSpinPolynomial_mem (isHomogeneous_one (Fin 4) ℂ))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm]
    exact partnerSpinPolynomialSpace_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private def partnerSpinQuadraticRadius : PartnerFramePolynomial := ∑ i : Fin 4, MvPolynomial.X i ^ 2

private theorem partnerSpinPolynomialSpace_one_even (r : ℕ) :
    (1 : SU2 → ℂ) ∈ partnerSpinPolynomialSpace (2*r) := by
  have hr : partnerSpinQuadraticRadius.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X (R := ℂ) i).pow 2
  have he : partnerSpinEvaluate partnerSpinQuadraticRadius = 1 := by
    funext g
    rw [partnerSpinEvaluate_apply]
    have h := congrArg Complex.ofReal (spinLength g)
    simpa [partnerSpinQuadraticRadius, partnerSpinCoordinates, Fin.sum_univ_four, lengthSq]
      using h
  simpa only [map_pow, he, one_pow] using partnerSpinPolynomial_mem (hr.pow r)

private abbrev partnerQ (i : Fin 4) : PartnerFramePolynomial := MvPolynomial.X i

private def partnerSpinEntryPolynomial : Matrix (Fin 2) (Fin 2) PartnerFramePolynomial :=
  !![partnerQ 0 + C Complex.I * partnerQ 1, partnerQ 2 + C Complex.I * partnerQ 3;
    -partnerQ 2 + C Complex.I * partnerQ 3, partnerQ 0 - C Complex.I * partnerQ 1]

private theorem partnerSpinEntryPolynomial_homogeneous (i j : Fin 2) :
    (partnerSpinEntryPolynomial i j).IsHomogeneous 1 := by
  have h (k : Fin 4) : (partnerQ k).IsHomogeneous 1 := isHomogeneous_X (R := ℂ) k
  fin_cases i <;> fin_cases j
  · exact (h 0).add ((h 1).C_mul _)
  · exact (h 2).add ((h 3).C_mul _)
  · exact (h 2).neg.add ((h 3).C_mul _)
  · exact (h 0).sub ((h 1).C_mul _)

private theorem partnerSpinEntryPolynomial_read (g : SU2) (i j : Fin 2) :
    partnerSpinEvaluate (partnerSpinEntryPolynomial i j) g = g.val i j := by
  rw [partnerSpinEvaluate_apply]
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) (spinForm g)
  rw [he]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [partnerSpinEntryPolynomial, partnerSpinCoordinates, quaternionMatrix, Complex.mul_re,
      Complex.mul_im]

private theorem partnerSpinAction_mem (d : ℕ) (i j : Weight d) :
    (fun g => MovingSpinOrthogonality.action d g i j) ∈ partnerSpinPolynomialSpace d := by
  have hw (u v : MovingSpin.Word d) : (fun g : SU2 => wordMatrix d g.val u v) ∈ partnerSpinPolynomialSpace d := by
    let f (k : Fin d) (g : SU2) := g.val (u k) (v k)
    have h (k : Fin d) : f k ∈ partnerSpinPolynomialSpace 1 := by
      refine ⟨partnerSpinEntryPolynomial (u k) (v k),
        partnerSpinEntryPolynomial_homogeneous (u k) (v k), ?_⟩
      funext g
      exact partnerSpinEntryPolynomial_read g (u k) (v k)
    have he : (∏ k : Fin d, f k) = (fun g : SU2 => wordMatrix d g.val u v) := by
      funext g
      simp [wordMatrix, Finset.prod_apply, f]
    have hp := partnerSpinPolynomialSpace_prod Finset.univ (f := f) 1 (fun k _ => h k)
    rwa [he, Finset.card_univ, Fintype.card_fin, one_mul] at hp

  let M := magneticBasis d
  have he : (fun g => MovingSpinOrthogonality.action d g i j) =
      ∑ u : MovingSpin.Word d, star (M u i) • (∑ v : MovingSpin.Word d, M v j • (fun g : SU2 => wordMatrix d g.val u v)) := by
    funext g
    simp [MovingSpinOrthogonality.action, symmetricPower, Matrix.mul_apply, M, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hw u v)

private theorem partnerCoverRotation_polynomial_mem (H : Harmonics) (l : ℕ) (i j : Weight (2*l)) :
    (fun g => partnerCoverRotation H l g i j) ∈ partnerSpinPolynomialSpace (2*l) := by
  obtain ⟨T,U,hTU,_,hT⟩ := partnerCover_intertwiner H l
  have hR (g : SU2) :
      partnerCoverRotation H l g = T * MovingSpinOrthogonality.action (2*l) g * U := by
    rw [← hT g, Matrix.mul_assoc, hTU, Matrix.mul_one]
  have he : (fun g => partnerCoverRotation H l g i j) =
      ∑ a : Weight (2*l), ∑ b : Weight (2*l),
        (T i b * U a j) • (fun g => MovingSpinOrthogonality.action (2*l) g b a) := by
    funext g
    rw [hR, Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (partnerSpinAction_mem (2*l) b a)

private def partnerPulledRotor {s : IdleLaw.Setting} (H : Harmonics) (a : PartnerSpinIndex s) :
    SU2 → ℂ :=
  fun g => (partnerRotorRead H a (MovingSpinCover.cover g).val : ℂ)

private theorem partnerPulledRotor_mem {s : IdleLaw.Setting} (H : Harmonics) (a : PartnerSpinIndex s) :
    partnerPulledRotor H a ∈ partnerSpinPolynomialSpace (2*Jp s) := by
  have hJ : a.1.val ≤ Jp s := Nat.le_of_lt_succ a.1.isLt
  have hf : partnerPulledRotor H a ∈ partnerSpinPolynomialSpace (2*a.1.val) := by
    have he : partnerPulledRotor H a = (Real.sqrt (2*a.1.val+1 : ℝ) : ℂ) •
        (fun g => partnerCoverRotation H a.1.val g a.2.2 a.2.1) :=
      funext (partnerRotorRead_cover H a)
    rw [he]
    exact Submodule.smul_mem _ _ (partnerCoverRotation_polynomial_mem H _ _ _)
  have hp := partnerSpinPolynomialSpace_mul hf (partnerSpinPolynomialSpace_one_even (Jp s-a.1.val))
  rw [mul_one, ← Nat.mul_add, Nat.add_sub_of_le hJ] at hp
  exact hp


private def partnerFrameEntryPolynomial : Matrix Axis Axis PartnerFramePolynomial :=
  !![partnerQ 0^2 - partnerQ 1^2 - partnerQ 2^2 + partnerQ 3^2,
      2*(partnerQ 0*partnerQ 1+partnerQ 2*partnerQ 3),
      C (-2 : ℂ)*(partnerQ 0*partnerQ 2-partnerQ 1*partnerQ 3);
     C (-2 : ℂ)*(partnerQ 0*partnerQ 1-partnerQ 2*partnerQ 3),
      partnerQ 0^2 - partnerQ 1^2 + partnerQ 2^2 - partnerQ 3^2,
      2*(partnerQ 0*partnerQ 3+partnerQ 1*partnerQ 2);
      2*(partnerQ 0*partnerQ 2+partnerQ 1*partnerQ 3),
      2*(partnerQ 1*partnerQ 2-partnerQ 0*partnerQ 3),
      partnerQ 0^2 + partnerQ 1^2 - partnerQ 2^2 - partnerQ 3^2]

private theorem partnerFrameEntryPolynomial_homogeneous (i j : Axis) :
    (partnerFrameEntryPolynomial i j).IsHomogeneous 2 := by
  have hx (k : Fin 4) : (partnerQ k).IsHomogeneous 1 := isHomogeneous_X (R := ℂ) k
  have hs (k : Fin 4) : (partnerQ k ^ 2).IsHomogeneous 2 := (hx k).pow 2
  have hm (k m : Fin 4) : (partnerQ k * partnerQ m).IsHomogeneous 2 := (hx k).mul (hx m)
  have hc {P : PartnerFramePolynomial} (hP : P.IsHomogeneous 2) (a : ℂ) :
      (C a * P).IsHomogeneous 2 := hP.C_mul _
  fin_cases i <;> fin_cases j
  · exact (((hs 0).sub (hs 1)).sub (hs 2)).add (hs 3)
  · exact hc ((hm 0 1).add (hm 2 3)) 2
  · exact hc ((hm 0 2).sub (hm 1 3)) (-2)
  · exact hc ((hm 0 1).sub (hm 2 3)) (-2)
  · exact (((hs 0).sub (hs 1)).add (hs 2)).sub (hs 3)
  · exact hc ((hm 0 3).add (hm 1 2)) 2
  · exact hc ((hm 0 2).add (hm 1 3)) 2
  · exact hc ((hm 1 2).sub (hm 0 3)) 2
  · exact (((hs 0).add (hs 1)).sub (hs 2)).sub (hs 3)

private theorem partnerFrameEntryPolynomial_read (g : SU2) (i j : Axis) :
    partnerSpinEvaluate (partnerFrameEntryPolynomial i j) g =
      ((MovingSpinCover.cover g).val i j : ℂ) := by
  rw [partnerSpinEvaluate_apply]
  change _ = (rotationMatrix (g.val 0 0).re (g.val 0 0).im
      (g.val 0 1).re (g.val 0 1).im i j : ℂ)
  fin_cases i <;> fin_cases j <;>
    simp [partnerFrameEntryPolynomial, partnerSpinCoordinates, rotationMatrix]

private theorem partnerFrame_degree_mem {n : ℕ} {f : Mat3 → ℂ} (hf : f ∈ Driven.degree n) :
    (fun g : SU2 => f (MovingSpinCover.cover g).val) ∈ partnerSpinPolynomialSpace (2*n) := by
  let pull : (Mat3 → ℂ) →ₗ[ℂ] (SU2 → ℂ) :=
    { toFun := fun f g => f (MovingSpinCover.cover g).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Driven.degree n ≤ (partnerSpinPolynomialSpace (2*n)).comap pull := by
    refine Submodule.span_le.mpr ?_
    intro F hF
    obtain ⟨k,hk,i,j,rfl⟩ := hF
    let f (r : Fin k) (g : SU2) := ((MovingSpinCover.cover g).val (i r) (j r) : ℂ)
    have hf (r : Fin k) : f r ∈ partnerSpinPolynomialSpace 2 := by
      refine ⟨partnerFrameEntryPolynomial (i r) (j r),
        partnerFrameEntryPolynomial_homogeneous (i r) (j r), ?_⟩
      funext g
      exact partnerFrameEntryPolynomial_read g (i r) (j r)
    have hp := partnerSpinPolynomialSpace_prod Finset.univ (f := f) 2 (fun r _ => hf r)
    have hp' := partnerSpinPolynomialSpace_mul hp (partnerSpinPolynomialSpace_one_even (n-k))
    rw [Finset.card_univ, Fintype.card_fin, mul_one, ← Nat.mul_add, Nat.add_sub_of_le hk] at hp'
    have he : (∏ r : Fin k, f r) = fun g : SU2 => ∏ r, ((MovingSpinCover.cover g).val (i r) (j r) : ℂ) := by
      funext g
      simp only [Finset.prod_apply, f]
    rw [he] at hp'
    exact hp'
  exact hle hf

private instance partnerSpinPolynomialSpace_finite (d : ℕ) :
    Module.Finite ℂ (partnerSpinPolynomialSpace d) := by
  let : Module.Finite ℂ (homogeneousSubmodule (Fin 4) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  unfold partnerSpinPolynomialSpace
  infer_instance

private theorem partnerSpinPolynomialSpace_finrank_le (d : ℕ) :
    Module.finrank ℂ (partnerSpinPolynomialSpace d) ≤ (d+3).choose 3 := by
  let : Module.Finite ℂ (homogeneousSubmodule (Fin 4) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  refine (Submodule.finrank_map_le _ _).trans_eq ?_
  let exponents : Set (Fin 4 →₀ ℕ) := {w | w.degree = d}
  let e : Sym (Fin 4) d ≃ exponents := Sym.equivNatSum _ _
  let : Fintype exponents := Fintype.ofEquiv _ e
  rw [homogeneousSubmodule_eq_finsupp_supported, (AddMonoidAlgebra.supportedEquivFinsupp
    (R := ℂ) (S := ℂ) exponents).finrank_eq]
  rw [Module.finrank_finsupp_self (R := ℂ) (ι := exponents), ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have he : (4 + d - 1 : ℕ) = d+3 := by omega
  rw [he]
  exact Nat.choose_symm_of_eq_add (n := d+3) (a := d) (b := 3) rfl

private theorem partnerChoose_two_sum (n : ℕ) : (n+1).choose 2 + n.choose 2 = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h₁ : (n+1+1).choose 2 = (n+1) + (n+1).choose 2 := by
      rw [Nat.choose_succ_succ' (n+1) 1, Nat.choose_one_right]
    have h₂ : (n+1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    change (n+1+1).choose 2 + (n+1).choose 2 = (n+1)^2
    rw [h₁]
    calc
      _ = ((n+1).choose 2 + n.choose 2) + (n+1) + n := by omega
      _ = _ := by rw [ih]; ring

private theorem partnerSpin_count (n : ℕ) :
    (∑ j : Fin (n+1), (2*j.val+1)^2) = (2*n+3).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin (n+1), (2*j.val+1)^2) + (2*(n+1)+1)^2 =
      (2*(n+1)+3).choose 3
    rw [ih]
    have he : (2*(n+1)+3).choose 3 =
        (2*n+3).choose 3 + ((2*n+3+1).choose 2 + (2*n+3).choose 2) := by
      rw [show 2*(n+1)+3 = (2*n+3+1)+1 by omega, Nat.choose_succ_succ' (2*n+3+1) 2,
        Nat.choose_succ_succ' (2*n+3) 2]
      simp only [show (2+1 : ℕ) = 3 from rfl]
      omega
    rw [he, partnerChoose_two_sum, show 2*(n+1)+1 = 2*n+3 by omega]

private theorem partnerSpinIndex_card (s : IdleLaw.Setting) :
    Fintype.card (PartnerSpinIndex s) = (2*Jp s+3).choose 3 := by
  simp only [PartnerSpinIndex, Fintype.card_sigma, Fintype.card_prod, PartnerMagnetic,
    Fintype.card_fin, ← pow_two]
  exact partnerSpin_count (Jp s)

private theorem partnerPulledRotor_linearIndependent {s : IdleLaw.Setting} (H : Harmonics) :
    LinearIndependent ℂ (partnerPulledRotor (s := s) H) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have hc (j : PartnerSpinIndex s) : Continuous (partnerPulledRotor H j) := by
    have he : partnerPulledRotor H j =
        (fun g => (Real.sqrt (2*j.1.val+1 : ℝ) : ℂ) * partnerCoverRotation H j.1.val g j.2.2 j.2.1) :=
      funext (partnerRotorRead_cover H j)
    rw [he]
    exact continuous_const.mul ((partnerCoverRotation_continuous H _).matrix_elem _ _)
  have h0 : (∫ g : SU2, (∑ j, c j * partnerPulledRotor H j g * partnerPulledRotor H i g) ∂haar) = 0 := by
    have he (g : SU2) : ∑ j, c j * partnerPulledRotor H j g = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h g
    simp_rw [← Finset.sum_mul, he, zero_mul, integral_zero]
  rw [integral_finsetSum] at h0
  · simp_rw [mul_assoc, integral_const_mul, partnerPulledRotor, partnerRotorRead_cover_gram] at h0
    simpa [mul_ite] using h0
  · intro j _
    exact ((continuous_const.mul (hc j)).mul (hc i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private def partnerPulledRotorBasis {s : IdleLaw.Setting} (H : Harmonics) :
    Module.Basis (PartnerSpinIndex s) ℂ (partnerSpinPolynomialSpace (2*Jp s)) := by
  let v (a : PartnerSpinIndex s) : partnerSpinPolynomialSpace (2*Jp s) :=
    ⟨partnerPulledRotor H a, partnerPulledRotor_mem H a⟩
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (partnerSpinPolynomialSpace (2*Jp s)).subtype
    exact partnerPulledRotor_linearIndependent H
  exact basisOfLinearIndependentOfCardEqFinrank' v hv
    (le_antisymm hv.fintype_card_le_finrank
      ((partnerSpinPolynomialSpace_finrank_le (2*Jp s)).trans_eq (partnerSpinIndex_card s).symm))

private theorem partnerPulledRotorBasis_apply {s : IdleLaw.Setting} (H : Harmonics)
    (a : PartnerSpinIndex s) :
    ((partnerPulledRotorBasis H a : partnerSpinPolynomialSpace (2*Jp s)) : SU2 → ℂ) =
      partnerPulledRotor H a := by
  unfold partnerPulledRotorBasis
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The actual real polynomial frame belongs to the span of the normalized
literal spherical matrix coefficients pointwise on every proper rotation. -/
theorem partnerFrame_spherical_expansion {s : IdleLaw.Setting} {μ : Measure Mat3}
    (H : Harmonics) (D : PartnerFrame.Data s μ) :
    ∃ C : Matrix (PartnerSpinIndex s) (Fin D.n) ℝ,
      ∀ j h, spinFrame h → D.basis j h =
        ∑ a, (C a j : ℂ) * (partnerRotorRead H a h : ℂ) := by
  let B := partnerPulledRotorBasis (s := s) H
  let V (j : Fin D.n) : partnerSpinPolynomialSpace (2*Jp s) :=
    ⟨fun g => D.basis j (MovingSpinCover.cover g).val, partnerFrame_degree_mem (D.angular j)⟩
  let c (j : Fin D.n) (a : PartnerSpinIndex s) : ℂ := B.repr (V j) a
  refine ⟨fun a j => (c j a).re, fun j h hh => ?_⟩
  let G : VacancySO3 := ⟨h, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr hh.1, hh.2⟩⟩
  obtain ⟨g,hg⟩ := MovingSpinCover.cover_surjective G
  have hval : (MovingSpinCover.cover g).val = h := congrArg Subtype.val hg
  have hb (a : PartnerSpinIndex s) : (B a).val g = (partnerRotorRead H a h : ℂ) := by
    rw [show B = partnerPulledRotorBasis H from rfl, partnerPulledRotorBasis_apply,
      partnerPulledRotor, hval]
  let evalG : partnerSpinPolynomialSpace (2*Jp s) →ₗ[ℂ] ℂ :=
    (LinearMap.proj g).comp (partnerSpinPolynomialSpace (2*Jp s)).subtype
  have he : (∑ a, c j a * (partnerRotorRead H a h : ℂ)) = D.basis j h := by
    have he' := congrArg evalG (B.sum_repr (V j))
    rw [map_sum] at he'
    simp only [map_smul] at he'
    change (∑ a, c j a * (B a).val g) = D.basis j (MovingSpinCover.cover g).val at he'
    simpa only [hb, hval] using he'
  have him : (D.basis j h).im = 0 := by
    have h := congrArg Complex.im (D.realBasis j h hh)
    rw [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · simpa [Complex.re_sum, Complex.mul_re] using (congrArg Complex.re he).symm
  · simp [Complex.im_sum, Complex.mul_im, him]

/-- The literal rotor coefficients satisfy every input of the angular frame
comparison for the given canonical frame and original uniform-frame law. -/
def partnerRotorBasis_ofUniformFrames {s : IdleLaw.Setting} {μ : Measure Mat3}
    (H : Harmonics) (D : PartnerFrame.Data s μ) (hμ : uniformFrames μ) : PartnerRotorBasis H D := by
  let ex := partnerFrame_spherical_expansion H D
  letI := hμ.1
  exact ⟨partnerRotorRead_memLp H, partnerRotorRead_gram hμ H,
    Classical.choose ex, Classical.choose_spec ex⟩

end QG.Scalar.Microscopic
