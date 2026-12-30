import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickRecurrence
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedPolynomialLadders

/-! Wick contractions of the ordinary field on the physical Fock vacuum. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Laboratory MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open CoherentPolynomial

private abbrev LabelAmplitude := {f : Amp // Amplitude f}

private def polynomialSum : (n : ℕ) → (Fin n → CoherentPolynomial) → CoherentPolynomial
  | 0, _ => .const 0
  | n+1, f => .add (f 0) (polynomialSum n (fun i => f i.succ))

private def polyScalar (a : ℂ) (P : CoherentPolynomial) := CoherentPolynomial.mul (.const a) P

private def fieldPolynomial (f : LabelAmplitude) (P : CoherentPolynomial) : CoherentPolynomial :=
  .add (P.create f) (P.contraction f.val)

private theorem polynomialSum_eval (n : ℕ) (P : Fin n → CoherentPolynomial) (ℓ : LabelAmplitude → ℂ) :
    (polynomialSum n P).evalAt ℓ = ∑ i, (P i).evalAt ℓ := by
  induction n with
  | zero => simp [polynomialSum,evalAt]
  | succ n ih => simp [polynomialSum,evalAt,Fin.sum_univ_succ,ih]

private theorem polynomialSum_contraction_eval (n : ℕ) (P : Fin n → CoherentPolynomial)
    (ℓ : LabelAmplitude → ℂ) (f : Amp) :
    ((polynomialSum n P).contraction f).evalAt ℓ = ∑ i, ((P i).contraction f).evalAt ℓ := by
  induction n with
  | zero => simp [polynomialSum,CoherentPolynomial.contraction,evalAt]
  | succ n ih => simp [polynomialSum,CoherentPolynomial.contraction,evalAt,Fin.sum_univ_succ,ih]

private theorem contraction_commute_eval (P : CoherentPolynomial) (f g : Amp) (ℓ : LabelAmplitude → ℂ) :
    ((P.contraction f).contraction g).evalAt ℓ = ((P.contraction g).contraction f).evalAt ℓ := by
  induction P with
  | const => rfl
  | pairing => rfl
  | add P Q hP hQ =>
    simp only [CoherentPolynomial.contraction,evalAt]
    rw [hP,hQ]
  | mul P Q hP hQ =>
    simp only [CoherentPolynomial.contraction,evalAt]
    rw [hP,hQ]
    ring

set_option backward.isDefEq.respectTransparency false in
private theorem polynomial_eval_line_deriv (P : CoherentPolynomial) (f : Amp) (ℓ : LabelAmplitude → ℂ) :
    HasDerivAt (fun t : ℝ => P.evalAt (fun g => ℓ g + (t : ℂ) * pairAmp f g.val))
      (P.contraction f |>.evalAt ℓ) 0 := by
  have hReal := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  induction P with
  | const z => simpa only [evalAt,CoherentPolynomial.contraction] using hasDerivAt_const (0 : ℝ) z
  | pairing g =>
    simpa only [evalAt,CoherentPolynomial.contraction,Complex.ofReal_one,one_mul] using (hReal.mul_const (pairAmp f g.val)).const_add (ℓ g)
  | add P Q hP hQ =>
    simp only [evalAt,CoherentPolynomial.contraction]
    exact hP.add hQ
  | mul P Q hP hQ =>
    have hm := hP.mul hQ
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at hm
    simp only [evalAt,CoherentPolynomial.contraction]
    exact hm

private theorem fieldPolynomial_congr {P Q : CoherentPolynomial}
    (h : ∀ ℓ, P.evalAt ℓ = Q.evalAt ℓ) (f : LabelAmplitude) (ℓ : LabelAmplitude → ℂ) :
    (fieldPolynomial f P).evalAt ℓ = (fieldPolynomial f Q).evalAt ℓ := by
  have hEq : (fun t : ℝ => P.evalAt (fun g => ℓ g + (t : ℂ) * pairAmp f.val g.val)) =
      (fun t : ℝ => Q.evalAt (fun g => ℓ g + (t : ℂ) * pairAmp f.val g.val)) := funext fun _ => h _
  have hC : (P.contraction f.val).evalAt ℓ = (Q.contraction f.val).evalAt ℓ :=
    (polynomial_eval_line_deriv P f.val ℓ).unique (hEq.symm ▸ polynomial_eval_line_deriv Q f.val ℓ)
  simp only [fieldPolynomial,create,evalAt,h,hC]

private theorem fieldPolynomial_sum (n : ℕ) (P : Fin n → CoherentPolynomial)
    (f : LabelAmplitude) (ℓ : LabelAmplitude → ℂ) :
    (fieldPolynomial f (polynomialSum n P)).evalAt ℓ = ∑ j, (fieldPolynomial f (P j)).evalAt ℓ := by
  simp only [fieldPolynomial,create,evalAt,polynomialSum_eval,polynomialSum_contraction_eval,
    Finset.mul_sum,Finset.sum_add_distrib]

private theorem fieldPolynomial_scalar (a : ℂ) (P : CoherentPolynomial)
    (f : LabelAmplitude) (ℓ : LabelAmplitude → ℂ) :
    (fieldPolynomial f (polyScalar a P)).evalAt ℓ = a * (fieldPolynomial f P).evalAt ℓ := by
  simp only [fieldPolynomial,polyScalar,create,CoherentPolynomial.contraction,evalAt,zero_mul,zero_add]
  ring

private def fieldWordPolynomial {ι : Type*} (g : ι → LabelAmplitude) : List ι → CoherentPolynomial
  | [] => .const 1
  | i :: rest => fieldPolynomial (g i) (fieldWordPolynomial g rest)

private theorem fieldWordPolynomial_contraction {ι : Type*} (g : ι → LabelAmplitude) (f : Amp)
    (xs : List ι) (ℓ : LabelAmplitude → ℂ) :
    ((fieldWordPolynomial g xs).contraction f).evalAt ℓ =
      ∑ j : Fin xs.length, pairAmp f (g xs[j.val]).val *
        (fieldWordPolynomial g (xs.eraseIdx j.val)).evalAt ℓ := by
  induction xs generalizing ℓ with
  | nil => simp [fieldWordPolynomial,CoherentPolynomial.contraction,evalAt]
  | cons i rest ih =>
    rw [fieldWordPolynomial]
    let P := fieldWordPolynomial g rest
    have hCCR : ((fieldPolynomial (g i) P).contraction f).evalAt ℓ =
        pairAmp f (g i).val * P.evalAt ℓ +
          (fieldPolynomial (g i) (P.contraction f)).evalAt ℓ := by
      simp only [fieldPolynomial,create,CoherentPolynomial.contraction,evalAt]
      rw [contraction_commute_eval P (g i).val f ℓ]
      rw [add_assoc]
    rw [hCCR]
    have hEq : ∀ t : LabelAmplitude → ℂ,
        (P.contraction f).evalAt t =
          (polynomialSum rest.length (fun j => polyScalar (pairAmp f (g rest[j.val]).val)
            (fieldWordPolynomial g (rest.eraseIdx j.val)))).evalAt t := by
      intro t
      simp only [polynomialSum_eval,polyScalar,evalAt]
      exact ih t
    rw [fieldPolynomial_congr hEq,fieldPolynomial_sum]
    simp only [fieldPolynomial_scalar,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,
      Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,List.eraseIdx_cons_zero,
      List.eraseIdx_cons_succ,fieldWordPolynomial,P]

private theorem fieldWordPolynomial_vacuum_eval {ι : Type*} (g : ι → LabelAmplitude) (xs : List ι) :
    (fieldWordPolynomial g xs).evalAt (fun _ => 0) = wickSum (fun i j => pairAmp (g i).val (g j).val) xs := by
  cases xs with
  | nil => simp only [fieldWordPolynomial,evalAt,wickSum]
  | cons i rest =>
    simp only [fieldWordPolynomial,fieldPolynomial,create,evalAt,zero_mul,zero_add]
    rw [fieldWordPolynomial_contraction,wickSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fieldWordPolynomial_vacuum_eval]
termination_by xs.length
decreasing_by
  have hn := List.length_eraseIdx_add_one j.isLt
  simp only [List.length_cons]
  omega

/-- Ordered products of maximal field operators. The list order gives
the order of the operator product, with the rightmost acting first. -/
def fieldGraphs {H : Hilbert} {ι : Type*} (A : ι → Spectrum H) (v : H.E) :
    List ι → H.E → Prop
  | [], y => y = v
  | i :: rest, y => ∃ z, fieldGraphs A v rest z ∧ Graph (A i).operator z y

/-- Every finite word of the ordinary fields on the physical vacuum has
its full sequence of maximal Stone graphs. Its vacuum expectation is the
sum of contractions of the actual one-particle pairings. -/
theorem fockVacuum_wick {H : Hilbert} {ι : Type*} (S : Sectors H)
    (g : ι → LabelAmplitude) (L : ∀ i, OneDateLadder S (g i).val) (xs : List ι) :
    ∃ y, fieldGraphs (fun i => (L i).Y) S.vac xs y ∧
      ⟪S.vac,y⟫_ℂ = wickSum (fun i j => pairAmp (g i).val (g j).val) xs := by
  have hWord : ∃ y, fieldGraphs (fun i => (L i).Y) S.vac xs y ∧
      (fieldWordPolynomial g xs).Represents S 0 y := by
    induction xs with
    | nil =>
      refine ⟨S.vac,rfl,fun {h} hh => ?_⟩
      change ⟪S.expVec h,S.expVec 0⟫_ℂ = _
      rw [S.coherent_pair hh zero_amplitude]
      simp only [fieldWordPolynomial,eval,evalAt,one_mul]
    | cons i rest ih =>
      obtain ⟨z,hz,hP⟩ := ih
      obtain ⟨a,d,hL,ha,hd⟩ := CoherentPolynomial.ladder (g i).property zero_amplitude (L i) hP
      obtain ⟨u,v,_,hv,ha',hd'⟩ := hL
      have hSum : v = d+a := by rw [ha',hd']; module
      refine ⟨v,⟨z,hz,hv⟩,fun {h} hh => ?_⟩
      rw [hSum,inner_add_right,hd hh,ha hh]
      have hPair : pairAmp (g i).val (0 : Amp) = 0 := by simp [pairAmp]
      simp only [fieldWordPolynomial,fieldPolynomial,annihilate,eval,hPair,evalAt,zero_mul,zero_add]
      ring
  obtain ⟨y,hy,hP⟩ := hWord
  refine ⟨y,hy,?_⟩
  have h := hP zero_amplitude
  change ⟪S.vac,y⟫_ℂ = _ at h
  rw [h]
  have hZero (f : LabelAmplitude) : pairAmp 0 f.val = 0 := by simp [pairAmp]
  have hZeroPair : pairAmp (0 : Amp) 0 = 0 := by simp [pairAmp]
  simpa only [eval,hZero,hZeroPair,Complex.exp_zero,mul_one] using fieldWordPolynomial_vacuum_eval g xs

end QG.Scalar.Dynamics.Radiation
