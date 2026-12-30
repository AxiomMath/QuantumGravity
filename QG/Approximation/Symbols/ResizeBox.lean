import QG.Approximation.Symbols.ResizeJet

/-! Substitutions preserve both reflections, coefficient reality and independence of absent shape parameters, on arbitrary rectangles. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s G S a b d : ℕ} {P : Box a b → PhasePoly (g+s)}

theorem resize_diagonal (u : SourceTensor → ℂ) (A : PhasePoly (g+s)) :
    resize g s G S (diagonalMap (fun i => u (Slot.decode (g := g) (s := s) i).field) A) =
      diagonalMap (fun i => u (Slot.decode (g := G) (s := S) i).field) (resize g s G S A) := by
  let D (x y : ℕ) := diagonalMap
    (fun i : Variable (x+y) => u (Slot.decode (g := x) (s := y) i).field)
  have he : (resize g s G S).comp (D g s) = (D G S).comp (resize g s G S) := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨j,rfl⟩ := (Slot.coordinates g s).surjective i
    change resize g s G S (D g s (X j.coord)) = D G S (resize g s G S (X j.coord))
    simp only [D,diagonal_X,map_mul,MvPolynomial.algHom_C,Slot.decode_coord,resize_slot]
    rw [transferLetter]
    cases h : j.change G S with
    | none => simp
    | some k => simp only [diagonal_X,Slot.decode_coord,Slot.change_field h]; rfl
  exact DFunLike.congr_fun he A

theorem real_iff (A : PhasePoly (g+s)) :
    (∀ m, ((A.coeff m).re : ℂ) = A.coeff m) ↔ MvPolynomial.map (starRingEnd ℂ) A = A := by
  constructor
  · intro h
    ext1 m
    rw [coeff_map]
    exact Complex.conj_eq_iff_re.mpr (h m)
  intro h m
  apply Complex.conj_eq_iff_re.mp
  simpa only [coeff_map] using congrArg (fun B : PhasePoly (g+s) => B.coeff m) h

theorem resize_star (A : PhasePoly (g+s)) :
    MvPolynomial.map (starRingEnd ℂ) (resize g s G S A) =
      resize g s G S (MvPolynomial.map (starRingEnd ℂ) A) := by
  have he : (MvPolynomial.map (starRingEnd ℂ)).comp (resize g s G S).toRingHom =
      (resize g s G S).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        MvPolynomial.algHom_C,map_C]
      exact MvPolynomial.map_C _ _
    intro i
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_X]
    rcases resize_letter (g := g) (s := s) (G := G) (S := S) i with h|⟨j,h⟩
    · rw [h,map_zero]
    rw [h,map_X]
  exact DFunLike.congr_fun he A

theorem BoxPolynomial.resize (h : BoxPolynomial g s P) (G S : ℕ) :
    BoxPolynomial G S (fun θ => Approximation.resize g s G S (P θ)) := by
  refine ⟨family_map h.family (Approximation.resize g s G S).toLinearMap,?_,?_,?_⟩
  · intro θ
    rw [real_iff,resize_star,(real_iff _).mp (h.real _)]
  · intro e θ
    exact (resize_diagonal (g := g) (s := s) (G := G) (S := S)
      (fun j => e.sign j) (P θ)).symm.trans
        (congrArg (Approximation.resize g s G S) (h.even e θ))
  intro q θ η hq
  have he (x) := resize_diagonal (g := g) (s := s) (G := G) (S := S)
    (fun j => if scalarField j = q then 1 else 0) (P x)
  exact (he θ).symm.trans ((congrArg (Approximation.resize g s G S)
    (h.pure q θ η hq)).trans (he η))

theorem BoxPolynomial.smul (h : BoxPolynomial g s P)
    {r : Box a b → ℝ} (hr : Continuous r)
    (hp : ∀ q θ η, sameShape q θ η → r θ = r η ∨ diagonalMap (keep g s q) (P θ) = 0) :
    BoxPolynomial g s (fun θ => (r θ : ℂ) • P θ) := by
  refine ⟨family_smul h.family (Complex.continuous_ofReal.comp hr),?_,?_,?_⟩
  · intro θ m
    rw [coeff_smul,smul_eq_mul,Complex.re_ofReal_mul,Complex.ofReal_mul,h.real]
  · intro e θ
    rw [map_smul,h.even]
  intro q θ η hq
  rw [map_smul,map_smul,← h.pure q θ η hq]
  rcases hp q θ η hq with he|he <;> simp [he]

theorem BoxPolynomial.radial (g s a b d : ℕ) :
    BoxPolynomial (a := a) (b := b) g s (fun _ => symbol (radialLayer (g+s) d)) := by
  refine ⟨.const _,fun _ => symbol_re _,fun e _ => ?_,fun _ _ _ _ => rfl⟩
  have he : diagonalMap (signs g s e) (radiusSq (g+s)) = radiusSq (g+s) := by
    rw [radiusSq,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow,diagonal_X,mul_pow,← map_pow,sign_square,map_one,one_mul]
  unfold radialLayer
  split
  · rw [radial_symbol,map_smul,map_pow,he]
  simp [symbol]

end QG.Approximation
