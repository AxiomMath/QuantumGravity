import QG.Geometry.Constraints.Wall
import QG.Oscillator.Ladders
import QG.Oscillator.Symmetrize

/-! Weyl quantization descends to commutative symbols: the two-sided
multiplications commute because the canonical commutators are central. -/

noncomputable section
open MvPolynomial
namespace QG.Oscillator
open ScalarModel QG.Geometry

abbrev CoreOp (n : ℕ) := Module.End ℂ (CorePoly n)
abbrev PhasePoly (n : ℕ) := MvPolynomial (Variable n) ℂ

variable {n : ℕ} {hbar : ℝ}

theorem polyOp_q (i : Fin n) (p : CorePoly n) : polyOp hbar (.inl i) p = X i * p := rfl

theorem polyOp_p (i : Fin n) (p : CorePoly n) :
    polyOp hbar (.inr i) p = Complex.I • (X i * p - (hbar : ℂ) • pderiv i p) := rfl

theorem qp_commutator (i j : Fin n) :
    polyOp hbar (.inl i) * polyOp hbar (.inr j) -
      polyOp hbar (.inr j) * polyOp hbar (.inl i) =
        (if i = j then Complex.I * (hbar : ℂ) else 0) • (1 : CoreOp n) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, Module.End.mul_apply, polyOp_q, polyOp_p, pderiv_mul,
    pderiv_X, Pi.single_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_C_mul]
  split <;> simp <;> ring

theorem pp_commute (i j : Fin n) :
    Commute (polyOp hbar (.inr i)) (polyOp hbar (.inr j)) := by
  show polyOp hbar (.inr i) * polyOp hbar (.inr j) =
    polyOp hbar (.inr j) * polyOp hbar (.inr i)
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, polyOp_p, map_smul, map_sub, pderiv_mul,
    pderiv_commute i j, pderiv_X, Pi.single_apply, @eq_comm _ i j]
  simp only [smul_eq_C_mul]
  ring

theorem polyOp_commutator (v w : Variable n) :
    ∃ z : ℂ, polyOp hbar v * polyOp hbar w - polyOp hbar w * polyOp hbar v =
      z • (1 : CoreOp n) := by
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      refine ⟨0, ?_⟩
      rw [zero_smul, sub_eq_zero]
      apply LinearMap.ext
      intro p
      exact mul_left_comm (X i) (X j) p
    | inr j => exact ⟨_, qp_commutator i j⟩
  | inr i =>
    cases w with
    | inl j =>
      rw [← neg_sub, qp_commutator]
      exact ⟨-_, (neg_smul _ _).symm⟩
    | inr j => exact ⟨0, by rw [zero_smul, sub_eq_zero]; exact pp_commute i j⟩

def jordan : CoreOp n →ₗ[ℂ] Module.End ℂ (CoreOp n) :=
  (2 : ℂ)⁻¹ • (LinearMap.mul ℂ (CoreOp n) + (LinearMap.mul ℂ (CoreOp n)).flip)

theorem jordan_apply (A B : CoreOp n) :
    jordan A B = (2 : ℂ)⁻¹ • (A * B + B * A) := rfl

theorem jordan_commute (v w : Variable n) :
    Commute (jordan (polyOp hbar v)) (jordan (polyOp hbar w)) := by
  let A := polyOp hbar v
  let B := polyOp hbar w
  show jordan A * jordan B = jordan B * jordan A
  apply LinearMap.ext
  intro T
  have h : (A * B - B * A) * T = T * (A * B - B * A) := by
    obtain ⟨z, hz⟩ := polyOp_commutator (hbar := hbar) v w
    unfold A B
    rw [hz, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [sub_mul, mul_sub] at h
  simp only [Module.End.mul_apply, jordan_apply, mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 2
  simp only [mul_add, add_mul, mul_assoc] at h ⊢
  rw [sub_eq_iff_eq_add.mp h]
  abel

open scoped IsMulCommutative
def jordanAction (hbar : ℝ) : PhasePoly n →ₐ[ℂ] Module.End ℂ (CoreOp n) := by
  let generators : Variable n → Module.End ℂ (CoreOp n) := fun v => jordan (polyOp hbar v)
  let S := Algebra.adjoin ℂ (Set.range generators)
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ _
    exact jordan_commute v w)
  exact S.val.comp (MvPolynomial.aeval fun v =>
    (⟨generators v, Algebra.subset_adjoin (Set.mem_range_self v)⟩ : S))

theorem jordanAction_X (v : Variable n) :
    jordanAction hbar (X v) = jordan (polyOp hbar v) := by
  simp only [jordanAction, AlgHom.comp_apply, aeval_X]
  rfl

/-- Quantization of the commutative polynomial itself on the polynomial part of a wave. -/
def weyl (hbar : ℝ) : PhasePoly n →ₗ[ℂ] CoreOp n where
  toFun p := jordanAction hbar p 1
  map_add' p q := by rw [map_add]; rfl
  map_smul' z p := by rw [map_smul]; rfl

theorem weyl_one : weyl hbar (1 : PhasePoly n) = 1 := by
  change jordanAction hbar 1 1 = _
  rw [map_one (jordanAction hbar (n := n))]
  rfl

theorem weyl_X_mul (v : Variable n) (p : PhasePoly n) :
    weyl hbar (X v * p) = jordan (polyOp hbar v) (weyl hbar p) := by
  change jordanAction hbar _ 1 = _
  rw [map_mul, jordanAction_X]
  rfl

theorem polyOrder_eq_weyl (l : List (Variable n)) :
    polyOrder hbar l = weyl hbar (l.map X).prod :=
  polyOrder_of_jordan hbar (weyl hbar) weyl_one (fun v p => weyl_X_mul v p) l

theorem polyQuant_eq_weyl (q : SymbolPoly n) :
    polyQuant hbar q = weyl hbar (symbol q) := by
  induction q with
  | nil => simp [polyQuant, symbol]
  | cons m q ih =>
    change (m.1 : ℂ) • polyOrder hbar m.2 + polyQuant hbar q =
      weyl hbar (C (m.1 : ℂ) * (m.2.map X).prod + symbol q)
    rw [map_add, ← smul_eq_C_mul, map_smul, ih, polyOrder_eq_weyl]

theorem quantize_eq_of_real {q r : SymbolPoly n}
    (h : ∀ x, polynomialValue q (realPoint x) = polynomialValue r (realPoint x))
    (hh : 0 < hbar) {f : Wave n} (hf : Hermite hbar f) :
    quantize hbar q f = quantize hbar r f := by
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  rw [quantize_realize hh, quantize_realize hh, polyQuant_eq_weyl,
    polyQuant_eq_weyl, symbol_eq_of_real h]

def radiusSq (n : ℕ) : PhasePoly n := ∑ v : Variable n, X v ^ 2

theorem radial_symbol (n k : ℕ) (r : ℝ) :
    symbol (radialList n k r) = (r : ℂ) • radiusSq n ^ k := by
  apply MvPolynomial.funext
  intro z
  rw [eval_symbol, radialList_value, smul_eq_C_mul]
  simp [radiusSq]

theorem addWall_quant (b : Series) (d : ℕ) (w : Wall) (p : SymbolPoly n) :
    polyQuant hbar (addWall b d w p) =
      polyQuant hbar p + (↑(w.val * b.wall d) : ℂ) • weyl hbar (radiusSq n ^ (d/2 + 1)) := by
  rw [addWall, polyQuant_eq_weyl, show ∀ q : SymbolPoly n,
    symbol (p ++ q) = symbol p + symbol q by intro q; simp [symbol],
    radial_symbol, map_add, map_smul, polyQuant_eq_weyl]

end QG.Oscillator
