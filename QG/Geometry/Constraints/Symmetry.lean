import QG.Geometry.Constraints.Parity

/-! The two parity tests at every spatial derivative order and on complex intersections of
the planes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

theorem covariant_scale (h : Metric3) (r : ℝ) (T : CovTensor) :
    covariant h (r • T) = r • covariant h T := by
  funext l x
  cases l with
  | nil => simp [covariant]
  | cons i js =>
    change partialD (fun y => r * T js y) i x -
      (∑ a : Fin js.length, ∑ k, gamma3 h x k i js[a] * (r * T (js.set a.val k) x)) =
      r * (covariant h T (i :: js) x)
    simp only [partialD_scale, covariant, mul_sub, Finset.mul_sum]
    simp only [mul_left_comm r]

theorem covariant_iterate_scale (h : Metric3) (r : ℝ) (T : CovTensor) (k : ℕ) :
    (covariant h)^[k] (r • T) = r • (covariant h)^[k] T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, covariant_scale]

namespace Parity

def changes : Parity → SourceTensor → Bool
  | reversal, a => a == .curvature || a == .velocity
  | scalar, a => a == .velocity || a == .gradient

def sign (e : Parity) (a : SourceTensor) : ℝ := if e.changes a then -1 else 1

variable {c : Constants} {z : Label} {j : ℕ}

theorem base (e : Parity) (C : Chart c) (hz : smallData C.radius z) (a : SourceTensor) :
    baseTensor C (e.act z) a = e.sign a • baseTensor C z a := by
  funext l x
  have hφ : ⇑(scalar.act z).1.2 = -⇑z.1.2 := rfl
  have hπ : (scalar.act z).2.2 x = -z.2.2 x := rfl
  have hπ' : (reversal.act z).2.2 x = -z.2.2 x := rfl
  simp only [baseTensor, solve e C hz, metric_act, Pi.smul_apply, smul_eq_mul]
  cases e <;> cases a <;> rcases l with _ | ⟨i, _ | ⟨j, _ | l⟩⟩ <;>
    simp [sign, changes, piTensor_reversal, hφ, hπ, hπ', neg_div, dot3_neg_right] <;> try rfl
  ring

theorem product (e : Parity) (C : Chart c) (hz : smallData C.radius z)
    (x : Space3) (l : List Factor) (indices : List Axis) :
    tensorProductAt C (e.act z) x l indices =
      (-1 : ℝ) ^ (l.countP fun a => e.changes a.field) * tensorProductAt C z x l indices := by
  induction l generalizing indices with
  | nil => simp [tensorProductAt]
  | cons a l ih =>
    simp only [tensorProductAt, solve e C hz, metric_act, base e C hz, covariant_iterate_scale,
      Pi.smul_apply, smul_eq_mul, ih, List.countP_cons, pow_add, sign]
    split <;> ring

theorem density (e : Parity) (C : Chart c) (hz : smallData C.radius z) (ν : Contraction j) :
    ν.density C (e.act z) = ν.density C z := by
  have he : Even (ν.factors.countP fun a => e.changes a.field) := by
    cases e
    · exact ν.reversal
    · exact ν.reflection
  funext x
  simp only [Contraction.density, solve e C hz, metric_act, product e C hz, he.neg_one_pow,
    one_mul]

theorem germ (e : Parity) (C : Chart c) (hz : smallData C.radius z) (b : Series) (d : ℕ) :
    b.germ C d (e.act z) = b.germ C d z := by
  simp only [Series.germ, energy e C hz, density e C hz]

variable {g s g' s' d : ℕ} {C : Chart c} {b : Series}
  {B : Resolution g s} {B' : Resolution g' s'}
  {p : SymbolPoly (g+s)} {q : SymbolPoly (g'+s')}

theorem jet_real (e : Parity) (hp : Jet C b B d p) (hq : Jet C b B' d q)
    {x : Phase (g+s)} {y : Phase (g'+s')} (h : e.act (liftLabel B x) = liftLabel B' y) :
    polynomialValue p (realPoint x) = polynomialValue q (realPoint y) := by
  have he : (fun t : ℝ => b.germ C d (liftLabel B (t • x))) =ᶠ[𝓝 0]
      (fun t : ℝ => b.germ C d (liftLabel B' (t • y))) := by
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ x)
    filter_upwards [ht.eventually (smallData_lift B C.radii.1)] with t hsmall
    rw [← e.germ C hsmall b d]
    change e.act (liftLinear B x) = liftLinear B' y at h
    change b.germ C d (e.act (liftLinear B (t • x))) = b.germ C d (liftLinear B' (t • y))
    rw [map_smul, map_smul, map_smul, h]
  rw [hp x, hq y]
  simp_rw [he.iteratedDeriv_eq]

theorem jet (e : Parity) (hp : Jet C b B d p) (hq : Jet C b B' d q)
    {z : Variable (g+s) → ℂ} {w : Variable (g'+s') → ℂ}
    (hr : e.act (part B Complex.re z) = part B' Complex.re w)
    (hi : e.act (part B Complex.im z) = part B' Complex.im w) :
    polynomialValue p z = polynomialValue q w := by
  apply polynomialValue_restrict
  intro t
  apply jet_real e hp hq
  change e.act (liftLinear B (phasePart Complex.re z + t • phasePart Complex.im z)) =
    liftLinear B' (phasePart Complex.re w + t • phasePart Complex.im w)
  simp only [map_add, map_smul]
  exact congrArg₂ (· + ·) hr (congrArg (t • ·) hi)

end Parity
end QG.Geometry
