import QG.Construction.Regulation
import Mathlib.Algebra.MvPolynomial.Funext

/-! Total jets on finite real phase planes and their complexifications.
The list presentation allows cancellations and permutations of factors. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {m n g s g' s' d : ℕ} {c : Constants} {C : Chart c} {b b' : Series}
  {B : Resolution g s} {B' : Resolution g' s'}

/-- The commutative polynomial represented by the symbol list. -/
def symbol (p : SymbolPoly n) : MvPolynomial (Variable n) ℂ :=
  (p.map fun a => MvPolynomial.C (a.1 : ℂ) * (a.2.map MvPolynomial.X).prod).sum

theorem eval_symbol (p : SymbolPoly n) (z : Variable n → ℂ) :
    MvPolynomial.eval z (symbol p) = polynomialValue p z := by
  simp [symbol, polynomialValue, map_list_sum, map_list_prod, Function.comp_def]

/-- Assemble a real phase vector from either component of complex coordinates. -/
def phasePart (f : ℂ → ℝ) (z : Variable n → ℂ) : Phase n :=
  (WithLp.toLp 2 (fun i => f (z (.inl i))), WithLp.toLp 2 (fun i => f (z (.inr i))))

theorem realPoint_phasePart (f : ℂ → ℝ) (z : Variable n → ℂ) (i : Variable n) :
    realPoint (phasePart f z) i = (f (z i) : ℂ) := by
  cases i <;> rfl

/-- Extend over one complex coordinate at a time using the infinite real line
in each copy of ℂ. This also works for the zero-dimensional plane. -/
theorem symbol_eq_of_real {p q : SymbolPoly n}
    (h : ∀ x, polynomialValue p (realPoint x) = polynomialValue q (realPoint x)) :
    symbol p = symbol q := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  have hreal : realPoint (phasePart Complex.re z) = z := by
    funext i
    rw [realPoint_phasePart]
    obtain ⟨t, ht⟩ := hz i (Set.mem_univ i)
    rw [← ht, Complex.ofReal_re]
  rw [eval_symbol, eval_symbol, ← hreal]
  exact h _

theorem polynomialValue_ext {p q : SymbolPoly n}
    (h : ∀ x, polynomialValue p (realPoint x) = polynomialValue q (realPoint x)) :
    polynomialValue p = polynomialValue q := by
  funext z
  rw [← eval_symbol, ← eval_symbol, symbol_eq_of_real h]

theorem jet_unique {p q : SymbolPoly (g+s)} (hp : Jet C b B d p) (hq : Jet C b B d q) :
    polynomialValue p = polynomialValue q :=
  polynomialValue_ext fun x => (hp x).trans (hq x).symm

theorem wall_unique {p p' q q' : SymbolPoly (g+s)} {w : Wall}
    (hp : Jet C b B d p) (hp' : Jet C b B d p')
    (hq : WallAdded b d w p q) (hq' : WallAdded b d w p' q') :
    polynomialValue q = polynomialValue q' := by
  apply polynomialValue_ext
  intro x
  rw [hq x, hq' x, jet_unique hp hp']

theorem germ_prefix (h : ∀ j ≤ d, b.coeff j = b'.coeff j) :
    b.germ C d = b'.germ C d := by
  funext z
  unfold Series.germ
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem jet_prefix (h : ∀ j ≤ d, b.coeff j = b'.coeff j) (p : SymbolPoly (g+s)) :
    Jet C b B d p ↔ Jet C b' B d p := by
  unfold Jet
  rw [germ_prefix h]

/-- For cutoffs through four the entire germ in the jet definition is
exactly the ADM energy, without a differentiability hypothesis. -/
theorem germ_protected (b : Series) (C : Chart c) (hd : d ≤ 4) :
    b.germ C d = C.energy := by
  funext z
  unfold Series.germ
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [b.protect j (by omega)]
  rfl

theorem jet_protected_iff (hd : d ≤ 4) (p : SymbolPoly (g+s)) :
    Jet C b B d p ↔ ∀ x, polynomialValue p (realPoint x) =
      ((∑ j ∈ Finset.range (d+1), iteratedDeriv j
        (fun t : ℝ => C.energy (liftLabel B (t • x))) 0 / (j.factorial : ℝ)) : ℝ) := by
  unfold Jet
  rw [germ_protected b C hd]

theorem jet_protected (hd : d ≤ 4) {p q : SymbolPoly (g+s)}
    (hp : Jet C b B d p) (hq : Jet C b' B d q) :
    polynomialValue p = polynomialValue q :=
  jet_unique hp ((jet_protected_iff hd q).mpr ((jet_protected_iff hd q).mp hq))

/-- Linear parametrization of the plane. -/
def liftLinear (B : Resolution g s) : Phase (g+s) →ₗ[ℝ] Label where
  toFun := liftLabel B
  map_add' x y := by
    simp [liftLabel, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp [liftLabel, Finset.smul_sum, mul_smul]

@[simp] theorem partialD_zero (i : Axis) : partialD 0 i = 0 := by
  funext x
  simp [partialD]

@[simp] theorem energy_zero (C : Chart c) : C.energy 0 = 0 := by
  simp [Chart.energy, adm, C.origin.1, grad2]

theorem jet_zero (C : Chart c) (b : Series) (B : Resolution g s) : Jet C b B 0 [] := by
  rw [jet_protected_iff (by decide)]
  intro x
  have hl : liftLabel B 0 = 0 := map_zero (liftLinear B)
  simp [polynomialValue, hl]

theorem jet_real_restrict {p : SymbolPoly (g+s)} {q : SymbolPoly (g'+s')}
    (hp : Jet C b B d p) (hq : Jet C b B' d q)
    {x : Phase (g+s)} {y : Phase (g'+s')} (h : liftLabel B x = liftLabel B' y) :
    polynomialValue p (realPoint x) = polynomialValue q (realPoint y) := by
  have he : (fun t : ℝ => b.germ C d (liftLabel B (t • x))) =
      (fun t : ℝ => b.germ C d (liftLabel B' (t • y))) := by
    change (liftLinear B) x = (liftLinear B') y at h
    funext t
    change b.germ C d (liftLinear B (t • x)) = b.germ C d (liftLinear B' (t • y))
    rw [map_smul, map_smul, h]
  rw [hp x, hq y, he]

private def onLine (p : SymbolPoly n) (z : Variable n → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C ((z i).re : ℂ) + Polynomial.C ((z i).im : ℂ) * Polynomial.X) (symbol p)

private theorem eval_onLine (p : SymbolPoly n) (z : Variable n → ℂ) (t : ℂ) :
    Polynomial.eval t (onLine p z) =
      polynomialValue p (fun i => (z i).re + (z i).im * t) := by
  rw [← eval_symbol]
  unfold onLine
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
  congr 1
  apply MvPolynomial.ringHom_ext <;> intro <;>
    simp [Polynomial.coe_evalRingHom, MvPolynomial.eval₂Hom_X']

/-- Two different planes can share a complex point without a chosen map
between their coordinate spaces. Continue along Re z + t Im z up to t = i. -/
theorem polynomialValue_restrict {p : SymbolPoly n} {q : SymbolPoly m}
    {z : Variable n → ℂ} {w : Variable m → ℂ}
    (h : ∀ t : ℝ,
      polynomialValue p (realPoint (phasePart Complex.re z + t • phasePart Complex.im z)) =
      polynomialValue q (realPoint (phasePart Complex.re w + t • phasePart Complex.im w))) :
    polynomialValue p z = polynomialValue q w := by
  have line {k : ℕ} (v : Variable k → ℂ) (t : ℝ) :
      realPoint (phasePart Complex.re v + t • phasePart Complex.im v) =
      fun i => (v i).re + (v i).im * (t : ℂ) := by
    funext i
    cases i <;> simp [realPoint, phasePart, mul_comm]
  have he : onLine p z = onLine q w := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_onLine, ← line]
    exact h t
  have hI := congrArg (Polynomial.eval Complex.I) he
  simpa only [eval_onLine, Complex.re_add_im] using hI

theorem jet_restrict {p : SymbolPoly (g+s)} {q : SymbolPoly (g'+s')}
    (hp : Jet C b B d p) (hq : Jet C b B' d q)
    {z : Variable (g+s) → ℂ} {w : Variable (g'+s') → ℂ}
    (hr : part B Complex.re z = part B' Complex.re w)
    (hi : part B Complex.im z = part B' Complex.im w) :
    polynomialValue p z = polynomialValue q w := by
  apply polynomialValue_restrict
  intro t
  apply jet_real_restrict hp hq
  change liftLinear B (phasePart Complex.re z + t • phasePart Complex.im z) =
    liftLinear B' (phasePart Complex.re w + t • phasePart Complex.im w)
  rw [map_add, map_smul, map_add, map_smul]
  exact congrArg₂ (· + ·) hr (congrArg (t • ·) hi)

/-- Entire symbols obtained from these jets automatically agree on all
intersections, even for unrelated sites. -/
theorem intrinsic_of_entire {r : Regulator c} {F : ∀ a, Point a → ℂ}
    (hF : ∀ a, EntireSymbol r a (F a)) : Intrinsic r F := by
  intro a a' z w hr hi
  obtain ⟨_, p, hp, hl, _⟩ := hF a
  obtain ⟨_, q, hq, hl', _⟩ := hF a'
  have he : (fun d => polynomialValue (p d) z) = fun d => polynomialValue (q d) w :=
    funext fun d => jet_restrict (hp d) (hq d) hr hi
  have hz : z ∈ Metric.closedBall 0 (‖z‖ + 1) := by simp
  have hw : w ∈ Metric.closedBall 0 (‖w‖ + 1) := by simp
  have ht := (hl _ (by positivity)).tendsto_at hz
  rw [he] at ht
  exact tendsto_nhds_unique ht ((hl' _ (by positivity)).tendsto_at hw)

end QG.Geometry
