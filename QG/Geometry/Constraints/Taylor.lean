import QG.Geometry.Constraints.Jets
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! A concrete list of monomials for the total Taylor polynomial on any
resolution. The number of letters in each monomial controls its degree. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {n g s j k d : ℕ} {c : Constants} {C : Chart c} {b : Series} {B : Resolution g s}

theorem analytic_list_sum {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {l : List α} {f : α → E → ℝ} (h : ∀ a ∈ l, AnalyticAt ℝ (f a) x) :
    AnalyticAt ℝ (fun z => (l.map fun a => f a z).sum) x := by
  induction l with
  | nil => exact analyticAt_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).fun_add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- The finite sum uses all the selected solved integrals, with a possibly
different neighborhood for each finite cutoff. -/
theorem germ_analytic (h : AnalyticData C b B) (d : ℕ) :
    AnalyticAt ℝ (fun x => b.germ C d (liftLabel B x)) 0 := by
  apply h.1.fun_add
  apply Finset.analyticAt_fun_sum
  intro j _
  apply analytic_list_sum
  exact fun a ha => analyticAt_const.fun_mul (h.2.2 j a ha).2

/-- Restriction to a ray uses the diagonal of the actual iterated derivative.
No smoothness outside a neighborhood of zero is needed. -/
theorem iteratedDeriv_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : AnalyticAt ℝ f 0) (x : E) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => f (t • x)) 0 =
      iteratedFDeriv ℝ j f 0 (fun _ => x) := by
  obtain ⟨p, hp⟩ := hf
  let l := ContinuousLinearMap.toSpanSingleton ℝ x
  have h : HasFPowerSeriesAt f p (l 0) := by rwa [map_zero]
  obtain ⟨_, hline⟩ := h.compContinuousLinearMap
  obtain ⟨_, hball⟩ := hp
  change iteratedDeriv j (f ∘ l) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hline.factorial_smul, ← hball.factorial_smul]
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def, l,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

def phaseCoord (x : Phase n) : Variable n → ℝ := Sum.elim (fun i => x.1 i) (fun i => x.2 i)

def phaseBasis : Variable n → Phase n :=
  Sum.elim (fun i => (EuclideanSpace.basisFun (Fin n) ℝ i, 0))
    (fun i => (0, EuclideanSpace.basisFun (Fin n) ℝ i))

theorem realPoint_coord (x : Phase n) (i : Variable n) :
    realPoint x i = (phaseCoord x i : ℂ) := by
  cases i <;> rfl

theorem phase_sum (x : Phase n) : ∑ i, phaseCoord x i • phaseBasis i = x := by
  have coord (v : Coord n) : ∑ i, v i • EuclideanSpace.single i 1 = v := by
    simpa using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  rw [Fintype.sum_sum_type]
  apply Prod.ext <;> simp [phaseCoord, phaseBasis, Prod.fst_sum, Prod.snd_sum, coord]

theorem polynomialValue_append (p q : SymbolPoly n) (z : Variable n → ℂ) :
    polynomialValue (p ++ q) z = polynomialValue p z + polynomialValue q z := by
  simp [polynomialValue]

/-- Coefficients are divided by j! before collecting like terms. In
particular repetitions of a coordinate retain their multiplicity. -/
def homogeneous (f : Phase n → ℝ) (j : ℕ) : SymbolPoly n :=
  (Finset.univ : Finset (Fin j → Variable n)).toList.map fun a =>
    (iteratedFDeriv ℝ j f 0 (fun i => phaseBasis (a i)) / (j.factorial : ℝ), List.ofFn a)

theorem homogeneous_degree (f : Phase n → ℝ) {a : ℝ × List (Variable n)}
    (ha : a ∈ homogeneous f j) : a.2.length = j := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact List.length_ofFn

theorem homogeneous_real {f : Phase n → ℝ} (hf : AnalyticAt ℝ f 0) (j : ℕ) (x : Phase n) :
    polynomialValue (homogeneous f j) (realPoint x) =
      (iteratedDeriv j (fun t : ℝ => f (t • x)) 0 / (j.factorial : ℝ) : ℝ) := by
  rw [iteratedDeriv_ray hf]
  have expand := (iteratedFDeriv ℝ j f 0).map_sum (α := fun _ => Variable n)
    (fun _ i => phaseCoord x i • phaseBasis i)
  simp only [phase_sum] at expand
  rw [expand, Finset.sum_div, Complex.ofReal_sum]
  simp only [polynomialValue, homogeneous, List.map_map, Finset.sum_map_toList,
    Function.comp_apply, List.map_ofFn, List.prod_ofFn, realPoint_coord]
  apply Finset.sum_congr rfl
  intro a _
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  push_cast
  ring

/-- Degrees strictly below k, all taken from the same function f. -/
def taylorList (f : Phase n → ℝ) : ℕ → SymbolPoly n
  | 0 => []
  | k+1 => taylorList f k ++ homogeneous f k

theorem taylorList_degree {f : Phase n → ℝ} {a : ℝ × List (Variable n)}
    (ha : a ∈ taylorList f k) : a.2.length < k := by
  induction k with
  | zero => simp [taylorList] at ha
  | succ k ih =>
    rw [taylorList, List.mem_append] at ha
    rcases ha with h | h
    · exact Nat.lt_succ_of_lt (ih h)
    · exact Nat.lt_succ_of_le (homogeneous_degree f h).le

theorem taylorList_real {f : Phase n → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) (x : Phase n) :
    polynomialValue (taylorList f k) (realPoint x) =
      ((∑ j ∈ Finset.range k, iteratedDeriv j
        (fun t : ℝ => f (t • x)) 0 / (j.factorial : ℝ)) : ℝ) := by
  induction k with
  | zero => simp [taylorList, polynomialValue]
  | succ k ih =>
    rw [taylorList, polynomialValue_append, ih, homogeneous_real hf, Finset.sum_range_succ,
      Complex.ofReal_add]

/-- The function differentiated at order j here is the entire arity ≤ d
germ. Each earlier arity contributes through the final total degree. -/
def jetList (C : Chart c) (b : Series) (B : Resolution g s) (d : ℕ) : SymbolPoly (g+s) :=
  taylorList (fun x => b.germ C d (liftLabel B x)) (d+1)

theorem jetList_spec (h : AnalyticData C b B) (d : ℕ) :
    Jet C b B d (jetList C b B d) :=
  taylorList_real (germ_analytic h d) (d+1)

theorem jetList_degree {a : ℝ × List (Variable (g+s))} (ha : a ∈ jetList C b B d) :
    a.2.length ≤ d :=
  Nat.le_of_lt_succ (taylorList_degree ha)

end QG.Geometry
