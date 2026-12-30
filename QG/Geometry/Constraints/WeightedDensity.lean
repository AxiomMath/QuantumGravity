import QG.Geometry.Constraints.AnalyticBranch

/-! The solved densities on a single weighted space per derivative budget. Restriction to
test data identifies the actual integrands, including every spatial covariant derivative.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

namespace Fields

variable {c : Constants} {j : ℕ}

def base (z : Fields) (c : Constants) (p : Potentials) (a : SourceTensor) : CovTensor :=
  let h := z.metric c p
  let P := z.momentum c p
  fun indices x =>
    let v := Real.sqrt (h x).det
    match a, indices with
    | .ricci, [i,j] => ricci3 h x i j
    | .curvature, [i,j] =>
      c.gamma * ((h x * P x * h x) i j - h x i j * dot3 (h x) (P x) / 2) / v
    | .velocity, [] => z.pi x / v
    | .gradient, [i] => partialD z.phi i x
    | _, _ => 0

def tensor (z : Fields) (c : Constants) (p : Potentials) (x : Space3) :
    List Factor → List Axis → ℝ
  | [], _ => 1
  | a :: rest, indices =>
    let d := covariant (z.metric c p)
    (d^[a.derivatives] (z.base c p a.field)) (indices.take a.rank) x *
      z.tensor c p x rest (indices.drop a.rank)

def density (z : Fields) (c : Constants) (p : Potentials) (ν : Contraction j) (x : Space3) : ℝ :=
  let h := z.metric c p x
  Real.sqrt h.det * ∑ a : Fin (slots ν.factors) → Axis,
    z.tensor c p x ν.factors (List.ofFn a) *
      ∏ i, if i < ν.pair i then h⁻¹ (a i) (a (ν.pair i)) else 1

theorem density_label (C : Chart c) (ν : Contraction j) (z : Label) :
    (fields z).density c (C.solve z) ν = ν.density C z := by
  funext x
  have ht (l : List Factor) (i : List Axis) :
      (fields z).tensor c (C.solve z) x l i = tensorProductAt C z x l i := by
    induction l generalizing i with
    | nil => rfl
    | cons a l ih =>
      simp only [tensor, tensorProductAt, ih]
      rfl
  simp only [density, Contraction.density, ht]
  rfl

end Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s d e : ℕ} {f : E → Function3}

/-- A field with the faster decay can be used at the slower weight. -/
theorem SobGerm.offset {q : Bool} (h : SobGerm s d q f) (he : e ≤ d) :
    SobGerm s e false f := by
  obtain ⟨F, hz, ha, hF, _⟩ := h
  let L := forgetOrder (s+1) d (s+1) e
  refine ⟨L ∘ F, by rw [Function.comp_apply, hz, map_zero], (L.analyticAt _).comp ha,
    ?_, by simp⟩
  filter_upwards [hF] with y hy
  exact hy.trans (sobValue_forget le_rfl he (F y)).symm

namespace FieldBounds

variable {z : E → Fields} {p : E → Potentials} {j : ℕ} (H : FieldBounds s z p) (c : Constants)
include H

theorem base (a : SourceTensor) (l : List Axis) :
    SobGerm s 1 false (fun y => (z y).base c (p y) a l) := by
  cases a <;> rcases l with _ | ⟨i, _ | ⟨j, _ | l⟩⟩ <;>
    simp only [Fields.base] <;> try exact SobGerm.zero _ _ _
  · exact ((H.metric c).ricci i j).offset (by decide)
  · simp only [div_eq_mul_inv]
    exact ((((H.lower c i j).sub ((((H.metric c).entry i j).down.mul_left
      (H.trace c)).mul_const _)).scale c.gamma).mul_right (H.metric c).inv_density.down).down
  · simp only [div_eq_mul_inv]
    exact (H.pi.mul_right (H.metric c).inv_density.down).down
  · exact (H.phi.diff i).down

theorem factor (a : SourceTensor) (k n : ℕ) (hn : n+k ≤ s) (l : List Axis) :
    SobGerm n 1 false (fun y =>
      (covariant ((z y).metric c (p y)))^[k] ((z y).base c (p y) a) l) := by
  induction k generalizing n l with
  | zero => exact (H.base c a l).lower hn
  | succ k ih =>
    cases l with
    | nil =>
      simp only [Function.iterate_succ_apply', covariant]
      exact SobGerm.zero (E := E) n 1 false
    | cons i l =>
      simp only [Function.iterate_succ_apply', covariant]
      apply ((ih (n+1) (by omega) l).diff i).offset (by decide) |>.sub
      apply SobGerm.sum
      intro r _
      apply SobGerm.sum
      intro b _
      have hΓ := ((H.metric c).connection b i l[r]).lower (show n ≤ s+1 by omega)
      exact (hΓ.mul (ih n (by omega) (l.set r.val b))).offset (by decide)

theorem tensor (l : List Factor) (hl : ∀ a ∈ l, a.derivatives ≤ s) (i : List Axis) :
    Decay (7 * l.length) (fun y x => (z y).tensor c (p y) x l i) := by
  induction l generalizing i with
  | nil => exact Decay.const _
  | cons a l ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    have h := H.factor c a.field a.derivatives 0 (by simpa using hl a (by simp)) (i.take a.rank)
    exact h.decay.mul (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (i.drop a.rank))

theorem density (ν : Contraction j) (hν : ∀ a ∈ ν.factors, a.derivatives ≤ s) :
    Decay (7 * j) (fun y => (z y).density c (p y) ν) := by
  unfold Fields.density
  rw [← Nat.zero_add (7*j)]
  apply (H.metric c).density.decay.mul
  apply Decay.sum
  intro a _
  have ht := H.tensor c ν.factors hν (List.ofFn a)
  rw [ν.arity] at ht
  apply Decay.mul (d := 7*j) (e := 0) ht
  apply Decay.prod
  intro i _
  by_cases hi : i < ν.pair i
  · simp only [ite_eq_left hi]
    exact ((H.metric c).inverse _ _).decay
  · simp only [ite_eq_right hi]
    exact Decay.const _

end FieldBounds
end QG.Geometry
