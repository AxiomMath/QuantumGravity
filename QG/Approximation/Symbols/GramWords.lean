import QG.Approximation.Symbols.FieldPorts

/-! Realize a whole Gram monomial, including arbitrary self-contractions and a common derivative floor. The sign from each pair of spatial derivatives is included in the Gram variable. -/

noncomputable section
open MeasureTheory Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

abbrev Edge (n : ℕ) := Fin n × Fin n

variable {n d : ℕ}

def gram (k : Momenta n) (e : Edge n) := -⟪k e.1,k e.2⟫_ℝ

def wordValue {ι : Type} (l : List ι) (x : ι → ℝ) := (l.map x).prod

theorem word_append {ι : Type} (l t : List ι) (x : ι → ℝ) :
    wordValue (l ++ t) x = wordValue l x * wordValue t x := by simp [wordValue]

theorem gram_scale (r : ℝ) (k : Momenta n) (l : List (Edge n)) :
    wordValue l (gram (r • k)) = r^(2*l.length) * wordValue l (gram k) := by
  induction l with
  | nil => simp [wordValue]
  | cons a l ih =>
    simp only [wordValue,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih,List.length_cons,Nat.mul_succ,pow_add]
    simp only [gram,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right]
    ring

def incidence (l : List (Edge n)) (i : Fin n) :=
  (l.map fun e => (if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0) : List ℕ).sum

def diagonals (n A : ℕ) := (List.ofFn fun i : Fin n => List.replicate A (i,i)).flatten

theorem diagonals_count (A : ℕ) (i : Fin n) : incidence (diagonals n A) i = 2*A := by
  simp only [incidence,diagonals,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,List.map_replicate,List.sum_replicate,smul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [mul_comm]
  exact fun j _ hj => by simp [Ne.symm hj]

theorem diagonals_value (A : ℕ) (k : Momenta n) :
    wordValue (diagonals n A) (gram k) = ∏ i, (-‖k i‖^2)^A := by
  simp only [diagonals,wordValue,List.map_flatten,List.prod_flatten,List.map_ofFn,
    List.prod_ofFn,Function.comp_apply,List.map_replicate,List.prod_replicate,gram,
    real_inner_self_eq_norm_sq]

theorem Ports.gram_word {F : Pattern (d+1)} (h : 2 ≤ d+1)
    (l : List (Edge (d+1))) {E : Type} [DecidableEq E] [Fintype E] (p : Ports F E) :
    ∃ ν : Contraction (d+1), (∀ a ∈ ν.factors, ∃ i, a.derivatives =
      (p.deriv i).length + incidence l i) ∧
      ∀ c v, (∫ k, ↑(wordValue l (gram (polygon k))) * p.vertex c v (polygon k)) =
        (angularVolume:ℂ)^d * ↑(flatIntegral c ν h v) := by
  induction l generalizing E with
  | nil =>
    refine ⟨p.contraction,?_,fun c v => ?_⟩
    · simpa [incidence] using p.derivative_count
    simpa only [wordValue,List.map_nil,List.prod_nil,Complex.ofReal_one,one_mul]
      using p.integral_vertex c h v
  | cons e l ih =>
    obtain ⟨ν,hν,hv⟩ := ih (p.extend e.1 e.2)
    refine ⟨ν,fun a ha => ?_,fun c v => ?_⟩
    · obtain ⟨i,hi⟩ := hν a ha
      refine ⟨i,?_⟩
      rw [hi,p.extend_length]
      simp only [incidence,List.map_cons,List.sum_cons]
      omega
    rw [← hv c v]
    apply integral_congr_ae
    filter_upwards with k
    simp only [wordValue,List.map_cons,List.prod_cons,Complex.ofReal_mul,gram,
      Complex.ofReal_neg,p.extend_vertex]
    ring

def Floor (m : ℕ) (ν : Contraction n) : Prop :=
  ∀ a ∈ ν.factors, m ≤ a.derivatives

theorem Pattern.realize (F : Pattern (d+1)) (t : Fin (d+1) → Fin (d+1))
    (h : 2 ≤ d+1) (A : ℕ) (l : List (Edge (d+1))) :
    ∃ ν : Contraction (d+1), Floor (2*A) ν ∧
      ∀ c v, (∫ k : Momenta d, (wordValue l (gram (polygon k)) : ℂ) *
        ∏ i, ((-‖polygon k i‖^2)^A : ℝ) *
          sourceFactor c (F.field i) (v i) (polygon k i) (polygon k (t i))) =
          (angularVolume:ℂ)^d * ↑(flatIntegral c ν h v) := by
  obtain ⟨ν,hν,he⟩ := (F.ports t).gram_word h (l ++ diagonals _ A)
  refine ⟨ν,fun a ha => ?_,fun c v => ?_⟩
  · obtain ⟨i,hi⟩ := hν a ha
    have hl : incidence (l ++ diagonals _ A) i = incidence l i + 2*A := by
      rw [← diagonals_count A i]
      simp [incidence]
    rw [hi,hl]
    omega
  rw [← he]
  apply integral_congr_ae
  filter_upwards with k
  rw [word_append,diagonals_value,Complex.ofReal_mul,Complex.ofReal_prod,mul_assoc,
    F.ports_vertex,prod_mul_distrib]

end QG.Approximation
