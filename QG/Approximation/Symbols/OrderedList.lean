import QG.Approximation.Symbols.DataTests
import QG.Approximation.Symbols.SymbolCoordinates

/-! Leave ordered words uncollected so restriction and division of their errors admit ℓ¹ bounds uniformly over the two shape parameters. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {n g s a b : ℕ}

def letters (z : Grid n g s) := List.ofFn fun i => (z i).coord

def orderedList (T : Table n g s a b) (θ : Box a b) : SymbolPoly (g+s) :=
  (Finset.univ : Finset (Grid n g s)).toList.map fun z => (T z θ,letters z)

def collected (T : Table n g s a b) (θ : Box a b) : PhasePoly (g+s) :=
  symbol (orderedList T θ)

theorem ordered_degree (T : Table n g s a b) (θ : Box a b) :
    HomogeneousList n (orderedList T θ) := by
  intro a ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  exact List.length_ofFn

theorem ordered_bound (T : Table n g s a b) (θ : Box a b) :
    coeffNorm (orderedList T θ) ≤ Fintype.card (Grid n g s) * ‖T‖ := by
  simp only [coeffNorm,orderedList,List.map_map,Finset.sum_map_toList,Function.comp_apply]
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun z _ =>
    (ContinuousMap.norm_coe_le_norm (T z) θ).trans (norm_le_pi_norm T z)

theorem collected_eq (T : Table n g s a b) (θ : Box a b) :
    collected T θ = ∑ z, C (T z θ : ℂ) * ((letters z).map X).prod := by
  simp [collected,symbol,orderedList,Finset.sum_map_toList,Function.comp_def]

theorem collected_add (T U : Table n g s a b) (θ : Box a b) :
    collected (T+U) θ = collected T θ + collected U θ := by
  simp [collected_eq,add_mul,Finset.sum_add_distrib]

theorem collected_sub (T U : Table n g s a b) (θ : Box a b) :
    collected (T-U) θ = collected T θ - collected U θ := by
  simp [collected_eq,sub_mul,Finset.sum_sub_distrib]

theorem collected_smul (T : Table n g s a b) (r : ℝ) (θ : Box a b) :
    collected (r • T) θ = (r:ℂ) • collected T θ := by
  simp [collected_eq,smul_eq_C_mul,Finset.mul_sum,mul_assoc]

theorem collected_zero (θ : Box a b) : collected (0 : Table n g s a b) θ = 0 := by
  simp [collected_eq]

theorem collected_datum (z : Grid n g s) (f : C(Box a b,ℝ)) (θ : Box a b) :
    collected (datum z f) θ = C (f θ : ℂ) * ((letters z).map X).prod := by
  rw [collected_eq,Finset.sum_eq_single z]
  · rw [datum_same]
  · intro y _ hy
    simp [datum_other hy]
  simp

def Presentable (n : ℕ) (P : Box a b → PhasePoly (g+s)) : Prop :=
  ∃ T : Table n g s a b, (∀ z, T z ≠ 0 → marked z ∧ respects z (T z)) ∧ collected T = P

theorem Presentable.zero (n g s a b : ℕ) :
    Presentable (g := g) (s := s) (a := a) (b := b) n (fun _ => 0) :=
  ⟨0,by simp, funext collected_zero⟩

theorem Presentable.single {z : Grid n g s} {f : C(Box a b,ℝ)}
    (hz : marked z) (hf : respects z f) :
    Presentable (g := g) (s := s) n (fun θ => C (f θ : ℂ) * ((letters z).map X).prod) := by
  refine ⟨datum z f,fun y hy => ?_,funext (collected_datum z f)⟩
  by_cases h : y = z
  · subst y
    rw [datum_same]
    exact ⟨hz,hf⟩
  exact (hy (datum_other h f)).elim

theorem Presentable.add {P Q : Box a b → PhasePoly (g+s)}
    (hp : Presentable (g := g) (s := s) n P) (hq : Presentable (g := g) (s := s) n Q) :
    Presentable (g := g) (s := s) n (fun θ => P θ + Q θ) := by
  obtain ⟨T,hT,rfl⟩ := hp
  obtain ⟨U,hU,rfl⟩ := hq
  refine ⟨T + U,fun z hz => ?_,funext (collected_add T U)⟩
  rw [Pi.add_apply] at hz ⊢
  by_cases ht : T z = 0
  · rw [ht,zero_add] at hz ⊢
    exact hU z hz
  by_cases hu : U z = 0
  · rw [hu,add_zero]
    exact hT z ht
  exact ⟨(hT z ht).1,fun θ η h₁ h₂ =>
    congrArg₂ (· + ·) ((hT z ht).2 θ η h₁ h₂) ((hU z hu).2 θ η h₁ h₂)⟩

theorem Presentable.sum {ι : Type*} (S : Finset ι) {P : ι → Box a b → PhasePoly (g+s)}
    (hp : ∀ i ∈ S, Presentable (g := g) (s := s) n (P i)) :
    Presentable (g := g) (s := s) n (fun θ => ∑ i ∈ S, P i θ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Presentable.zero n g s a b
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i (by simp)).add (ih fun j hj => hp j (by simp [hj]))

end QG.Approximation
