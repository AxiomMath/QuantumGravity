import QG.Scalar.Fields.Flight.Corrections.FlightFrameAtInfinity

/-! Finite separation of the physical coefficients from the smooth
momentum multipliers. On the isotropic slices the exact constraint
inverse permits finite sums with a prescribed flat symbol. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

def FlightFrameSeparable (I : Set E) (F : E → Space3 → Space3 → ℂ) (G : Space3 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E → Function3) (c : ι → ℝ) (a : ι → Space3 → ℂ),
    (∀ i, FlightFrameAtInfinity I (p i) (c i)) ∧ (∀ i, ContDiffOn ℝ ∞ (a i) {0}ᶜ) ∧
    (∀ t ∈ I, ∀ x k, k ≠ 0 → F t x k = ∑ i, (p i t x : ℂ) * a i k) ∧
    ∀ k, k ≠ 0 → G k = ∑ i, (c i : ℂ) * a i k

namespace FlightFrameSeparable

variable {F H : E → Space3 → Space3 → ℂ} {G L : Space3 → ℂ}

theorem momentum (hG : ContDiffOn ℝ ∞ G {0}ᶜ) :
    FlightFrameSeparable I (fun _ _ => G) G := by
  refine ⟨Unit,inferInstance,fun _ _ _ => 1,fun _ => 1,fun _ => G,
    fun _ => .const 1,fun _ => hG,?_,?_⟩ <;> simp

theorem spatial {f : E → Function3} {a : ℝ} (hf : FlightFrameAtInfinity I f a) :
    FlightFrameSeparable I (fun t x _ => (f t x : ℂ)) (fun _ => (a : ℂ)) := by
  refine ⟨Unit,inferInstance,fun _ => f,fun _ => a,fun _ _ => 1,
    fun _ => hf,fun _ => contDiffOn_const,?_,?_⟩ <;> simp

theorem congr (h : FlightFrameSeparable I F G)
    (hF : ∀ t ∈ I, ∀ x k, k ≠ 0 → H t x k = F t x k) (hG : ∀ k, k ≠ 0 → L k = G k) :
    FlightFrameSeparable I H L := by
  obtain ⟨ι,hι,p,c,a,hp,ha,hf,hg⟩ := h
  exact ⟨ι,hι,p,c,a,hp,ha,fun t ht x k hk => (hF t ht x k hk).trans (hf t ht x k hk),
    fun k hk => (hG k hk).trans (hg k hk)⟩

theorem add (hF : FlightFrameSeparable I F G) (hH : FlightFrameSeparable I H L) :
    FlightFrameSeparable I (fun t x k => F t x k + H t x k) (fun k => G k + L k) := by
  obtain ⟨ι,hι,p,c,a,hp,ha,hf,hg⟩ := hF
  obtain ⟨κ,hκ,q,d,b,hq,hb,hh,hl⟩ := hH
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p q,Sum.elim c d,Sum.elim a b,
    Sum.rec hp hq,Sum.rec ha hb,?_,?_⟩
  · intro t ht x k hk
    dsimp only
    rw [hf t ht x k hk,hh t ht x k hk,Fintype.sum_sum_type]
    rfl
  intro k hk
  dsimp only
  rw [hg k hk,hl k hk,Fintype.sum_sum_type]
  rfl

theorem mul (hF : FlightFrameSeparable I F G) (hH : FlightFrameSeparable I H L) :
    FlightFrameSeparable I (fun t x k => F t x k * H t x k) (fun k => G k * L k) := by
  obtain ⟨ι,hι,p,c,a,hp,ha,hf,hg⟩ := hF
  obtain ⟨κ,hκ,q,d,b,hq,hb,hh,hl⟩ := hH
  refine ⟨ι × κ,inferInstance,fun i t x => p i.1 t x * q i.2 t x,fun i => c i.1 * d i.2,
    fun i k => a i.1 k * b i.2 k,fun i => (hp i.1).mul (hq i.2),
    fun i => (ha i.1).mul (hb i.2),?_,?_⟩
  · intro t ht x k hk
    dsimp only
    rw [hf t ht x k hk,hh t ht x k hk,Finset.sum_mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul]
    exact mul_mul_mul_comm _ _ _ _
  intro k hk
  dsimp only
  rw [hg k hk,hl k hk,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → Space3 → Space3 → ℂ}
    {g : ι → Space3 → ℂ} (h : ∀ i ∈ s, FlightFrameSeparable I (f i) (g i)) :
    FlightFrameSeparable I (fun t x k => ∑ i ∈ s, f i t x k) (fun k => ∑ i ∈ s, g i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact momentum contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem decay (h : FlightFrameSeparable I F 0) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → E → Function3) (a : ι → Space3 → ℂ),
      (∀ i, FlightFrameCoefficient I (p i)) ∧ (∀ i, ContDiffOn ℝ ∞ (a i) {0}ᶜ) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → F t x k = ∑ i, (p i t x : ℂ) * a i k := by
  obtain ⟨ι,hι,p,c,a,hp,ha,hf,hg⟩ := h
  refine ⟨ι,hι,fun i t x => p i t x - c i,a,hp,ha,?_⟩
  intro t ht x k hk
  simp only [Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,← hf t ht x k hk,
    ← hg k hk,Pi.zero_apply,sub_zero]

end FlightFrameSeparable

end QG.Scalar.Fields
