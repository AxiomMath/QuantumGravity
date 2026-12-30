import QG.Approximation.FiniteNets.BoundedMark

/-! A uniform mark bound for the entire family of finite matrices, and the error on any true column whose next projection has been included in the tests. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {A : Snapshot H} {x : H.E}
    {p q k j : ℕ} {K : Set Label} {C t R : ℝ} {d : Levels k} {v : Fin k → H.E}

theorem PulseBound.rank (h : PulseBound E A K p q C) {l} (hl : Accepts K l)
    (g : GridLines E t d v) : StepBound E p q C (rankAction A d v l) := by
  cases l with
  | displacement z => exact h.action (a := .move z) hl
  | field z => exact h.action (a := .field z) hl
  | generator =>
    refine ⟨fun x hx => ⟨?_, (grade_le (g.energy (reg_graph hx (p+1)))).trans
      (h.increase g.positive hx h.higher ?_)⟩,fun x y _ _ => (lineSum_sub ..).symm⟩
    · intro m
      obtain ⟨_,hb,_⟩ := g.energy (reg_graph hx (m+1))
      exact ⟨_,hb⟩
    exact le_trans (by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p]) h.large
  | time ζ =>
    refine ⟨fun x hx => ⟨?_, (grade_le (g.flight_bound (reg_graph hx p) ζ)).trans
      (h.increase g.positive hx ((Nat.le_succ _).trans h.higher) h.large)⟩,?_⟩
    · intro m
      obtain ⟨_,hb,_⟩ := g.flight_bound (reg_graph hx m) ζ
      exact ⟨_,hb⟩
    intro x y _ _
    rw [rankAction,rankAction,rankAction,lineSum_sub]
    abel

def Aims (v : Fin k → H.E) (t : ℝ) (S : Set H.E) := ∀ x ∈ S, ‖lineSum v 1 x - x‖ ≤ t

theorem GridLines.mark_error (h : GridLines E t d v) {l : ProductLetter} (hl : onDate j l)
    (hx : x ∈ regularSet E) (hb : ‖x‖ ≤ R)
    (hi : ‖lineSum v 1 x - x‖ ≤ t)
    (ho : ‖lineSum v 1 (realAction A E l x) - realAction A E l x‖ ≤ t) :
    dist (rankAction A d v l x) (realAction A E l x) ≤ t * ((1 + 2 * j) * R + 2) := by
  have ht := h.mesh
  have hR := (norm_nonneg x).trans hb
  rw [dist_eq_norm_sub]
  cases l with
  | displacement z | field z => rw [rankAction,realAction,sub_self,norm_zero]; positivity
  | generator =>
    apply (h.at_energy (reg_energy h.positive hx).1 ho).trans
    have he : t * ‖x‖ ≤ t * R := mul_le_mul_of_nonneg_left hb ht.le
    linarith [show 0 ≤ t * (2 * j) * R by positivity]
  | time ζ =>
    apply (h.at_time ζ hi ho).trans
    change ‖ζ.val‖ ≤ j at hl
    have he : 2 * ‖ζ.val‖ * t * ‖x‖ ≤ 2 * (j:ℝ) * t * R := by gcongr
    linarith [mul_nonneg ht.le hR]

end QG.Approximation
