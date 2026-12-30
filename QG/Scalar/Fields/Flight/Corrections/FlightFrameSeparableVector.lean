import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparable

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

theorem flight_frame_separable_vector {F : E → Space3 → Space3 → Matrix Component Component ℂ}
    (hF : ∀ i j, FlightFrameSeparable I (fun t x k => F t x k i j) 0) :
    ∃ (ι : Type) (_ : Fintype ι) (i j : ι → Component) (p : ι → E → Function3)
      (a : ι → Space3 → ℂ),
      (∀ n, FlightFrameCoefficient I (p n)) ∧ (∀ n, ContDiffOn ℝ ∞ (a n) {0}ᶜ) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ w : Fibre, (F t x k).mulVec w =
        ∑ n, Pi.single (i n) ((p n t x : ℂ) * conj (a n (-k)) * w (j n)) := by
  classical
  choose ι hι p b hp hb hEntry using fun ij : Component × Component => (hF ij.1 ij.2).decay
  let : ∀ ij : Component × Component, Fintype (ι ij) := hι
  refine ⟨Σ ij, ι ij, inferInstance, fun n => n.1.1, fun n => n.1.2,
    fun n => p n.1 n.2, fun n k => conj (b n.1 n.2 (-k)), fun n => hp n.1 n.2, ?_, ?_⟩
  · intro n
    refine Complex.conjCLE.contDiff.comp_contDiffOn
      ((hb n.1 n.2).comp contDiff_id.neg.contDiffOn ?_)
    intro k hk
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] using hk
  intro t ht x k hk w
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type, neg_neg, Complex.conj_conj]
  simp only [Pi.single_apply, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [hEntry (i, j) t ht x k hk, Finset.sum_mul]

end QG.Scalar.Fields
