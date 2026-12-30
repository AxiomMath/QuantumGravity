import QG.Scalar.Fields.Peierls.WaitFlatGaugeDefect
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! Pointwise flat gauge from the weak elliptically tested equation. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 900000

/-- Vanishing on the elliptically differentiated potential tests
forces the four continuous coefficients to vanish pointwise. -/
theorem flatGauge_zero_of_potential_pairings {f : AuxiliarySlot → Function3}
    (hc : ∀ i, Continuous (f (false,i)))
    (h : ∀ b : TestAux, b.2 = 0 →
      (∑ k : AuxiliarySlot, ∫ z, f k z * testSlot k (ellipticAux b) z) = 0) :
    ∀ i, f (false,i) = 0 := by
  classical
  intro i
  apply zero_of_compact_pairings (hc i)
  intro q hq hK
  let c := hK.toSchwartzMap hq
  let a : TestAux := ((if i = none then c else 0,fun j => if i = some j then c else 0),0)
  obtain ⟨b,hb⟩ := ellipticAux_surjective a
  let b' : TestAux := (b.1,0)
  have he : ellipticAux b' = a := by
    apply Prod.ext
    · have hb₀ := congrArg Prod.fst hb
      exact hb₀
    · apply Prod.ext
      · simp [ellipticAux,b',a,ellipticTest]
      · funext j
        simp [ellipticAux,b',a,ellipticTest]
  have hSlot (k : AuxiliarySlot) : testSlot k a = if k = (false,i) then c else 0 := by
    rcases k with ⟨(_ | _), (_ | j)⟩
    all_goals simp [testSlot,a,eq_comm]
  have hSum := h b' rfl
  rw [he] at hSum
  simp_rw [hSlot] at hSum
  rw [Finset.sum_eq_single (false,i)] at hSum
  · rw [ite_eq_left rfl] at hSum
    change (∫ z, f (false,i) z * q z) = 0 at hSum
    simpa only [mul_comm] using hSum
  · intro j _ hj
    simp only [ite_eq_right hj,_root_.zero_apply,mul_zero,integral_zero]
  · simp

end QG.Scalar.Fields
