import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseStepsProduct

/-! Signed differences of forward and inverse columns with a common reference overlap. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Pairing the reference column against a unit vector preserves the signed
difference prices for the overlap and its conjugate. -/
theorem response_steps_overlap {H : Hilbert} {s : ResponseScale} {k : ℕ}
    {U V W : ℕ → Unitary H H} {v y : ℕ → H.E} {o : H.E}
    (ho : ‖o‖ = 1) (hy : ∀ n, ‖y n‖ = 1)
    (hv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖v n‖ ≤ s.L n^ε)
    (ha : ResponseSteps s k (fun n => U n o) (fun n => V n o) (fun n => W n o))
    (hb : ResponseSteps s k (fun n => U n (v n)) (fun n => V n (v n)) (fun n => W n (v n)))
    (hc : ResponseSteps s k (fun n => (U n).symm (v n)) (fun n => (V n).symm (v n))
      (fun n => (W n).symm (v n))) :
    let z := fun (T : ℕ → Unitary H H) n => ⟪T n o, y n⟫_ℂ
    let A := fun T n => z T n • T n (v n)
    let B := fun T n => conj (z T n) • (T n).symm (v n)
    ResponseSteps s k (A U) (A V) (A W) ∧ ResponseSteps s k (B U) (B V) (B W) := by
  intro z A B
  have hObserve (n : ℕ) (x : H.E) : ‖⟪x, y n⟫_ℂ‖ ≤ ‖x‖ := by
    simpa only [hy n, mul_one] using norm_inner_le_norm x (y n)
  have hz (T : ℕ → Unitary H H) (n : ℕ) : ‖z T n‖ ≤ 1 :=
    (hObserve n (T n o)).trans_eq (by rw [LinearIsometryEquiv.norm_map, ho])
  have hzc (T : ℕ → Unitary H H) (n : ℕ) : ‖conj (z T n)‖ ≤ 1 := by
    simpa only [Complex.norm_conj] using hz T n
  have hScalar : ResponseSteps s k (z U) (z V) (z W) := by
    intro ε hε
    filter_upwards [ha ε hε] with n hn
    refine ⟨?_, ?_, ?_⟩
    · simpa only [z, inner_sub_left] using (hObserve n (V n o - U n o)).trans hn.1
    · simpa only [z, inner_sub_left] using (hObserve n (W n o - U n o)).trans hn.2.1
    · simpa only [z, inner_add_left, inner_sub_left] using
        (hObserve n ((V n o - U n o) + (W n o - U n o))).trans hn.2.2
  have hConj : ResponseSteps s k (fun n => conj (z U n)) (fun n => conj (z V n))
      (fun n => conj (z W n)) := by
    intro ε hε
    filter_upwards [hScalar ε hε] with n hn
    simpa only [← map_sub, ← map_add, Complex.norm_conj] using hn
  refine ⟨hScalar.smul hb (hz U) (hz V) (hz W) ?_, hConj.smul hc (hzc U) (hzc V) (hzc W) ?_⟩
  all_goals
    intro ε hε
    simpa only [LinearIsometryEquiv.norm_map] using hv ε hε

end QG.Scalar.Fields
