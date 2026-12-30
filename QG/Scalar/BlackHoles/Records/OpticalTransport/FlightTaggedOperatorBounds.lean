import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedFlightCellOperators
import QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

/-! Sum physical opening defects in orthogonal output slots. -/

noncomputable section

set_option maxHeartbeats 1400000

open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Witness
open private norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

variable {α τ : Type} [Fintype α] {K : Hilbert}

/-- Labels contributing to one physical tag and one selected active slot. -/
def flightTagFiber {m : ℕ} (tag : α → τ) (slot : α → Fin m) (r : τ) (k : Fin m) : Finset α :=
  Finset.univ.filter fun i => tag i = r ∧ slot i = k

/-- Within an orthogonal physical tag, the only Cauchy–Schwarz cost is
from grouping the selected active slots. Each fiber estimate is already
on the coherent sum of every coefficient in that fiber. -/
theorem flightTaggedOperator_norm_le {m : ℕ} (tag : α → τ) (slot : α → Fin m)
    (T : (Register α).E →L[ℂ] K.E) {budget : ℝ} (hb : 0 ≤ budget)
    (horth : ∀ i j, tag i ≠ tag j → ⟪T (ket i), T (ket j)⟫_ℂ = 0)
    (hbound : ∀ (c : α → ℂ) r k,
      ‖∑ i ∈ flightTagFiber tag slot r k, c i • T (ket i)‖ ≤
        budget * Real.sqrt (∑ i ∈ flightTagFiber tag slot r k, ‖c i‖ ^ 2)) :
    ‖T‖ ≤ Real.sqrt m * budget := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hb)
  intro v
  let B := EuclideanSpace.basisFun α ℂ
  let w (i : α) := B.repr v i • T (ket i)
  let f (i : α) := ‖B.repr v i‖ ^ 2
  let g (r : τ) := Finset.univ.filter fun i => tag i = r
  let s := Finset.univ.image tag
  have hsum : ∑ r ∈ s, ∑ i ∈ g r, w i = T v := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ Finset.univ) =>
      Finset.mem_image_of_mem tag (Finset.mem_univ i))]
    have hv : v = ∑ i, B.repr v i • ket i := (B.sum_repr v).symm
    rw [show T v = T (∑ i, B.repr v i • ket i) from congrArg T hv, map_sum]
    simp only [w, map_smul]
  have htag : Pairwise fun r r' : τ => ⟪∑ i ∈ g r, w i, ∑ j ∈ g r', w j⟫_ℂ = 0 := by
    intro r r' hrr'
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i hi
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hit : tag i = r := (Finset.mem_filter.mp hi).2
    have hjt : tag j = r' := (Finset.mem_filter.mp hj).2
    simp only [w, inner_smul_left, inner_smul_right, horth i j (by simpa only [hit, hjt] using hrr'),
      mul_zero]
  have hfiber {A : Type} [AddCommMonoid A] (a : α → A) (r : τ) :
      (∑ k : Fin m, ∑ i ∈ flightTagFiber tag slot r k, a i) = ∑ i ∈ g r, a i := by
    have h := Finset.sum_fiberwise_of_maps_to (s := g r) (t := Finset.univ)
      (g := slot) (fun i _ => Finset.mem_univ (slot i)) a
    simpa only [g, flightTagFiber, Finset.filter_filter] using h
  have hsize (r : τ) : ‖∑ i ∈ g r, w i‖ ^ 2 ≤ (m : ℝ) * (budget ^ 2 * ∑ i ∈ g r, f i) := by
    rw [← hfiber w r]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, ← hfiber f r]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hbound (B.repr v) r k) 2
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  have hmass : (∑ r ∈ s, ∑ i ∈ g r, f i) = ‖v‖ ^ 2 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ Finset.univ) =>
      Finset.mem_image_of_mem tag (Finset.mem_univ i))]
    rw [← B.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← hsum, norm_sum_sq _ _ htag]
  calc
    _ ≤ ∑ r ∈ s, (m : ℝ) * (budget ^ 2 * ∑ i ∈ g r, f i) := Finset.sum_le_sum fun r _ => hsize r
    _ = (Real.sqrt m * budget * ‖v‖) ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hmass, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

/-- The two opening defects are paid separately. The installed applied
pulse transports the whole incoming defect by a contraction. -/
theorem flightAppliedIntertwiner_norm_le (A : Op K) {K' : Hilbert} (S : Op K')
    (ordinary incoming outgoing : K'.E →L[ℂ] K.E)
    (hA : ‖A‖ ≤ 1) (hmatch : A.comp incoming = outgoing)
    {e e' : ℝ} (hin : ‖ordinary - incoming‖ ≤ e) (hout : ‖outgoing - ordinary.comp S‖ ≤ e') :
    ‖A.comp ordinary - ordinary.comp S‖ ≤ e + e' := by
  have hdecomp : A.comp ordinary - ordinary.comp S =
      A.comp (ordinary - incoming) + (outgoing - ordinary.comp S) := by
    rw [ContinuousLinearMap.comp_sub, hmatch]
    abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ hout)
  calc
    _ ≤ ‖A‖ * ‖ordinary - incoming‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * e := mul_le_mul hA hin (norm_nonneg _) zero_le_one
    _ = e := one_mul _

/-- The placed exchange residual used in `flightCell_placedResidual` is
exactly the applied-swap defect times the positive logarithm factor. -/
theorem flightExchangeHamiltonian_intertwiner {K' : Hilbert} (A : Op K) (S : Op K')
    (place : K'.E →L[ℂ] K.E) :
    place.comp (flightExchangeHamiltonian S) - (flightExchangeHamiltonian A).comp place =
      (Real.pi / 2 : ℝ) • (A.comp place - place.comp S) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, flightExchangeHamiltonian,
    ← Complex.coe_smul, smul_apply, one_apply_eq_self, map_smul, map_sub, smul_sub]
  abel

theorem flightExchangeHamiltonian_intertwiner_norm_le {K' : Hilbert} (A : Op K) (S : Op K')
    (place : K'.E →L[ℂ] K.E) {e : ℝ} (h : ‖A.comp place - place.comp S‖ ≤ e) :
    ‖place.comp (flightExchangeHamiltonian S) - (flightExchangeHamiltonian A).comp place‖ ≤
      (Real.pi / 2) * e := by
  rw [flightExchangeHamiltonian_intertwiner, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- A kit-space applied exchange bound is the mounted cell residual bound
after attaching the same clock. It retains the exact norm of that clock. -/
theorem flightMountedExchangeHamiltonian_norm_le (Y : Engine E) (clock : Y.dial.H.E)
    (A : Op E.kit.H) (S : Op K) (synth : K.E →L[ℂ] E.kit.H.E) {e : ℝ}
    (h : ‖A.comp synth - synth.comp S‖ ≤ e) :
    let place := (pairWith Y.parts clock).comp synth
    ‖place.comp (flightExchangeHamiltonian S) -
      (flightExchangeHamiltonian (Y.parts.left.pull A)).comp place‖ ≤
      (Real.pi / 2) * (‖clock‖ * e) := by
  apply flightExchangeHamiltonian_intertwiner_norm_le
  have he : 0 ≤ e := (norm_nonneg _).trans h
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) he)
  intro v
  change ‖Y.parts.left.pull A (Y.parts.pair (synth v) clock) - Y.parts.pair (synth (S v)) clock‖ ≤ _
  rw [Y.parts.first]
  change ‖pairWith Y.parts clock (A (synth v)) - pairWith Y.parts clock (synth (S v))‖ ≤ _
  rw [← map_sub]
  change ‖Y.parts.pair ((A.comp synth - synth.comp S) v) clock‖ ≤ _
  rw [pairNorm]
  calc
    _ ≤ (e * ‖v‖) * ‖clock‖ := mul_le_mul_of_nonneg_right
      (((A.comp synth - synth.comp S).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Records
