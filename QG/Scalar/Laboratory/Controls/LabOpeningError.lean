import QG.Scalar.Laboratory.Controls.LabAngleOpening
import QG.Scalar.Laboratory.Controls.LabOpeningColumnNorm
import QG.Canonical.LabTrials

/-! Squared stock-column error for the two native opening branches. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness

open private labOpeningSymbol_norm labOpeningSymbol_integrable from QG.Scalar.Laboratory.Controls.LabOpeningColumnNorm
open private bbSub boundedSub from QG.Spectral.Continuous

variable {H K : Hilbert}

private theorem bounded_residual_sq_le (M : Spectral H Values) (f g : Values → ℝ)
    (hf : IsBoundedBorel (fun y => (f y : ℂ))) (hg : IsBoundedBorel (fun y => (g y : ℂ)))
    (hRange : ∀ y, f y ∈ Icc 0 1) (hComplete : ∀ y, f y ^ 2 + g y ^ 2 = 1) (v : H.E) :
    ‖M.bounded (fun y => (f y : ℂ)) v - v‖ ^ 2 ≤ ‖M.bounded (fun y => (g y : ℂ)) v‖ ^ 2 := by
  let F : Values → ℂ := fun y => (f y : ℂ)
  let G : Values → ℂ := fun y => (g y : ℂ)
  have he : M.bounded (F - 1) v = M.bounded F v - v := by
    rw [boundedSub M hf bbOne, boundedOne]
  change ‖M.bounded F v - v‖ ^ 2 ≤ ‖M.bounded G v‖ ^ 2
  rw [← he, labOpeningSymbol_norm M (bbSub hf bbOne), labOpeningSymbol_norm M hg]
  have hF := labOpeningSymbol_integrable M (bbMul (bbStar (bbSub hf bbOne)) (bbSub hf bbOne)) v
  have hG := labOpeningSymbol_integrable M (bbMul (bbStar hg) hg) v
  change RCLike.re (∫ z, (star (F - 1) * (F - 1)) z ∂M.law v) ≤
    RCLike.re (∫ z, (star G * G) z ∂M.law v)
  rw [← integral_re hF, ← integral_re hG]
  apply integral_mono hF.re hG.re
  intro y
  have hFy : (F - 1) y = ((f y - 1 : ℝ) : ℂ) := by
    simp [F]
  change (conj ((F - 1) y) * (F - 1) y).re ≤ (conj (G y) * G y).re
  rw [hFy]
  simp only [G, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq : f y * f y ≤ f y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hRange y).2 (hRange y).1
  nlinarith only [hsq, hComplete y]

/-- On the unchanged input vector, the squared residual in either
intended branch is at most the mass of the other branch. Both estimates
use the original joint spectral law of that vector. -/
theorem labOpening_angle_residual_sq_le (M : Spectral H Values) (α : Values → ℝ)
    (hα : Measurable α) (hRange : ∀ y, α y ∈ Icc 0 (Real.pi / 2)) (v : H.E) :
    let P := M.bounded (fun y => (Real.sin (α y) : ℂ))
    let Q := M.bounded (fun y => (Real.cos (α y) : ℂ))
    ‖P v - v‖ ^ 2 ≤ ‖Q v‖ ^ 2 ∧ ‖Q v - v‖ ^ 2 ≤ ‖P v‖ ^ 2 := by
  have hs : IsBoundedBorel (fun y => (Real.sin (α y) : ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp (Real.measurable_sin.comp hα),
      1, fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (α y)⟩
  have hc : IsBoundedBorel (fun y => (Real.cos (α y) : ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp (Real.measurable_cos.comp hα),
      1, fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (α y)⟩
  constructor
  · refine bounded_residual_sq_le M (fun y => Real.sin (α y)) (fun y => Real.cos (α y))
      hs hc (fun y => ⟨Real.sin_nonneg_of_nonneg_of_le_pi (hRange y).1 ?_, Real.sin_le_one _⟩)
      (fun y => Real.sin_sq_add_cos_sq _) v
    linarith [(hRange y).2, Real.pi_pos]
  · refine bounded_residual_sq_le M (fun y => Real.cos (α y)) (fun y => Real.sin (α y))
      hc hs (fun y => ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, (hRange y).2⟩, Real.cos_le_one _⟩)
      (fun y => (add_comm _ _).trans (Real.sin_sq_add_cos_sq _)) v
    linarith [(hRange y).1, Real.pi_pos]

private theorem stock_bad_norm_hasSum (σ : State H) (B : Op H) :
    HasSum (fun b => ‖B (σ.vec b)‖ ^ 2) (probability σ (B.adjoint * B)) := by
  refine ((readSum σ (B.adjoint * B)).mapL Complex.reCLM).congr_fun (fun b => ?_)
  change ‖B (σ.vec b)‖ ^ 2 = (⟪σ.vec b, B.adjoint (B (σ.vec b))⟫_ℂ).re
  rw [adjoint_inner_right, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]

variable {β : Type} [Fintype β]

private theorem split_entry_error_sq (J : Split H (Register (Option β)) K) (l : β)
    (accepted : Bool) (a r u v : H.E) :
    ‖(J.pair a (ket none) + J.pair r (ket (some l))) -
      (if accepted then J.pair u (ket none) else J.pair v (ket (some l)))‖ ^ 2 =
      if accepted then ‖a - u‖ ^ 2 + ‖r‖ ^ 2 else ‖a‖ ^ 2 + ‖r - v‖ ^ 2 := by
  let P := pairWith J (ket none)
  let Q := pairWith J (ket (some l))
  have hp (z : H.E) : ‖P z‖ = ‖z‖ := by
    change ‖J.pair z (ket none)‖ = _
    rw [pairNorm, show ‖ket (none : Option β)‖ = 1 from
      (EuclideanSpace.basisFun (Option β) ℂ).norm_eq_one _, mul_one]
  have hq (z : H.E) : ‖Q z‖ = ‖z‖ := by
    change ‖J.pair z (ket (some l))‖ = _
    rw [pairNorm, show ‖ket (some l)‖ = 1 from
      (EuclideanSpace.basisFun (Option β) ℂ).norm_eq_one _, mul_one]
  have he (z z' : H.E) : ⟪P z, Q z'⟫_ℂ = 0 := by
    change ⟪J.pair z (ket none), J.pair z' (ket (some l))⟫_ℂ = _
    rw [J.inner]
    change (⟪z, z'⟫_ℂ * ⟪(EuclideanSpace.basisFun (Option β) ℂ) none,
      (EuclideanSpace.basisFun (Option β) ℂ) (some l)⟫_ℂ) = 0
    rw [(EuclideanSpace.basisFun (Option β) ℂ).inner_eq_ite none (some l)]
    simp
  change ‖(P a + Q r) - (if accepted then P u else Q v)‖ ^ 2 = _
  cases accepted
  · simp only [Bool.false_eq_true, ite_false]
    rw [add_sub_assoc, ← map_sub]
    simpa only [pow_two, hp, hq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (he a (r - v))
  · simp only [ite_true]
    have ha : P a + Q r - P u = P (a - u) + Q r := by rw [map_sub]; abel
    rw [ha]
    simpa only [pow_two, hp, hq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (he (a - u) r)

private theorem flagged_stock_error_sq (U : Supply β H K) (J : Split H (Register (Option β)) K)
    (P Q : Op H) (V : β → Iso H H) (hEnter : ∀ l v,
      U.enter l v = J.pair (V l (P v)) (ket none) + J.pair (Q v) (ket (some l)))
    (M : Spectral H Values) (α : Values → ℝ) (hα : Measurable α)
    (hRange : ∀ y, α y ∈ Icc 0 (Real.pi / 2))
    (hP : P = M.bounded (fun y => (Real.sin (α y) : ℂ)))
    (hQ : Q = M.bounded (fun y => (Real.cos (α y) : ℂ))) (accepted : Bool) (l : β) :
    let B := if accepted then Q else P
    (∑' b, ‖U.enter l (U.stock.vec b) -
      (if accepted then J.pair (V l (U.stock.vec b)) (ket none)
       else J.pair (U.stock.vec b) (ket (some l)))‖ ^ 2) ≤
      2 * probability U.stock (B.adjoint * B) := by
  let B := if accepted then Q else P
  let e (b : ℕ) := ‖U.enter l (U.stock.vec b) -
    (if accepted then J.pair (V l (U.stock.vec b)) (ket none)
     else J.pair (U.stock.vec b) (ket (some l)))‖ ^ 2
  have hPoint (b : ℕ) : e b ≤ 2 * ‖B (U.stock.vec b)‖ ^ 2 := by
    let v := U.stock.vec b
    have hRes : ‖P v - v‖ ^ 2 ≤ ‖Q v‖ ^ 2 ∧ ‖Q v - v‖ ^ 2 ≤ ‖P v‖ ^ 2 := by
      rw [hP, hQ]
      exact labOpening_angle_residual_sq_le M α hα hRange v
    change ‖U.enter l v - _‖ ^ 2 ≤ 2 * ‖B v‖ ^ 2
    rw [hEnter, split_entry_error_sq]
    cases accepted
    · simp only [B, Bool.false_eq_true, ite_false, (V l).norm_map]
      linarith only [hRes.2]
    · simp only [B, ite_true, ← map_sub, (V l).norm_map]
      linarith only [hRes.1]
  change (∑' b, e b) ≤ 2 * probability U.stock (B.adjoint * B)
  have hBad := (stock_bad_norm_hasSum U.stock B).mul_left 2
  have hSum := Summable.of_nonneg_of_le (fun b => sq_nonneg _) hPoint hBad.summable
  exact (hSum.tsum_le_tsum hPoint hBad.summable).trans_eq hBad.tsum_eq

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {A : OscFrame w ι} {L : Pilot ι}

/-- The actual angle opening differs from the desired accepted writer
or missed unchanged column on the same stock by at most twice its native
bad-flag probability in squared summed norm. -/
theorem labAngleOpening_stock_error_sq (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (accepted : Bool) (l : Lab.Letter) :
    let o := labAngleOpening J W I hI hSpare σ n S tag t
    let B := if accepted then o.reject else o.accept
    (∑' b, ‖o.supply.enter l (o.supply.stock.vec b) -
      (if accepted then o.split.pair (o.write l (o.supply.stock.vec b)) (ket none)
       else o.split.pair (o.supply.stock.vec b) (ket (some l)))‖ ^ 2) ≤
      2 * probability o.supply.stock (B.adjoint * B) := by
  let o := labAngleOpening J W I hI hSpare σ n S tag t
  exact flagged_stock_error_sq o.supply o.split o.accept o.reject o.write o.branches W.joint
    (labOpeningAngle n S tag t) (labOpeningAngle_smooth n S tag t 0).continuous.measurable
    (labOpeningAngle_range n S tag t) rfl rfl accepted l

/-- The same error estimate for a fresh calibration with its exact
entrance-meter control. This includes arbitrary retained input flags. -/
theorem labFresh_stock_error_sq {press : β → (ι → ℕ) → ι → ℕ}
    (o : QG.Canonical.Timing.Fresh A press) (W : Dials A L) {n : ℕ} {S t : ℝ} {tag : ℤ}
    (h : o.control W n S t tag) (accepted : Bool) (l : β) :
    let B := if accepted then o.reject else o.accept
    (∑' b, ‖o.supply.enter l (o.supply.stock.vec b) -
      (if accepted then o.split.pair (o.write l (o.supply.stock.vec b)) (ket none)
       else o.split.pair (o.supply.stock.vec b) (ket (some l)))‖ ^ 2) ≤
      2 * probability o.supply.stock (B.adjoint * B) := by
  obtain ⟨α, hα, hRange, hP, hQ⟩ := h
  exact flagged_stock_error_sq o.supply o.split o.accept o.reject o.write o.offer W.joint
    α (hα 0).continuous.measurable (fun y => (hRange y).1) hP hQ accepted l

end QG.Scalar.Laboratory
