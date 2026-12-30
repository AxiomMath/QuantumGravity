import QG.Scalar.Fields.Flight.Ward.FlightFrameWardExpansion

/-! Pull a moment back to optical coordinates before taking its
derivative. Both inverse Bondi directions are smooth vector fields
on the full rectangle. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {ι : Type}

structure FlightFrameWardFirst (D : FlightFrameWardField ι)
    (f : ι → ModeIndex → Label → QuotientPoint → ℝ) : Prop where
  value : FlightFrameWardExpansion D f
  regular : ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → DifferentiableAt ℝ (f i j w) q
  derivative : ∀ V : Param × QuotientPoint → QuotientPoint,
    (∀ x ∈ D.K, ∀ q ∈ D.U, ContDiffAt ℝ ∞ V (x,q)) →
    FlightFrameWardExpansion D (fun i j w q => fderiv ℝ (f i j w) q (V (D.mark i,q)))

namespace FlightFrameWardFirst

variable {D : FlightFrameWardField ι} {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}

theorem congr (hf : FlightFrameWardFirst D f)
    (he : ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → g i j w =ᶠ[𝓝 q] f i j w) :
    FlightFrameWardFirst D g where
  value := hf.value.congr fun i j w q hq hr => (he i j w q hq hr).eq_of_nhds
  regular i j w q hq hr := (hf.regular i j w q hq hr).congr_of_eventuallyEq (he i j w q hq hr)
  derivative V hV := (hf.derivative V hV).congr fun i j w q hq hr => by
    rw [(he i j w q hq hr).fderiv_eq]

theorem zero : FlightFrameWardFirst D (fun _ _ _ _ => 0) where
  value := .zero
  regular _ _ _ _ _ _ := differentiableAt_const _
  derivative _ _ := .congr .zero fun _ _ _ _ _ _ => by simp

theorem add (hf : FlightFrameWardFirst D f) (hg : FlightFrameWardFirst D g) :
    FlightFrameWardFirst D (fun i j w q => f i j w q + g i j w q) where
  value := hf.value.add hg.value
  regular i j w q hq hr := (hf.regular i j w q hq hr).add (hg.regular i j w q hq hr)
  derivative V hV := by
    refine ((hf.derivative V hV).add (hg.derivative V hV)).congr ?_
    intro i j w q hq hr
    rw [fderiv_fun_add (hf.regular i j w q hq hr) (hg.regular i j w q hq hr)]
    rfl

theorem sum {β : Type} [Fintype β] {F : β → ι → ModeIndex → Label → QuotientPoint → ℝ}
    (h : ∀ a, FlightFrameWardFirst D (F a)) :
    FlightFrameWardFirst D (fun i j w q => ∑ a, F a i j w q) := by
  classical
  suffices ∀ S : Finset β, FlightFrameWardFirst D (fun i j w q => ∑ a ∈ S, F a i j w q)
    from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (D := D))
  | @insert a S ha ih =>
    exact ((h a).add ih).congr fun _ _ _ _ _ _ => .of_forall fun _ => Finset.sum_insert ha

theorem mode (hf : FlightFrameWardFirst D f) {A : ModeIndex → ℝ}
    (hA : FlightFrameWardSymbol ι D.U (fun _ j _ => A j)) :
    FlightFrameWardFirst D (fun i j w q => A j * f i j w q) where
  value := .scale hA hf.value
  regular i j w q hq hr := (hf.regular i j w q hq hr).const_mul _
  derivative V hV := by
    refine (FlightFrameWardExpansion.scale hA (hf.derivative V hV)).congr ?_
    intro i j w q hq hr
    have h := ((hf.regular i j w q hq hr).hasFDerivAt.const_mul (A j)).fderiv
    rw [h]
    rfl

theorem div (hf : FlightFrameWardFirst D f)
    (r : Param × QuotientPoint → ℝ)
    (hr : ∀ x ∈ D.K, ∀ q ∈ D.U, ContDiffAt ℝ ∞ r (x,q))
    (hpos : ∀ i, ∀ q ∈ D.U, 0 < q.2 → r (D.mark i,q) ≠ 0)
    (hinv : FlightFrameWardSymbol ι D.U (fun i _ q => (r (D.mark i,q))⁻¹)) :
    FlightFrameWardFirst D (fun i j w q => f i j w q / r (D.mark i,q)) where
  value := hf.value.div hinv
  regular i j w q hq h := by
    have hR := ((hr _ (D.site i) q hq).differentiableAt (by simp)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (D.mark i) q)
    have hI := (hasDerivAt_inv (hpos i q hq h)).comp_hasFDerivAt q hR
    exact ((hf.regular i j w q hq h).hasFDerivAt.mul hI).differentiableAt
  derivative V hV := by
    let δ (p : Param × QuotientPoint) := fderiv ℝ r p (0,V p)
    have hd : FlightFrameWardSymbol ι D.U (fun i _ q => δ (D.mark i,q)) :=
      .smooth D.compact (fun i _ => D.mark i) (fun i _ => D.site i) δ
        (fun x hx q hq => ((hr x hx q hq).fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiffAt_const.prodMk (hV x hx q hq)))
    refine (((hf.derivative V hV).mul hinv).sub (hf.value.mul (hd.mul (hinv.pow 2)))).congr ?_
    intro i j w q hq h
    have hR := ((hr _ (D.site i) q hq).differentiableAt (by simp)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (D.mark i) q)
    have hI := (hasDerivAt_inv (hpos i q hq h)).comp_hasFDerivAt q hR
    have d := ((hf.regular i j w q hq h).hasFDerivAt.mul hI).fderiv
    change fderiv ℝ (f i j w * (fun y : ℝ => y⁻¹) ∘ r ∘ Prod.mk (D.mark i)) q _ = _
    rw [d]
    simp only [smul_apply,add_apply,smul_eq_mul,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,Function.comp_apply,δ,inv_pow]
    ring

end FlightFrameWardFirst

end QG.Scalar.Fields
