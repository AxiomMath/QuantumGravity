import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs

/-! Identify the outgoing slope and the conformal coefficient using the registered metric. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The null square and the mixed pairing determine the two coefficients of the optical chart. -/
theorem SeedDiamondRawInputs.stationOpticalPullback
    (P : SeedDiamondRawInputs e z τ b) {p : QuotientPoint} {Q : QuotientPoint → QuotientPoint}
    {ρ κ L E : ℝ} (hp : Q p ∈ P.U ×ˢ P.S) (hr : 0 < (Q p).2)
    (hQ : DifferentiableAt ℝ Q p)
    (hρ : 0 < ρ) (hPlus : fderiv ℝ Q p (1,1) = (-2*ρ,L))
    (hMinus : fderiv ℝ Q p (1,-1) = (0,-κ))
    (hn : let F := P.q ∘ Q
          ∀ n : Space3, ‖n‖ = 1 →
            let X (v : QuotientPoint) : Four :=
              ((fderiv ℝ F p v).1,(fderiv ℝ F p v).2 • n)
            let g := Canonical.waitMetric e [(z,0)] 0 ((F p).1,(F p).2 • n)
            metricPair g (X (1,1)) (X (1,1)) = 0 ∧
            metricPair g (X (1,1)) (X (1,-1)) = -2*E) :
    L = ρ * (P.fields.V (Q p)/(Q p).2) ∧ E = ρ * κ * P.fields.k (Q p) := by
  let n : Space3 := axis 0
  have hn₀ : ‖n‖ = 1 := by simp [n,axis]
  have hq : DifferentiableAt ℝ P.q (Q p) :=
    (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp)).differentiableAt (by simp)
  have hRadial := hq.hasFDerivAt.fst.prodMk (hq.hasFDerivAt.snd.smul_const n)
  change HasFDerivAt (fun a => radialMap P.q a n) _ (Q p) at hRadial
  have hChain := (hq.hasFDerivAt.comp p hQ.hasFDerivAt).fderiv
  have hFrame (v : QuotientPoint) :
      ((fderiv ℝ (P.q ∘ Q) p v).1,(fderiv ℝ (P.q ∘ Q) p v).2 • n) =
        polarFrame P.q (Q p) n (fderiv ℝ Q p v) 0 := by
    rw [hChain]
    simp only [polarFrame,hRadial.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',inner_zero_right,
      zero_smul,sub_zero,smul_zero,Prod.mk_zero_zero,add_zero]
  have hPair := (P.fields.metric (Q p) hp hr n hn₀).2
  have hSquare := hPair (-2*ρ,L) (-2*ρ,L) 0 0
  have hCross := hPair (-2*ρ,L) (0,-κ) 0 0
  obtain ⟨hNull,hMixed⟩ := hn n hn₀
  simp only [Function.comp_apply,hFrame,hPlus,hMinus] at hNull hMixed
  rw [radialMap,hNull] at hSquare
  rw [radialMap,hMixed] at hCross
  simp only [inner_zero_right,mul_zero,add_zero,sub_zero] at hSquare hCross
  have hk := P.fields.k_pos (Q p) hp
  have hFactor : 4 * P.fields.k (Q p) * ρ ≠ 0 := by positivity
  have hSlope : (4 * P.fields.k (Q p) * ρ) * (L - ρ * (P.fields.V (Q p)/(Q p).2)) = 0 := by
    linear_combination -hSquare
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp hSlope).resolve_left hFactor),?_⟩
  linear_combination -(1 / 2 : ℝ) * hCross

end QG.Scalar.Laboratory
