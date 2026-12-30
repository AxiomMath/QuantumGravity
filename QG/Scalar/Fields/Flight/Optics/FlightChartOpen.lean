import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The optical chart forces any smooth local factor to map neighborhoods onto neighborhoods. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_chart_open {τ ε : ℝ} {ψ α v : QuotientPoint → ℝ}
    {F : QuotientPoint → QuotientPoint} (A : StationOpticalSlice τ ε ψ α v F)
    {p : QuotientPoint} (hp : p ∈ stationOpticalSquare ε)
    {Q q : QuotientPoint → QuotientPoint}
    (hQ : ContDiffAt ℝ 2 Q p) (hq : DifferentiableAt ℝ q (Q p))
    (hF : q ∘ Q =ᶠ[𝓝 p] F) :
    Filter.map Q (𝓝 p) = 𝓝 (Q p) := by
  let L := fderiv ℝ F p
  let P := L (1,1)
  let M := L (1,-1)
  have hJets : 0 < P.1 ∧ 0 < M.1 ∧ P.2 = v ((F p).1,-(F p).2)*P.1 ∧
      M.2 = -v (F p)*M.1 := A.jets p hp
  obtain ⟨hP₁,hM₁,hP₂,hM₂⟩ := hJets
  have hRef : (p.1,-p.2) ∈ stationOpticalSquare ε :=
    ⟨hp.1,⟨neg_lt_neg hp.2.2, by simpa only [neg_neg] using neg_lt_neg hp.2.1⟩⟩
  have hvP : 0 < v ((F p).1,-(F p).2) := by
    rw [← A.reflect p hp]
    exact (A.pos _ (A.image _ hRef)).2.2
  have hvM : 0 < v (F p) := (A.pos _ (A.image _ hp)).2.2
  have hP : 0 < P.2 := hP₂.symm ▸ mul_pos hvP hP₁
  have hM : M.2 < 0 := hM₂.symm ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hvM) hM₁
  have hDet : P.1 * M.2 - M.1 * P.2 ≠ 0 :=
    (sub_neg.mpr ((mul_neg_of_pos_of_neg hP₁ hM).trans (mul_pos hM₁ hP))).ne
  have hKer (u : QuotientPoint) (hu : L u = 0) : u = 0 := by
    let a := (u.1 + u.2) / 2
    let b := (u.1 - u.2) / 2
    have hNull : u = a • ((1,1) : QuotientPoint) + b • ((1,-1) : QuotientPoint) := by
      apply Prod.ext
      · change u.1 = a*1+b*1
        dsimp only [a,b]
        ring
      · change u.2 = a*1+b*(-1)
        dsimp only [a,b]
        ring
    have hLin : a • P + b • M = 0 := by
      rw [hNull, map_add, map_smul, map_smul] at hu
      exact hu
    have h₁ : a*P.1+b*M.1 = 0 := congrArg Prod.fst hLin
    have h₂ : a*P.2+b*M.2 = 0 := congrArg Prod.snd hLin
    have ha : a * (P.1 * M.2 - M.1 * P.2) = 0 := by
      linear_combination M.2 * h₁ - M.1 * h₂
    have hb : b * (P.1 * M.2 - M.1 * P.2) = 0 := by
      linear_combination P.1 * h₂ - P.2 * h₁
    rw [hNull, (mul_eq_zero.mp ha).resolve_right hDet, (mul_eq_zero.mp hb).resolve_right hDet,
      zero_smul, zero_smul, add_zero]
  have hChain : L = (fderiv ℝ q (Q p)).comp (fderiv ℝ Q p) := by
    have hComposite := hq.hasFDerivAt.comp p (hQ.differentiableAt (by norm_num)).hasFDerivAt
    exact (hComposite.congr_of_eventuallyEq hF.symm).fderiv
  have hKerQ : LinearMap.ker (fderiv ℝ Q p).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu' : fderiv ℝ Q p u = 0 := hu
    apply hKer u
    rw [hChain, ContinuousLinearMap.comp_apply, hu', map_zero]
  exact (hQ.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hKerQ)

end QG.Scalar.Fields
