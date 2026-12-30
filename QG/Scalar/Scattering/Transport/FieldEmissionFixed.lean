import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Canonical.BlackHoles.EmissionShift

/-! A fixed vector of the completed emission has zero component in every target level. -/

noncomputable section

open ContinuousLinearMap Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.BindingRanges

set_option autoImplicit false

/-- The target levels of the emission shift annihilate every vector fixed by the completion. -/
theorem fieldEmission_fixed_target {c : Constants} {x : Realized c} {f : Factors x}
    {D₀ second A : ℕ → Op x.H} {L : LaterVacancies f D₀ second}
    (D : Canonical.EmissionShift.Data L A) (v : x.H.E) (hv : f.emission v = v) (k j : ℕ) :
    D.target.level k j v = 0 := by
  let S := D.IZ.toContinuousLinearMap
  let T := D.IB.toContinuousLinearMap
  obtain ⟨z, hz, he⟩ := D.completion v
  have hHead : HasSum (fun i => D.target.level 0 i (f.emission v)) (f.emission z) := by
    simpa only [D.targetHead, pullOp, unitaryOp, mul_apply_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.symm_apply_apply, add_apply] using
      hz.mapL (unitaryOp f.emission)
  have hHeadZero (n : ℕ) : D.target.level (n + 1) j (f.emission z) = 0 := by
    have hTerm (i : ℕ) : D.target.level (n + 1) j (D.target.level 0 i (f.emission v)) = 0 := by
      have hne : (n + 1, j) ≠ (0, i) := fun e => Nat.succ_ne_zero n (congrArg Prod.fst e)
      exact DFunLike.congr_fun (D.target.apart hne) (f.emission v)
    exact ((hHead.mapL (D.target.level (n + 1) j)).congr_fun
      (fun i => (hTerm i).symm)).unique hasSum_zero
  have hSource (n : ℕ) : D.target.level n j * S.adjoint = D.target.level n j := by
    have hFix : S * D.target.level n j = D.target.level n j := by
      apply ContinuousLinearMap.ext
      intro w
      exact D.source.identityOutside _ (fun m i =>
        DFunLike.congr_fun (D.across m i.1 n j i.2) w)
    simpa only [star_mul, (D.target.projection n j).1.star_eq, star_eq_adjoint] using
      congrArg star hFix
  have hAdvance (n : ℕ) : D.target.level (n + 1) j v = D.IB (D.target.level n j v) := by
    have hLeftInverse : T.adjoint * T = 1 := D.IB.adjoint_comp_self
    have hStep : D.target.level (n + 1) j * T = T * D.target.level n j := by
      calc
        _ = (T * D.target.level n j * T.adjoint) * T :=
          congrArg (fun F : Op x.H => F * T) (D.target.step n j).symm
        _ = _ := by rw [mul_assoc (T * D.target.level n j), hLeftInverse, mul_one]
    have hApply := congrArg (fun w => D.target.level (n + 1) j w) (hv.symm.trans he)
    change D.target.level (n + 1) j v = D.target.level (n + 1) j (f.emission z + T (S.adjoint v))
      at hApply
    rw [map_add, hHeadZero n, zero_add] at hApply
    exact hApply.trans ((DFunLike.congr_fun hStep (S.adjoint v)).trans
      (congrArg D.IB (DFunLike.congr_fun (hSource n) v)))
  have hSum := fieldCutLevelSum_hasSum (H := x.H) (fun n => D.target.level n j)
    (fun n => D.target.projection n j)
    (fun n m hne => D.target.apart (show (n, j) ≠ (m, j) from fun e => hne (congrArg Prod.fst e))) v
  have hLimit : Tendsto (fun n => ‖D.target.level n j v‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hSum.summable.tendsto_atTop_zero.norm
  have hNorm (n : ℕ) : ‖D.target.level n j v‖ = ‖D.target.level 0 j v‖ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hAdvance n, D.IB.norm_map, ih]
  have hConst : Tendsto (fun n => ‖D.target.level n j v‖) atTop (𝓝 ‖D.target.level 0 j v‖) :=
    tendsto_const_nhds.congr (fun n => (hNorm n).symm)
  exact norm_eq_zero.mp ((hNorm k).trans (tendsto_nhds_unique hConst hLimit))

end QG.Scalar.Scattering
