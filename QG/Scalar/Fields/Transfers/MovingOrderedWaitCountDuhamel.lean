import QG.Scalar.Fields.Transfers.MovingOrderedWaitGraph
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Signed Duhamel for a bounded regulator preserving the generator domain. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering
open private orbit_graph from QG.Boson.Propagation

variable {H : Hilbert}

/-- A bounded regulator has the signed Duhamel formula on the maximal
generator domain. The commutator is only required on that domain. -/
theorem trial_signed_regulator_duhamel (G : BoundedInteraction.Group H) {X : Spectrum H}
    (hX : Stone X G.U) (B : Op H) (C : H.E → H.E)
    (hC : ∀ u w, Graph X.operator u w → Graph X.operator (B u) (B w-C u))
    {v z : H.E} (hv : Graph X.operator v z) (t : ℝ)
    (hContinuous : Continuous fun s => C (G.U s v)) :
    B (G.U t v) - G.U t (B v) = ∫ s in 0..t, G.U (t-s) (Complex.I • C (G.U s v)) := by
  let f (s : ℝ) := (G.U s).symm (B (G.U s v))
  let k (s : ℝ) := G.U (-s) (Complex.I • C (G.U s v))
  have hInv (s : ℝ) (u : H.E) : (G.U s).symm u = G.U (-s) u := by
    apply (G.U s).injective
    rw [LinearIsometryEquiv.apply_symm_apply, G.add, add_neg_cancel, G.zero]
  have hD (s : ℝ) : HasDerivAt f (k s) s := by
    obtain ⟨hD,hG⟩ := orbit_graph hX G.add hv s
    have hB := hC _ _ hG
    have hB' := (orbit_graph hX G.add hB (-s)).2
    have hUndo := (orbit_graph hX G.add hB' s).1
    rw [G.add,add_neg_cancel,G.zero] at hUndo
    have hMapped := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hD
    change HasDerivAt (fun q => B (G.U q v)) (B (Complex.I • G.U s z)) s at hMapped
    have hUndo' : HasDerivAt (fun q => G.U q ((G.U s).symm (B (G.U s v))))
        (Complex.I • (B (G.U s z)-C (G.U s v))) s := by
      rw [hInv]
      exact hUndo
    have hDeriv := inverse_unitary_column_deriv (fun u => (G.continuous u).continuousAt)
      hUndo' hMapped
    have hRight : B (Complex.I • G.U s z) - Complex.I • (B (G.U s z)-C (G.U s v)) =
        Complex.I • C (G.U s v) := by rw [map_smul, ← smul_sub, sub_sub_cancel]
    rw [hRight,hInv] at hDeriv
    exact hDeriv
  have hk : Continuous k := G.continuous_joint.comp
    (continuous_neg.prodMk (continuous_const.smul hContinuous))
  have hi : IntervalIntegrable k volume 0 t := hk.intervalIntegrable 0 t
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => hD s) hi
  let V := (G.U t).toLinearIsometry.toContinuousLinearMap
  have hMap := congrArg V hs
  rw [← V.intervalIntegral_comp_comm hi, map_sub] at hMap
  have hEnd : V (f t) = B (G.U t v) := (G.U t).apply_symm_apply _
  have hStart : V (f 0) = G.U t (B v) := by
    change G.U t ((G.U 0).symm (B (G.U 0 v))) = _
    rw [hInv,neg_zero,G.zero,G.zero]
  rw [hEnd,hStart] at hMap
  refine hMap.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
  change G.U t (G.U (-s) (Complex.I • C (G.U s v))) = _
  rw [G.add, sub_eq_add_neg]

/-- Test the signed Duhamel identity through a bounded inverse output
weight. Only the transported columns need witnesses in its range. -/
theorem trial_signed_regulator_graph_bound (G : BoundedInteraction.Group H) {X : Spectrum H}
    (hX : Stone X G.U) (B : Op H) (C : H.E → H.E)
    (hC : ∀ u w, Graph X.operator u w → Graph X.operator (B u) (B w-C u))
    {v z : H.E} (hv : Graph X.operator v z) (t : ℝ)
    (hContinuous : Continuous fun s => C (G.U s v))
    (J : Op H) (hJ : IsSelfAdjoint J) (hDense : DenseRange J)
    {a : H.E} (hInitial : G.U t (B v) = J a) {K : ℝ} (hK : 0 ≤ K)
    (hTransport : ∀ s ∈ uIcc 0 t, ∃ b,
      G.U (t-s) (Complex.I • C (G.U s v)) = J b ∧ ‖b‖ ≤ K) :
    ∃ b, B (G.U t v) = J b ∧ ‖b‖ ≤ ‖a‖ + K * |t| := by
  apply QG.Boson.exists_of_inner_le J hJ hDense (by positivity)
  intro y
  have hSelf (x w : H.E) : ⟪J x,w⟫_ℂ = ⟪x,J w⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hJ) x w
  rw [← sub_add_cancel (B (G.U t v)) (G.U t (B v)),
    trial_signed_regulator_duhamel G hX B C hC hv t hContinuous, hInitial,
    inner_add_right, ← hSelf]
  let k (s : ℝ) := G.U (t-s) (Complex.I • C (G.U s v))
  let L : H.E →L[ℂ] ℂ := innerSL ℂ y
  have hk : Continuous k := G.continuous_joint.comp
    ((continuous_const.sub continuous_id).prodMk (continuous_const.smul hContinuous))
  have hInt : IntervalIntegrable k volume 0 t := hk.intervalIntegrable 0 t
  have hMap : ⟪y, ∫ s in 0..t, k s⟫_ℂ = ∫ s in 0..t, ⟪y,k s⟫_ℂ :=
    L.intervalIntegral_comp_comm hInt |>.symm
  change ‖(⟪y, ∫ s in 0..t, k s⟫_ℂ) + ⟪J y,a⟫_ℂ‖ ≤ _
  rw [hMap]
  have hBound : ‖∫ s in 0..t, ⟪y,k s⟫_ℂ‖ ≤ (‖J y‖ * K)*|t| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s => ⟪y,k s⟫_ℂ) (C := ‖J y‖ * K) (fun s hs => by
        obtain ⟨b,hb,hbK⟩ := hTransport s (uIoc_subset_uIcc hs)
        have he : k s = J b := hb
        rw [he, ← hSelf]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hbK (norm_nonneg _)))
    simpa only [sub_zero] using h
  calc
    _ ≤ ‖∫ s in 0..t, ⟪y,k s⟫_ℂ‖ + ‖⟪J y,a⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (‖J y‖ * K)*|t| + ‖J y‖ * ‖a‖ := add_le_add hBound (norm_inner_le_norm _ _)
    _ = _ := by ring

/-- Remove the regulator at the level of the maximal joint graph. Weak
testing suffices even when the regulated graph values have no norm limit. -/
theorem trial_joint_graph_of_regulator {ι : Type*} {l : Filter ι} [NeBot l]
    (J W : Op H) (hJW : Commute J W)
    (hSelf : IsSelfAdjoint (J * W)) (hDense : DenseRange (J * W))
    (B : ι → Op H) {v : H.E}
    (hLim : Tendsto (fun L => W (B L v)) l (𝓝 v))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ᶠ L in l, ∃ b, B L v = J b ∧ ‖b‖ ≤ K) :
    ∃ b, v = (J * W) b ∧ ‖b‖ ≤ K := by
  apply QG.Boson.exists_of_inner_le (J * W) hSelf hDense hK
  intro y
  have hWeak : Tendsto (fun L => ‖⟪y,W (B L v)⟫_ℂ‖) l (𝓝 ‖⟪y,v⟫_ℂ‖) :=
    ((innerSL ℂ y).continuous.tendsto v |>.comp hLim).norm
  apply le_of_tendsto hWeak
  filter_upwards [hBound] with L hL
  obtain ⟨b,hb,hbK⟩ := hL
  have he : W (B L v) = (J * W) b := by
    rw [hb, hJW.eq]
    rfl
  have hs : ⟪y,(J * W) b⟫_ℂ = ⟪(J * W) y,b⟫_ℂ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSelf) y b).symm
  rw [he, hs]
  exact (norm_inner_le_norm _ _).trans (by
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left hbK (norm_nonneg _))

end QG.Scalar.Fields
