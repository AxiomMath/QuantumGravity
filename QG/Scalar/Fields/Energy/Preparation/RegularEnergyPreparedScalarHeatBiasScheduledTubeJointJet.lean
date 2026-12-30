import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Prod

/-! The joint derivative price of a radius evolution from its fixed-radius jets. -/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

universe u

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def horizontal (u : E × ℝ → V) (z : E × ℝ) : E →L[ℝ] V :=
  (fderiv ℝ u z).comp (ContinuousLinearMap.inl ℝ E ℝ)

private def vertical (u : E × ℝ → V) (z : E × ℝ) : V :=
  fderiv ℝ u z (0, 1)

private theorem horizontal_eq_slice {u : E × ℝ → V} {z : E × ℝ}
    (hu : DifferentiableAt ℝ u z) :
    horizontal u z = fderiv ℝ (fun e => u (e, z.2)) z.1 :=
  (hu.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv.symm

private theorem split_fderiv_norm (n : ℕ) {u : E × ℝ → V} {z : E × ℝ}
    (hU : ContDiffAt ℝ (↑n + 1) u z) :
    ‖iteratedFDeriv ℝ (n + 1) u z‖ ≤
      ‖iteratedFDeriv ℝ n (horizontal u) z‖ + ‖iteratedFDeriv ℝ n (vertical u) z‖ := by
  let L := (ContinuousLinearMap.compL ℝ (E × ℝ) E V).flip (ContinuousLinearMap.fst ℝ E ℝ)
  let M := ContinuousLinearMap.smulRightL ℝ (E × ℝ) V (ContinuousLinearMap.snd ℝ E ℝ)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun f => ?_
    exact (f.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)) |>.trans_eq (one_mul _).symm
  have hM : ‖M‖ ≤ 1 := by
    refine M.opNorm_le_bound zero_le_one fun f => ?_
    exact ((ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))) |>.trans_eq
        (one_mul _).symm
  have hEq : fderiv ℝ u = L ∘ horizontal u + M ∘ vertical u := by
    funext p
    apply ContinuousLinearMap.ext
    intro q
    change fderiv ℝ u p q = fderiv ℝ u p (q.1, 0) + q.2 • fderiv ℝ u p (0, 1)
    rw [← map_smul, ← map_add]
    congr 1
    simp
  let P := (ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hDeriv : ContDiffAt ℝ n (fderiv ℝ u) z := hU.fderiv_right le_rfl
  have hH : ContDiffAt ℝ n (horizontal u) z := P.contDiff.contDiffAt.comp z hDeriv
  have hV : ContDiffAt ℝ n (vertical u) z := hDeriv.clm_apply contDiffAt_const
  rw [← norm_iteratedFDeriv_fderiv, hEq,
    iteratedFDeriv_add_apply (L.contDiff.contDiffAt.comp z hH) (M.contDiff.contDiffAt.comp z hV)]
  exact (norm_add_le _ _).trans <| add_le_add
    ((L.norm_iteratedFDeriv_comp_left hH le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
    ((M.norm_iteratedFDeriv_comp_left hV le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _) hM))

private theorem vertical_horizontal {u : E × ℝ → V} {z : E × ℝ}
    (hU : ContDiffAt ℝ 2 u z) :
    vertical (horizontal u) z = horizontal (vertical u) z := by
  let P := (ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)
  let Q := ContinuousLinearMap.apply ℝ V ((0, 1) : E × ℝ)
  have hDiff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hU.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hP : fderiv ℝ (horizontal u) z = P.comp (fderiv ℝ (fderiv ℝ u) z) :=
    (P.hasFDerivAt.comp z hDiff.hasFDerivAt).fderiv
  have hQ : fderiv ℝ (vertical u) z = Q.comp (fderiv ℝ (fderiv ℝ u) z) :=
    (Q.hasFDerivAt.comp z hDiff.hasFDerivAt).fderiv
  ext e
  change ((fderiv ℝ (horizontal u) z) (0, 1)) e = (fderiv ℝ (vertical u) z) (e, 0)
  rw [hP, hQ]
  exact hU.isSymmSndFDerivAt (by norm_num [minSmoothness]) (0, 1) (e, 0)

/-- A joint derivative of order `n + 1` is controlled by the same-order
fixed-radius coefficient derivative and `n + 1` times the joint order-`n`
derivative of the radius velocity. The count is independent of coefficient
dimension and uses the maximum product norm. -/
theorem regularHeatScheduledTube_joint_jet_le (n : ℕ)
    {u : E × ℝ → V} {O : Set (E × ℝ)} (_hO : IsOpen O) {z : E × ℝ} (_hz : z ∈ O)
    (hu : ContDiffOn ℝ (n + 1 : ℕ) u O) :
    ‖iteratedFDeriv ℝ (n + 1) u z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) (fun q => u (q, z.2)) z.1‖ +
        (n + 1 : ℕ) * ‖iteratedFDeriv ℝ n (fun p => fderiv ℝ u p (0, 1)) z‖ := by
  change _ ≤ _ + (n + 1 : ℕ) * ‖iteratedFDeriv ℝ n (vertical u) z‖
  induction n generalizing V with
  | zero =>
    have hU : ContDiffAt ℝ ((0 : ℕ∞ω) + 1) u z := hu.contDiffAt (_hO.mem_nhds _hz)
    have hD : DifferentiableAt ℝ u z := hU.differentiableAt (by norm_num)
    have h := split_fderiv_norm 0 hU
    change ‖iteratedFDeriv ℝ 1 u z‖ ≤ _ at h
    rw [Nat.zero_add, Nat.cast_one]
    simpa only [norm_iteratedFDeriv_zero, one_mul, norm_iteratedFDeriv_one,
      horizontal_eq_slice hD] using h
  | succ n ih =>
    let P := (ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip (ContinuousLinearMap.inl ℝ E ℝ)
    have hInl : ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => ?_
      change ‖(e, (0 : ℝ))‖ ≤ 1 * ‖e‖
      simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), one_mul, le_refl]
    have hP : ‖P‖ ≤ 1 := by
      refine P.opNorm_le_bound zero_le_one fun f => ?_
      exact ((f.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
        hInl)).trans_eq (one_mul _).symm
    have hD (p : E × ℝ) (hp : p ∈ O) : ContDiffAt ℝ (n + 2 : ℕ) u p :=
      hu.contDiffAt (_hO.mem_nhds hp)
    have hF (p : E × ℝ) (hp : p ∈ O) : ContDiffAt ℝ (n + 1 : ℕ) (fderiv ℝ u) p :=
      (hD p hp).fderiv_right (by push_cast; rfl)
    have hHorizontal : ContDiffOn ℝ (n + 1 : ℕ) (horizontal u) O :=
      fun p hp => (P.contDiff.contDiffAt.comp p (hF p hp)).contDiffWithinAt
    have hVertical : ContDiffAt ℝ (n + 1 : ℕ) (vertical u) z :=
      (hF z _hz).clm_apply contDiffAt_const
    have hSliceEq : (fun q => horizontal u (q, z.2)) =ᶠ[𝓝 z.1]
        fderiv ℝ (fun q => u (q, z.2)) := by
      have hNear := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (_hO.mem_nhds _hz)
      filter_upwards [hNear] with q hq
      exact horizontal_eq_slice ((hD _ hq).differentiableAt (by exact_mod_cast (show n + 2 ≠ 0 by omega)))
    have hVerticalEq : vertical (horizontal u) =ᶠ[𝓝 z] horizontal (vertical u) := by
      filter_upwards [_hO.mem_nhds _hz] with p hp
      exact vertical_horizontal ((hD p hp).of_le (by exact_mod_cast (show 2 ≤ n + 2 by omega)))
    have hControl : ‖iteratedFDeriv ℝ n (vertical (horizontal u)) z‖ ≤
        ‖iteratedFDeriv ℝ (n + 1) (vertical u) z‖ := by
      rw [(hVerticalEq.iteratedFDeriv ℝ n).eq_of_nhds, ← norm_iteratedFDeriv_fderiv]
      have hDiff : ContDiffAt ℝ n (fderiv ℝ (vertical u)) z :=
        hVertical.fderiv_right (by push_cast; rfl)
      change ‖iteratedFDeriv ℝ n (P ∘ fderiv ℝ (vertical u)) z‖ ≤ _
      exact (P.norm_iteratedFDeriv_comp_left hDiff le_rfl).trans
        (mul_le_of_le_one_left (norm_nonneg _) hP)
    have hOrder : ContDiffAt ℝ (↑(n + 1 : ℕ) + 1) u z := by
      rw [← Nat.cast_succ]
      exact hD z _hz
    have hSplit := split_fderiv_norm (n + 1) hOrder
    have hIH := ih hHorizontal
    rw [(hSliceEq.iteratedFDeriv ℝ (n + 1)).eq_of_nhds, norm_iteratedFDeriv_fderiv] at hIH
    refine hSplit.trans ?_
    have hIntermediate := add_le_add
      (hIH.trans (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hControl (Nat.cast_nonneg (n + 1)))))
      (le_refl ‖iteratedFDeriv ℝ (n + 1) (vertical u) z‖)
    convert hIntermediate using 1
    push_cast
    ring

end QG.Scalar.Fields
