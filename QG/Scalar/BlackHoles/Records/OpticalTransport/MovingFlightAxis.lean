import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import QG.ScalarModel.Processes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Operator-norm motion of one normalized, phase-sensitive flight axis. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace NNReal Topology
namespace QG.Scalar.Records
open ScalarModel

variable {H : Hilbert}

/-- The skew generator carrying the full axis, including its complex
phase. Both of its nontrivial directions lie in the span of the axis
and its velocity. -/
def flightAxisGenerator (u v : H.E) : Op H :=
  outer v u - outer u v - ⟪u,v⟫_ℂ • outer u u

private theorem flightAxis_phase {u : ℝ → H.E} {v : H.E} {q : ℝ}
    (hd : HasDerivAt u v q) (hn : ∀ s, ‖u s‖ = 1) : ⟪v,u q⟫_ℂ = -⟪u q,v⟫_ℂ := by
  have hself : (fun s => ⟪u s,u s⟫_ℂ) = fun _ => 1 := by
    funext s
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  have h := hd.inner ℂ hd
  rw [hself] at h
  have hzero := h.unique (hasDerivAt_const q (1 : ℂ))
  exact add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using hzero)

theorem flightAxisGenerator_apply {u : ℝ → H.E} {v : H.E} {q : ℝ}
    (hd : HasDerivAt u v q) (hn : ∀ s, ‖u s‖ = 1) :
    flightAxisGenerator (u q) v (u q) = v := by
  have hs : ⟪u q,u q⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  simp only [flightAxisGenerator, outer, sub_apply, smul_apply, InnerProductSpace.rankOne_apply,
    hs, one_smul, flightAxis_phase hd hn, neg_smul, sub_neg_eq_add, add_sub_cancel_right]

theorem flightAxisGenerator_skew {u : ℝ → H.E} {v : H.E} {q : ℝ}
    (hd : HasDerivAt u v q) (hn : ∀ s, ‖u s‖ = 1) :
    (flightAxisGenerator (u q) v).adjoint = -flightAxisGenerator (u q) v := by
  have hphase : star ⟪u q,v⟫_ℂ = -⟪u q,v⟫_ℂ :=
    (inner_conj_symm _ _).trans (flightAxis_phase hd hn)
  rw [show (flightAxisGenerator (u q) v).adjoint = star (flightAxisGenerator (u q) v) from rfl]
  simp only [flightAxisGenerator, star_sub, star_smul, outer, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne, hphase, neg_smul]
  abel

theorem flightAxisGenerator_norm {u v : H.E} (hn : ‖u‖ = 1) :
    ‖flightAxisGenerator u v‖ ≤ 3 * ‖v‖ := by
  calc
    _ ≤ (‖outer v u‖ + ‖outer u v‖) + ‖⟪u,v⟫_ℂ • outer u u‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = 2 * ‖v‖ + ‖⟪u,v⟫_ℂ‖ := by
      simp only [outer, InnerProductSpace.norm_rankOne, norm_smul, hn, one_mul, mul_one, two_mul]
    _ ≤ 3 * ‖v‖ := by
      have hi := norm_inner_le_norm (𝕜 := ℂ) u v
      rw [hn, one_mul] at hi
      linarith

private theorem continuous_flightOuter {u v : ℝ → H.E} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun q => outer (u q) (v q)) := by
  change Continuous (fun q => ContinuousLinearMap.smulRightL ℂ H.E H.E (innerSL ℂ (v q)) (u q))
  exact ((ContinuousLinearMap.smulRightL ℂ H.E H.E).continuous.comp
    ((innerSL ℂ).continuous.comp hv)).clm_apply hu

theorem flightAxisGenerator_continuous {u v : ℝ → H.E} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun q => flightAxisGenerator (u q) (v q)) :=
  ((continuous_flightOuter hv hu).sub (continuous_flightOuter hu hv)).sub
    ((hu.inner (𝕜 := ℂ) hv).smul (continuous_flightOuter hu hu))

open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-- A norm-continuous bounded-operator generator yields an operator-norm
solution, with unitarity inherited from the strong skew flow on vectors. -/
theorem exists_normUnitaryEvolution (B : ℝ → Op H) (hskew : ∀ q, (B q).adjoint = -B q)
    (hB : Continuous B) (q₀ : ℝ) :
    ∃ U : ℝ → Unitary H H, (∀ v, U q₀ v = v) ∧
      ∀ q, HasDerivAt (fun s => unitaryOp (U s)) (B q * unitaryOp (U q)) q := by
  have hbound (a b : ℝ) : ∃ M : ℝ≥0, ∀ q ∈ Icc a b, ‖B q‖ ≤ M := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hB.norm.continuousOn : ContinuousOn _ (Icc a b))
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun q hq => (hM (mem_image_of_mem _ hq)).trans (le_max_left _ _)⟩
  have hbc (v : H.E) : Continuous (fun q => B q v) := hB.clm_apply continuous_const
  obtain ⟨U,hU,hUd⟩ := QG.Scalar.Fields.exists_strongUnitaryEvolution B hskew hbc hbound q₀
  have hUC : Continuous (fun q => unitaryOp (U q)) := by
    rw [continuous_iff_continuousAt]
    intro q
    obtain ⟨M,hM⟩ := hbound (q-1) (q+1)
    have hL : LipschitzOnWith M (fun s => unitaryOp (U s)) (Icc (q-1) (q+1)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [dist_eq_norm, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hm := (convex_Icc (q-1) (q+1)).norm_image_sub_le_of_norm_deriv_le
        (𝕜 := ℝ) (C := (M : ℝ) * ‖v‖) (f := fun r => U r v)
        (fun r _ => (hUd r v).differentiableAt) (fun r hr => by
          rw [(hUd r v).deriv]
          exact ((B r).le_opNorm _).trans (by rw [(U r).norm_map]; gcongr; exact hM r hr)) ht hs
      rw [sub_apply]
      change ‖U s v - U t v‖ ≤ _
      simpa only [mul_right_comm (M : ℝ) ‖v‖ ‖s-t‖] using hm
    exact (hL.continuousOn q ⟨by linarith, by linarith⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  let F : ℝ → Op H := fun q => B q * unitaryOp (U q)
  have hF : Continuous F := hB.mul hUC
  have hI (q : ℝ) : (∫ s in q₀..q, F s) = unitaryOp (U q) - unitaryOp (U q₀) := by
    ext v
    let ev := ContinuousLinearMap.apply ℂ H.E v
    change ev (∫ s in q₀..q, F s) = _
    rw [← ev.intervalIntegral_comp_comm (hF.intervalIntegrable q₀ q)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hUd s v) ((ev.continuous.comp hF).intervalIntegrable q₀ q)
  have he : (fun q => unitaryOp (U q)) = fun q => (∫ s in q₀..q, F s) + unitaryOp (U q₀) := by
    funext q
    rw [hI, sub_add_cancel]
  refine ⟨U,hU,fun q => ?_⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable q₀ q)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  rw [he]
  exact hd.add_const _

/-- Parallel transport of the moving direction in operator norm. The
velocity is the actual supplied derivative, including the phase term. -/
theorem flightAxis_transport {u v : ℝ → H.E} (hd : ∀ q, HasDerivAt u (v q) q)
    (hn : ∀ q, ‖u q‖ = 1) (hv : Continuous v) (q₀ : ℝ) :
    ∃ U : ℝ → Unitary H H, (∀ z, U q₀ z = z) ∧
      (∀ q, U q (u q₀) = u q) ∧
      (∀ q, HasDerivAt (fun s => unitaryOp (U s))
        (flightAxisGenerator (u q) (v q) * unitaryOp (U q)) q) := by
  let B q := flightAxisGenerator (u q) (v q)
  have hskew (q : ℝ) : (B q).adjoint = -B q := flightAxisGenerator_skew (hd q) hn
  have hB : Continuous B := flightAxisGenerator_continuous
    (continuous_iff_continuousAt.mpr fun q => (hd q).continuousAt) hv
  obtain ⟨U,hU,hUd⟩ := exists_normUnitaryEvolution B hskew hB q₀
  have haxis (q : ℝ) : HasDerivAt u (B q (u q)) q := by
    rw [show B q (u q) = v q from flightAxisGenerator_apply (hd q) hn]
    exact hd q
  have hcol (q : ℝ) : HasDerivAt (fun s => U s (u q₀)) (B q (U q (u q₀))) q :=
    ((ContinuousLinearMap.apply ℂ H.E (u q₀)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q (hUd q)
  have he := skewODE_unique hskew hcol haxis (hU (u q₀))
  exact ⟨U,hU,congrFun he,hUd⟩

end QG.Scalar.Records
