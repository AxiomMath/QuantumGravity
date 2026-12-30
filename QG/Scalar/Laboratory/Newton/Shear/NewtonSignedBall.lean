import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Laboratory.Newton.Shear.NewtonGraphBall
import QG.Scalar.Laboratory.Newton.Shear.NewtonMovingBall
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentGrowth

/-! Signed graph transport from local comparison columns. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false

/-- A single graph-form estimate propagates a norm approximation through
the signed interval. Neither the test velocity nor the residual must be
chosen continuously in the date or linearly in the comparison vector. -/
theorem newton_signed_ball {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p r A M D : ℝ} (hp : 0 ≤ p) (hA : 0 < A) (hM : 0 ≤ M)
    (t : ℝ) (U : ℝ → Unitary H H)
    (hU : ∀ s ∈ uIcc 0 t, ∀ u, ContinuousAt (fun q => U q u) s)
    (x : H.E) {v : H.E} (hv : E.P (Iic r) v = v) (hStart : E.graphBound p v A)
    (hTest : ∀ s ∈ uIcc 0 t, ∀ u y, E.P (Iic r) u = u → Graph (E.power p) u y →
      ‖y‖ ≤ A * Real.exp (|t| * M + 1) →
      ∃ w z b, E.P (Iic r) w = w ∧ Graph (E.power p) w z ∧
        |(⟪y,z⟫_ℂ).re| ≤ M * ‖y‖^2 ∧ HasDerivAt (fun q => U q u) b s ∧ ‖b + U s w‖ ≤ D) :
    ∃ w, E.P (Iic r) w = w ∧ E.graphBound p w (A * Real.exp (|t| * M + 1)) ∧
      ‖x - U t w‖ ≤ ‖x - U 0 v‖ + |t| * D := by
  let V (s : ℝ) := U (t * s)
  let a (s : ℝ) := A * Real.exp ((|t| * M + 1) * s)
  have ha (s : ℝ) : 0 < a s := mul_pos hA (Real.exp_pos _)
  have hRange {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : t * s ∈ uIcc 0 t := by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht]
      exact ⟨mul_nonneg ht hs.1, mul_le_of_le_one_right ht hs.2⟩
    · rw [uIcc_of_ge ht]
      exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left hs.2 ht,
        mul_nonpos_of_nonpos_of_nonneg ht hs.1⟩
  have hV {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u : H.E) : ContinuousAt (fun q => V q u) s :=
    (hU (t*s) (hRange hs) u).comp (continuousAt_const.mul continuousAt_id)
  obtain ⟨hne,hClosed,hConvex⟩ := newton_graph_ball hE hp r
  have hZero : (a 0)⁻¹ • v ∈ newtonGraphBall E p r := by
    apply (newton_graph_ball_scale E p r (ha 0) v).mpr
    exact ⟨hv, by simpa only [a, mul_zero, Real.exp_zero, mul_one] using hStart⟩
  have hProp := newton_moving_ball hne hClosed hConvex V
    (fun u _ hs => (hV hs u).continuousWithinAt) a (by unfold a; fun_prop) ha (D := |t| * D) x
  have hStep (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (u : H.E)
      (hu : (a s)⁻¹ • u ∈ newtonGraphBall E p r) :
      ∃ (f : ℝ → H.E) (b : H.E), f s = u ∧ HasDerivAt (fun q => V q (f q)) b s ∧
        ‖b‖ ≤ |t| * D ∧ ∀ᶠ q in 𝓝[>] s, (a q)⁻¹ • f q ∈ newtonGraphBall E p r := by
    have hs' := Ico_subset_Icc_self hs
    obtain ⟨huCut,y,hy,hyN⟩ := (newton_graph_ball_scale E p r (ha s) u).mp hu
    have hMax : a s ≤ A * Real.exp (|t| * M + 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_of_le_one_right (by positivity) hs'.2)) hA.le
    obtain ⟨w,z,b,hw,hz,hForm,hDer,hSpeed⟩ :=
      hTest _ (hRange hs') u y huCut hy (hyN.trans hMax)
    let f (q : ℝ) := u + (q-s) • (t • w)
    have hf : f s = u := by simp [f]
    have hd : HasDerivAt f (t • w) s := by
      simpa only [f,id_eq,one_smul] using
        (((hasDerivAt_id s).sub_const s).smul_const (t • w)).const_add u
    have hb : HasDerivAt (fun q => V q (f s)) (t • b) s := by
      rw [hf]
      exact hDer.scomp s (show HasDerivAt (fun q => t*q) t s by
        simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul t)
    refine ⟨f, _, hf, response_moving_clock_deriv V (hV hs') hd hb, ?_, ?_⟩
    · rw [map_real_smul (V s) (V s).continuous, ← smul_add, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hSpeed (abs_nonneg _)
    · exact (newton_tangent_growth hA t s huCut hw hy hz hForm hyN).mono
        fun q hq => (newton_graph_ball_scale E p r (ha q) _).mpr hq
  obtain ⟨w,hw,hFinal⟩ := hProp hStep hZero
  obtain ⟨hCut,hCost⟩ := (newton_graph_ball_scale E p r (ha 1) w).mp hw
  exact ⟨w, hCut, by simpa only [a,mul_one] using hCost,
    by simpa only [V,mul_one,mul_zero] using hFinal⟩

end QG.Scalar.Laboratory
