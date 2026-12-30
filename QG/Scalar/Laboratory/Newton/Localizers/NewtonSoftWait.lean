import QG.Scalar.Laboratory.Newton.Flow.NewtonBandWait
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftAction

/-! The bounded waiting tests under additional factors on the fitted columns. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral Fields

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem newton_wait_projection_residual {H : Hilbert} (E : Spectrum H)
    (r : ℝ) (x y : H.E) :
    ‖x - E.P (Iic r) x‖ ≤ ‖y - E.P (Iic r) y‖ + 2 * ‖x - y‖ := by
  let P := E.P (Iic r)
  have hContract : ‖P y - P x‖ ≤ ‖x - y‖ := by
    rw [← map_sub, norm_sub_rev x y]
    exact (fromSpectral E).toEvents.contract measurableSet_Iic _
  change ‖x - P x‖ ≤ ‖y - P y‖ + 2 * ‖x - y‖
  calc
    ‖x - P x‖ ≤ ‖x - y‖ + ‖y - P x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x - y‖ + (‖y - P y‖ + ‖P y - P x‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ‖y - P y‖ + 2 * ‖x - y‖ := by linarith only [hContract]

/-- Postcomposition by a soft action preserves both endpoint tests on the
same fitted orbit, using the forward action at zero and the inverse at
the terminal signed date. -/
theorem NewtonBandWait.trans {H : Hilbert} {c : Constants} {A : Shear c} {S : Sectors H}
    {Z V : Unitary H H} {a : ℝ} {O : ℕ → Op H} {z : Label} {target : Amp} {t : ℝ}
    {weight : NewtonWeight} (h : NewtonBandWait A S Z a O z target t weight)
    (soft : NewtonSoftAction c S V) :
    NewtonBandWait A S (Z.trans V) a O z target t weight := by
  obtain ⟨P, hP, hc, path⟩ := h
  obtain ⟨ρ, hρ, hSoft⟩ := soft P hP hc
  refine ⟨P, hP, hc, ?_⟩
  intro r hr η hη
  obtain ⟨θ, hθ, motion⟩ := path (min r ρ) (lt_min hr hρ) (η / 4) (by positivity)
  refine ⟨θ, hθ, ?_⟩
  have hInv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  filter_upwards [motion, hSoft, hInv.eventually_le_const (show 0 < η / 4 by positivity)]
    with L hPath hApply hSmall hL
  obtain ⟨f, Y, p, M, R, hY, hAmp, hFit, hp, hM, hR, hK, hTest, hIn, hOut⟩ := hPath hL
  let E := weight.spectrum c S
  let K := (1 + R)^p * Real.exp (|t| * M + 1)
  let U (u : Amp) := (S.displacement (L • u)).trans (S.scaling L)
  let G (u : Amp) := (U (responseLargeKickCenterLabel A hL u)).trans Z
  have hE : E.nonnegative := weight.nonnegative c S
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hBase : 0 ≤ (1 + R)^p := Real.rpow_nonneg (by positivity) _
  have hKBase : (1 + R)^p ≤ K := le_mul_of_one_le_right hBase (Real.one_le_exp (by positivity))
  obtain ⟨hf, hfw, hLocal⟩ := hTest
  have hTest' : NewtonDyadMotion c S a O P r L t p M K f weight := by
    refine ⟨hf, hfw, fun s hs => ?_⟩
    obtain ⟨hsE, ⟨q, hq, hDist⟩, hRest⟩ := hLocal s hs
    exact ⟨hsE, ⟨q, hq, hDist.trans (min_le_left _ _)⟩, hRest⟩
  have hAt (s : ℝ) (hs : s ∈ uIcc 0 t) {u : H.E} (hu : E.graphBound p u K) :
      ‖V (U (f s) u) - U (f s) u‖ ≤ L⁻¹ ∧
        ‖V.symm (U (f s) u) - U (f s) u‖ ≤ L⁻¹ := by
    obtain ⟨hsE, ⟨q, hq, hDist⟩, hWeights, _, h₁₇, _⟩ := hLocal s hs
    obtain ⟨y, hy, hyNorm⟩ := hu
    obtain ⟨w, hw, hwNorm⟩ := powerMono hE (show (16 : ℝ) ≤ p by linarith only [hp]) hy
    exact hApply q hq hsE (hDist.trans (min_le_right _ _)) (hf s) hWeights h₁₇
      (weight.free (by norm_num) ⟨w, hw, hwNorm.trans (hyNorm.trans (le_min_iff.mp hK).2)⟩)
  refine ⟨f, Y, p, M, R, hY, hAmp, hFit.trans (by linarith only [hη]), hp, hM, hR,
    hK, hTest', ?_, ?_⟩
  · intro v hv hvNorm
    let g := G (amplitude c.hbar z) v
    let x := (U (f 0)).symm g
    let y := E.P (Iic R) x
    let x' := (U (f 0)).symm (V g)
    change ‖x' - E.P (Iic R) x'‖ ≤ η
    have hx : ‖x‖ ≤ 1 := by simpa only [x, g, LinearIsometryEquiv.norm_map] using hvNorm
    obtain ⟨w, hw, hwNorm⟩ := newton_projected_power hE hp₀ hR x
    have hy : E.graphBound p y K :=
      ⟨w, hw, hwNorm.trans ((mul_le_of_le_one_right hBase hx).trans hKBase)⟩
    have hOld : ‖g - U (f 0) y‖ ≤ η / 4 := by
      rw [← (U (f 0)).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
      exact hIn v hv hvNorm
    have hNear : ‖x' - y‖ ≤ η / 4 + L⁻¹ := by
      change ‖(U (f 0)).symm (V g) - y‖ ≤ _
      rw [← (U (f 0)).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (V (U (f 0) y)) _).trans
        (add_le_add ?_ (hAt 0 left_mem_uIcc hy).1)
      rw [← map_sub, V.norm_map]
      exact hOld
    have hFix : E.P (Iic R) y = y := by
      have hId := E.inter (Iic R) (Iic R) measurableSet_Iic measurableSet_Iic
      rw [inter_self] at hId
      exact (DFunLike.congr_fun hId x).symm
    have hRes := newton_wait_projection_residual E R x' y
    rw [hFix, sub_self, norm_zero, zero_add] at hRes
    exact hRes.trans (by linarith only [hNear, hSmall])
  · intro w hw hwGraph hwNorm
    let u := U (f t) w
    let W := G (toAmp c Y)
    let x := W.symm u
    let x' := W.symm (V.symm u)
    change ‖x' - E.P (Iic (L^(1/2:ℝ))) x'‖ ≤ η
    have hNear : ‖x' - x‖ ≤ L⁻¹ := by
      change ‖W.symm (V.symm u) - W.symm u‖ ≤ _
      rw [← map_sub, W.symm.norm_map]
      exact (hAt t right_mem_uIcc hwGraph).2
    have hOld : ‖x - E.P (Iic (L^(1/2:ℝ))) x‖ ≤ η / 4 := hOut w hw hwGraph hwNorm
    exact (newton_wait_projection_residual E _ x' x).trans
      (by linarith only [hNear, hOld, hSmall, hη])

end QG.Scalar.Laboratory
