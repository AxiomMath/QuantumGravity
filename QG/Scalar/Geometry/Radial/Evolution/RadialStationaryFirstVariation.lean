import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixUniformResidual

/-! The differentiated stationary equation on the original compact radial chart. -/

noncomputable section
open Set Metric ContinuousLinearMap Filter
open scoped ContDiff NNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private phaseSixAuxiliary_zero from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual

@[reducible] private local instance radialFirstVariationWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance radialFirstVariationWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- The completed horizontal residual derivative is the free load with the
auxiliary state held fixed. The first derivative of the selected stationary
graph is minus its image under the strong vertical inverse. Both operator
bounds are uniform in the fixed compact set of dates. -/
theorem continuation_selected_stationary_first_variation
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ R > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t : K,
      ∃ F : StrongPhaseSixParameter → StrongAux, ∃ Z : Phase → StrongAux,
      ∃ T : StrongAux ≃L[ℝ] StrongAux,
      ∃ L : Phase →L[ℝ] StrongAux,
        PhaseSixResidualOn (A.y t) (A.a t) 1 R F ∧
        Z 0 = 0 ∧
        T.toContinuousLinearMap = fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux ∧
        L = fderiv ℝ F 0 ∘L ContinuousLinearMap.inl ℝ Phase StrongAux ∧
        ‖L‖ ≤ B ∧ ‖T.symm.toContinuousLinearMap‖ ≤ C ∧
        (∀ w : Amp, SmoothEnergy w →
          (∀ᶠ s : ℝ in 𝓝 0,
            phaseSixAuxiliary (A.a t) (s • coordinates 6 w, Z (s • coordinates 6 w)) =
              A.solve t (A.y t + s • w)) ∧
          HasDerivAt (fun s : ℝ => Z (s • coordinates 6 w))
            (-(T.symm (L (coordinates 6 w)))) 0 ∧
          ‖T.symm (L (coordinates 6 w))‖ ≤ (C * B) * xNorm 6 w ∧
          ∀ v : TestAux, compactAux v →
            HasDerivAt (fun s : ℝ =>
              weakVariation units (A.y t + s • w) (A.a t) (testAux v))
              ⟪strongAuxiliaryForget (L (coordinates 6 w)), includeWeakAux v⟫_ℝ 0) := by
  obtain ⟨R, hR, F, hF, hphys⟩ := continuationCentre_phaseSixUniformResidual_on_compact A hK 1
  obtain ⟨B, hB, hNorm⟩ := hF.bounds
  obtain ⟨C, hC, hInv⟩ := continuation_centre_uniform_strong_inverse_on_compact A hK
  obtain ⟨r, hr, G, hGraph⟩ := continuation_selected_mixed_compact A hK 1
  refine ⟨R, hR, B, hB, C, hC, fun t => ?_⟩
  obtain ⟨Z, hZ₀, hZ, _, _, hSel⟩ := hGraph t
  obtain ⟨T, hT, hTC⟩ := hInv t t.2
  let D := fderiv ℝ (F t) 0
  let L := D ∘L ContinuousLinearMap.inl ℝ Phase StrongAux
  have hD : HasFDerivAt (F t) D 0 :=
    ((hF.smooth t).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).differentiableAt_one.hasFDerivAt
  have hDZ : HasFDerivAt Z (fderiv ℝ Z 0) 0 :=
    (hZ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt_one.hasFDerivAt
  have hTD : T.toContinuousLinearMap = D ∘L ContinuousLinearMap.inr ℝ Phase StrongAux := by
    ext u : 1
    apply strongAuxiliaryForget_injective
    rw [ContinuousLinearEquiv.coe_coe, hT]
    exact (continuationCentre_phaseSixResidual_verticalDerivative A t one_ne_zero hR
      (F t) (hphys t) u).symm
  have hDB : ‖D‖ ≤ B := by
    have H := hNorm t 0 (mem_ball_self hR) 1 le_rfl
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball (mem_ball_self hR),
      norm_iteratedFDeriv_one] at H
  have hLB : ‖L‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro w
    change ‖D (w, 0)‖ ≤ B * ‖w‖
    simpa [Prod.norm_def] using (D.le_opNorm (w, (0 : StrongAux))).trans
      (mul_le_mul_of_nonneg_right hDB (norm_nonneg _))
  refine ⟨F t, Z, T, L, hphys t, hZ₀, hTD, rfl, hLB, hTC, fun w hw => ?_⟩
  let v := coordinates 6 w
  let q (s : ℝ) := s • v
  let ray (s : ℝ) := (q s, Z (q s))
  let Y (s : ℝ) := A.y t + s • w
  have hy := (A.lift t).2.1
  have hY (s : ℝ) : SmoothEnergy (Y s) := fun m => x_add (hy m) (x_smul s (hw m))
  have hcoord (s : ℝ) : coordinates 6 (A.y t) + q s = coordinates 6 (Y s) := by
    dsimp only [Y]
    rw [coordinates_add (hy 6) (x_smul s (hw 6)), coordinates_smul s (hw 6)]
  have hq₀ : q 0 = 0 := zero_smul ℝ v
  have hq : HasDerivAt q v 0 := by
    simpa only [q, one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hZray : HasDerivAt (Z ∘ q) (fderiv ℝ Z 0 v) 0 := by
    have hDZ' : HasFDerivAt Z (fderiv ℝ Z 0) (q 0) := by rwa [hq₀]
    exact hDZ'.comp_hasDerivAt 0 hq
  have hRay₀ : ray 0 = 0 := by simp [ray, hq₀, hZ₀]
  have hRay : HasDerivAt ray (v, fderiv ℝ Z 0 v) 0 := hq.prodMk hZray
  have hSmall : ∀ᶠ s : ℝ in 𝓝 0, xNorm 6 (Y s - A.y t) < r := by
    have hc : Continuous (fun s : ℝ => |s| * xNorm 6 w) :=
      continuous_abs.mul continuous_const
    have hs : ∀ᶠ s : ℝ in 𝓝 0, |s| * xNorm 6 w < r :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
    filter_upwards [hs] with s hs
    dsimp only [Y]
    rw [add_comm (A.y t), add_sub_cancel_right, xNorm_smul s (hw 6)]
    exact hs
  have hSel' : ∀ᶠ s : ℝ in 𝓝 0,
      phaseSixAuxiliary (A.a t) (ray s) = A.solve t (Y s) ∧
        Energy.Stationary units (Y s) 0 (A.solve t (Y s)) := by
    filter_upwards [hSmall] with s hs
    have hp : coordinates 6 (Y s) - coordinates 6 (A.y t) = q s := by
      rw [← hcoord, add_comm, add_sub_cancel_right]
    obtain ⟨hEq, hStat, _⟩ := hSel (Y s) (hY s) hs
    exact ⟨by simpa only [hp, ray] using hEq, hStat⟩
  have hRayR : ∀ᶠ s : ℝ in 𝓝 0, ray s ∈ ball (0 : StrongPhaseSixParameter) R := by
    exact hRay.continuousAt (hRay₀.symm ▸ ball_mem_nhds _ hR)
  have hZero : F t ∘ ray =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hSel', hRayR] with s hs hR'
    apply ((hphys t).2.2.2 _ hR' (Y s) (hY s) (hcoord s)).mpr
    rw [hs.1]
    intro a ha
    obtain ⟨test, rfl⟩ := exists_testAux ha
    exact stationary_compact_weak_zero hs.2 (hY s) test ha
  have hD' : HasFDerivAt (F t) D (ray 0) := by rwa [hRay₀]
  have hEquation : D (v, fderiv ℝ Z 0 v) = 0 :=
    ((hD'.comp_hasDerivAt 0 hRay).congr_of_eventuallyEq hZero.symm).unique
      (hasDerivAt_const _ _)
  have hsplit : L v + T (fderiv ℝ Z 0 v) = 0 := by
    calc
      _ = D (v, 0) + D (0, fderiv ℝ Z 0 v) := by
        rw [← ContinuousLinearEquiv.coe_coe T, hTD]
        rfl
      _ = D (v, fderiv ℝ Z 0 v) := by rw [← map_add]; simp
      _ = 0 := hEquation
  have hZeq : fderiv ℝ Z 0 v = -(T.symm (L v)) := by
    have h' : T (fderiv ℝ Z 0 v) = -(L v) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsplit
    simpa only [ContinuousLinearEquiv.symm_apply_apply, map_neg] using congrArg T.symm h'
  refine ⟨hSel'.mono (fun _ hs => hs.1), hZeq ▸ hZray, ?_, fun test hTest => ?_⟩
  · calc
      ‖T.symm (L v)‖ ≤ C * ‖L v‖ :=
        (T.symm.toContinuousLinearMap.le_opNorm (L v)).trans
          (mul_le_mul_of_nonneg_right hTC (norm_nonneg _))
      _ ≤ C * (B * ‖v‖) := mul_le_mul_of_nonneg_left
        ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLB (norm_nonneg _))) hC
      _ ≤ (C * B) * xNorm 6 w := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm (hw 6)) hB) hC
  · let ℓ : StrongAux →L[ℝ] ℝ :=
      (innerSL ℝ (includeWeakAux test)).comp strongAuxiliaryForget
    let line (s : ℝ) : StrongPhaseSixParameter := (q s, 0)
    have hl : HasDerivAt line (v, 0) 0 := hq.prodMk (hasDerivAt_const _ _)
    have hl₀ : line 0 = 0 := by simp [line, hq₀]
    have hlR : ∀ᶠ s : ℝ in 𝓝 0, line s ∈ ball (0 : StrongPhaseSixParameter) R := by
      exact hl.continuousAt (hl₀.symm ▸ ball_mem_nhds _ hR)
    have hDline : HasFDerivAt (F t) D (line 0) := by rwa [hl₀]
    have h := ℓ.hasFDerivAt.comp_hasDerivAt 0 (hDline.comp_hasDerivAt 0 hl)
    change HasDerivAt (fun s => ⟪includeWeakAux test, strongAuxiliaryForget (F t (line s))⟫_ℝ)
      ⟪includeWeakAux test, strongAuxiliaryForget (L v)⟫_ℝ 0 at h
    have h' : HasDerivAt (fun s => ⟪strongAuxiliaryForget (F t (line s)), includeWeakAux test⟫_ℝ)
        ⟪strongAuxiliaryForget (L v), includeWeakAux test⟫_ℝ 0 := by
      convert h using 1
      · funext s
        exact real_inner_comm _ _
      · exact real_inner_comm _ _
    apply h'.congr_of_eventuallyEq
    filter_upwards [hlR] with s hs
    have hh := (hphys t).2.2.1 _ hs (Y s) (hY s) (hcoord s) test hTest
    have hfixed : phaseSixAuxiliary (A.a t) (line s) = A.a t := by
      exact (show phaseSixAuxiliary (A.a t) (line s) = phaseSixAuxiliary (A.a t) 0 from rfl).trans
        (phaseSixAuxiliary_zero (A.a t))
    rw [hfixed] at hh
    exact hh.symm

end QG.Scalar.Geometry.Dirichlet
