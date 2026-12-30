import QG.Scalar.Measurements.NullFaces.Flux.StationProbeShift
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeSphere
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeRadial

/-! Radial integration of the mixed Komar identity to the rim. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (completeIn)
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationProbe_continuousOn_of_tip {R : ℝ} {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hLim : Tendsto f (𝓝[>] 0) (𝓝 0)) (hPos : ∀ r ∈ Ioc 0 R, ContinuousAt f r) :
    ContinuousOn f (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with hr₀ | hr₀
  · subst r
    have hRight : ContinuousWithinAt f (Ioi 0) 0 := by
      change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
      rwa [h0]
    exact (continuousWithinAt_Ioi_iff_Ici.mp hRight).mono Icc_subset_Ici_self
  · exact (hPos r ⟨hr₀,hr.2⟩).continuousWithinAt

/-- The mixed current at the rim separates into its integrated tensor
and scalar moments. Both signed fields have vanishing tip terms. -/
theorem SeedDiamondRawInputs.stationProbeBalance
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let R := D.rim
        let X := P.polarLieCoordinate U.ξ
        let C := stationProbeBlock D u v
        stationProbeCurrent D v X R =
          (R^2 * C R - 2 * ∫ r in Ioc 0 R, r * C r) / (2*R^2) +
            2*c.gamma/R * (∫ r in Ioc 0 R, stationProbeMoment D V.E X r) := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v R X C
  let M := stationProbeCurrent D v X
  let Q := stationProbeMoment D V.E X
  let F (r : ℝ) := M r - r^2 * C r / (2*R^2)
  let K (r : ℝ) := (-1/R^2) * (r * C r)
  let L (r : ℝ) := 2*c.gamma/R * Q r
  have hR : 0 < R := P.rim_pos
  obtain ⟨hShift,hMLim,hCLim⟩ := P.stationProbeShift hχ hz hJu hRu hAu hRv hAv U V
  have hSphere := P.stationProbeSphere hχ hz hJu hRu hAu hRv hAv U V
  have hQ : ContinuousOn Q (Icc 0 R) := (P.stationProbeRadial hχ hz hJu hRu hAu hRv hAv U V).1
  have hM0 : M 0 = 0 := by
    simp [M,stationProbeCurrent]
  have hC0 : C 0 = 0 := by
    simp [C,stationProbeBlock,seedSphereBlock,dot3]
  have hM : ContinuousOn M (Icc 0 R) :=
    stationProbe_continuousOn_of_tip hM0 hMLim (fun r hr => (hShift r hr).1.continuousAt)
  have hC : ContinuousOn C (Icc 0 R) :=
    stationProbe_continuousOn_of_tip hC0 hCLim (fun r hr => (hShift r hr).2.continuousAt)
  have hF : ContinuousOn F (Icc 0 R) :=
    hM.sub (((continuous_id.pow 2).continuousOn.mul hC).div_const _)
  have hF0 : F 0 = 0 := by simp [F,hM0]
  have hFDeriv (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt F (K r + L r) r := by
    have hr' : r ∈ Ioc 0 R := ⟨hr.1,hr.2.le⟩
    have hMd : HasDerivAt M (r^2 * stationProbeBlockJet D u v r / (2*R^2) + L r) r :=
      (hShift r hr').1.congr_deriv (hSphere r hr')
    have hCd : HasDerivAt C (stationProbeBlockJet D u v r) r := (hShift r hr').2
    have hD := hMd.sub ((((hasDerivAt_id' r).pow 2).mul hCd).div_const (2*R^2))
    refine hD.congr_deriv ?_
    simp [K,Pi.pow_apply]
    field_simp [hR.ne']
    ring
  have hKI : IntervalIntegrable K volume 0 R :=
    (continuousOn_const.mul (continuous_id.continuousOn.mul hC)).intervalIntegrable_of_Icc hR.le
  have hLI : IntervalIntegrable L volume 0 R :=
    (continuousOn_const.mul hQ).intervalIntegrable_of_Icc hR.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF hFDeriv (hKI.add hLI)
  rw [intervalIntegral.integral_add hKI hLI, hF0, sub_zero] at hFTC
  simp only [intervalIntegral.integral_of_le hR.le, K, L, Q, integral_const_mul] at hFTC
  change M R = _
  calc
    _ = F R + R^2 * C R / (2*R^2) := by dsimp only [F]; ring
    _ = _ := by
      rw [← hFTC]
      field_simp [hR.ne']
      ring

end QG.Scalar.Laboratory
