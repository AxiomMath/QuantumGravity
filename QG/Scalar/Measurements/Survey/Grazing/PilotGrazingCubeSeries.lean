import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSymbolSeries
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

/-! Exact Fourier expansion of a compact scalar aperture on the normalized endpoint cube. -/

noncomputable section

open Filter MeasureTheory Metric Set UnitAddTorus WithLp QG.ScalarModel
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Binding.ReceiptFarSymbolSeries (absolute_coefficients cut_cartesian_derivatives torusPoint)
open private torusPoint_openQuotient from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSymbolSeries
open private pilotGrazingCubeBump from QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

set_option autoImplicit false
set_option maxHeartbeats 2100000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev CubeCoordinates := Fin 3 → ℝ

/-- The coefficient uses the negative radian phase and the original Cartesian measure. -/
def pilotGrazingCubeCoefficient (f : Space3 → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∫ x, grazingCarrierPhase (-(grazingReciprocalSite (2*Real.pi) n)) x * f x

private theorem cubeSeries_character (n : Fin 3 → ℤ) (x : CubeCoordinates) :
    mFourier n (torusPoint x) = grazingCarrierPhase (grazingReciprocalSite (2*Real.pi) n) (toLp 2 x) := by
  have hArg : Complex.I * (⟪grazingReciprocalSite (2*Real.pi) n,toLp 2 x⟫_ℝ : ℝ) =
      ∑ i : Fin 3, 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Complex.I * ((⟪2*Real.pi*(n i : ℝ), x i⟫_ℝ : ℝ) : ℂ) = _
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [grazingCarrierPhase, hArg, Complex.exp_sum]
  simp only [mFourier, ContinuousMap.coe_mk, torusPoint]
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_coe_apply]
  simp

private theorem cubeSeries_site_neg (n : Fin 3 → ℤ) :
    grazingReciprocalSite (2*Real.pi) (-n) = -grazingReciprocalSite (2*Real.pi) n := by
  ext i
  change 2*Real.pi*((-n i : ℤ) : ℝ) = -(2*Real.pi*(n i : ℝ))
  simp

private theorem cubeSeries_norm_bound {x : CubeCoordinates} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, |x i| ≤ r) : ‖x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by simpa only [Real.norm_eq_abs] using hx i)

private theorem cubeSeries_torus_eq {x y : CubeCoordinates} (h : torusPoint x = torusPoint y)
    (hx : ∀ i, |x i| ≤ (3/5:ℝ)) (hy : ∀ i, |y i| ≤ (1/3:ℝ)) : x = y := by
  funext i
  have h₀ : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp h₀
  have hj' : (j : ℝ) = x i-y i := by simpa only [zsmul_eq_mul, mul_one] using hj
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (hx i)
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (hy i)
  have hJ₁ : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have hJ₂ : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  have hJ : j = 0 := by omega
  simpa only [hJ, Int.cast_zero, eq_comm, sub_eq_zero] using hj'

private theorem cubeSeries_test_one (x : Space3) (hx : ∀ i : Fin 3, |x i| ≤ 1/3) :
    pilotGrazingCubeTest x = 1 := by
  change (∏ i : Fin 3, pilotGrazingCubeBump (x i)) = 1
  apply Finset.prod_eq_one
  intro i _
  apply pilotGrazingCubeBump.one_of_mem_closedBall
  simpa [pilotGrazingCubeBump, Metric.mem_closedBall, Real.dist_eq] using
    (hx i).trans (by norm_num : (1/3:ℝ) ≤ 11/20)

private theorem cubeSeries_coefficient_eq (f : Space3 → ℂ)
    (hs : ∀ x ∈ tsupport f, ∀ i : Fin 3, |x i| ≤ 1/3) (F : C(UnitAddTorus (Fin 3), ℂ))
    (hF : ∀ x : CubeCoordinates, ‖x‖ ≤ (1/2:ℝ) → F (torusPoint x) = f (toLp 2 x))
    (n : Fin 3 → ℤ) : mFourierCoeff F n = pilotGrazingCubeCoefficient f n := by
  let U : Set CubeCoordinates := {x | ∀ i, x i ∈ Ioc (-1/2:ℝ) (-1/2+1)}
  let K (x : CubeCoordinates) := grazingCarrierPhase (-(grazingReciprocalSite (2*Real.pi) n))
    (toLp 2 x) * f (toLp 2 x)
  have hU : MeasurableSet U := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  rw [mFourierCoeff_eq_integral (⇑F) n (fun _ => -1/2)]
  change (∫ x in U, mFourier (-n) (torusPoint x) • F (torusPoint x)) = _
  calc
    _ = ∫ x in U, K x := by
      apply setIntegral_congr_fun hU
      intro x hx
      have hHalf (i : Fin 3) : |x i| ≤ (1/2:ℝ) := by
        exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
      change mFourier (-n) (torusPoint x) • F (torusPoint x) = K x
      rw [cubeSeries_character, cubeSeries_site_neg, hF x (cubeSeries_norm_bound (by norm_num) hHalf)]
      rfl
    _ = ∫ x, K x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hOff : toLp 2 x ∉ tsupport f := by
        intro h
        apply hx
        intro i
        obtain ⟨ha,hb⟩ := abs_le.mp (hs (toLp 2 x) h i)
        exact ⟨by linarith, by linarith⟩
      simp only [K, image_eq_zero_of_notMem_tsupport hOff, mul_zero]
    _ = _ := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp' K).symm

/-- The cutoff Fourier series reproduces the aperture at every Cartesian point. -/
theorem pilotGrazingCubeSeries {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ tsupport f, ∀ i : Fin 3, |x i| ≤ 1/3) :
    Summable (pilotGrazingCubeCoefficient f) ∧
    ∀ x : Space3, HasSum (fun n => ((pilotGrazingCubeTest x : ℝ) : ℂ) *
      (pilotGrazingCubeCoefficient f n * grazingCarrierPhase (grazingReciprocalSite (2*Real.pi) n) x)) (f x) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let G : CubeCoordinates → ℂ := f ∘ L
  have hG : ContDiff ℝ ∞ G := hf.comp L.contDiff
  have hSupport : tsupport G ⊆ ball 0 (1/2) := by
    change tsupport (f ∘ L.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro x hx
    exact mem_ball_zero_iff.mpr
      ((cubeSeries_norm_bound (by norm_num) (hs _ hx)).trans_lt (by norm_num))
  have hCompact : HasCompactSupport G :=
    (isCompact_closedBall (0 : CubeCoordinates) (1/2)).of_isClosed_subset
      (isClosed_tsupport G) (hSupport.trans ball_subset_closedBall)
  obtain ⟨D, _, hDeriv⟩ := hCompact.exists_bound_iteratedFDeriv hG 4
  obtain ⟨F, g, hF, hFBound, hGBound, hInit, hGDeriv⟩ :=
    cut_cartesian_derivatives (r := 4) G (hG.of_le (by simp)) hSupport
      (fun x => by simpa only [norm_iteratedFDeriv_zero] using hDeriv 0 (by decide) x)
      (hDeriv 4 le_rfl)
  have hClosed (x : CubeCoordinates) (hx : ‖x‖ ≤ (1/2:ℝ)) :
      F (torusPoint x) = f (toLp 2 x) := by
    have he : IsClosed {y : CubeCoordinates | F (torusPoint y) = G y} :=
      isClosed_eq (F.continuous.comp torusPoint_openQuotient.continuous) hG.continuous
    apply (closure_minimal hF he)
    rw [closure_ball 0 (by norm_num : (1/2:ℝ) ≠ 0)]
    exact mem_closedBall_zero_iff.mpr hx
  obtain ⟨_, _, hAbsolute⟩ := absolute_coefficients (ι := Fin 3) (r := 4) (by decide)
  have hSummable : Summable (mFourierCoeff F) :=
    (hAbsolute F g hFBound hGBound hInit hGDeriv).1.of_norm
  have hCoe (n : Fin 3 → ℤ) := cubeSeries_coefficient_eq f hs F hClosed n
  refine ⟨hSummable.congr hCoe, fun x => ?_⟩
  let q := torusPoint (ofLp x)
  have hSeries := (hasSum_mFourier_series_apply_of_summable hSummable q).mul_left
    (pilotGrazingCubeTest x : ℂ)
  have hResult : (pilotGrazingCubeTest x : ℂ)*F q = f x := by
    by_cases hx : x ∈ tsupport f
    · rw [cubeSeries_test_one x (hs x hx), Complex.ofReal_one, one_mul]
      exact hClosed (ofLp x)
        ((cubeSeries_norm_bound (by norm_num) (hs x hx)).trans (by norm_num))
    · rw [image_eq_zero_of_notMem_tsupport hx]
      by_cases hCube : x ∈ pilotGrazingCubeSupport
      · let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1/2:ℝ))
        let y : CubeCoordinates := (e q).1
        have hq : torusPoint y = q := e.symm_apply_apply q
        have hHalf (i : Fin 3) : |y i| ≤ (1/2:ℝ) := by
          have hi : y i ∈ Ioc (-1/2:ℝ) (-1/2+1) := (e q).2 i
          exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        rw [← hq, hClosed y (cubeSeries_norm_bound (by norm_num) hHalf)]
        have hOff : toLp 2 y ∉ tsupport f := by
          intro h
          have hxy := cubeSeries_torus_eq hq.symm hCube (hs (toLp 2 y) h)
          exact hx (show x ∈ tsupport f from (show toLp 2 (ofLp x) ∈ tsupport f from hxy.symm ▸ h))
        rw [image_eq_zero_of_notMem_tsupport hOff, mul_zero]
      · rw [pilotGrazingCubeTest_zero x hCube, Complex.ofReal_zero, zero_mul]
  rw [hResult] at hSeries
  refine hSeries.congr_fun fun n => ?_
  simp only [smul_eq_mul, hCoe, q, cubeSeries_character, toLp_ofLp]

end QG.Scalar.Measurements.Stations
