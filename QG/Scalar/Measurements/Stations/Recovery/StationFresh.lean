import QG.Scalar.Measurements.Stations.Recovery.StationBell
import QG.Scalar.Measurements.Stations.Recovery.StationFreshDilation
import QG.Scalar.Measurements.Stations.Readout.StationIdleCoordinates
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! Compare the joint channel with the identity and one actual environment state. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Binding.TrainJointRead (product product_pull)
open private identityChannel identity_pull left_mul from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

set_option autoImplicit false

private theorem station_processed_product {H M W : Hilbert} (J : Split H M W)
    (z : M.E) (hz : ‖z‖ = 1) (P : Op H) (T : Op M) :
    isometry (station_environmentColumn J z hz) (J.left.pull P * J.right.pull T) =
      ev z T • P := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, sandwich (station_environmentColumn J z hz).toContinuousLinearMap _ y⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪J.pair x z, (J.left.pull P * J.right.pull T) (J.pair y z)⟫_ℂ =
    ⟪x, (ev z T • P) y⟫_ℂ
  rw [mul_apply_eq_comp, J.second, J.first, J.inner, smul_apply, inner_smul_right, ev, mul_comm]

private theorem station_environment_read {H M W : Hilbert} (J : Split H M W)
    (u : H.E) (hu : ‖u‖ = 1) (z : M.E) (T : Op M) :
    ev (J.pair u z) (J.right.pull T) = ev z T := by
  rw [ev, J.second, J.inner, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, one_mul]
  rfl

private theorem station_completeError_le_two {H X : Hilbert} (A B : Channel H X) :
    completeError A B Set.univ ≤ 2 := by
  apply Real.sSup_le _ zero_le_two
  rintro _ ⟨_, _, _, _, _, _, ρ, σ, _, _, rfl⟩
  apply csSup_le (Set.nonempty_of_mem (zeroReading ρ σ))
  rintro _ ⟨T, _, hT, rfl⟩
  exact (norm_sub_le_of_le ((readBound ρ T).trans hT) ((readBound σ T).trans hT)).trans_eq (by norm_num)

/-- Bell loss on the decoded output controls the whole channel in complete
error, with the environment fixed to its actual output on one unit input. -/
theorem station_fresh_of_bellError {H K X : Hilbert} [FiniteDimensional ℂ H.E]
    (S : Split H K X) (Φ : Channel H X) (u : H.E) (hu : ‖u‖ = 1) (σ : State K)
    (hσ : Reduced (Φ.pull ∘ S.right.pull) (Density.pure u hu) σ)
    {ε : ℝ} (hε : 0 ≤ ε) (hBell : BellError (Φ.pull ∘ S.left.pull) ε) :
    ∃ Λ : Pull H X, Fresh S σ Λ ∧ ErrorLE Φ.pull Λ (32 * Real.sqrt ε) := by
  by_cases hsmall : ε < 1 / 4
  · obtain ⟨N, W, Q, V, hΦ⟩ := station_finiteInputDilation Φ
    obtain ⟨M, ⟨R⟩⟩ := hasSplit K N
    obtain ⟨B, _, hLeft, hRight, _⟩ := reassociateSplit_exists S Q R
    have hBell' : BellError (process B.left V).pull ε := by
      have he : ((process B.left V).pull : Pull H H) = Φ.pull ∘ S.left.pull := by
        funext T
        rw [hΦ]
        change sandwich V.toContinuousLinearMap (B.left.pull T) =
          sandwich V.toContinuousLinearMap (Q.left.pull (S.left.pull T))
        rw [hLeft]
      rw [he]
      exact hBell
    obtain ⟨w, hw, hnear⟩ := station_bell_environmentColumn B V u hu hε hsmall hBell'
    let V₀ := station_environmentColumn B w hw
    let Λ₀ := process Q.left V₀
    let E := postChannel Q.left S.right
    obtain ⟨Z, ⟨J⟩⟩ := hasSplit H W
    let A := product J S (identityChannel H) E
    let z := V u
    let z₀ := V₀ u
    have hz : ‖z‖ = 1 := (V.norm_map u).trans hu
    have hz₀ : ‖z₀‖ = 1 := (V₀.norm_map u).trans hu
    let U := station_environmentColumn J z hz
    let U₀ := station_environmentColumn J z₀ hz₀
    let Λ := process A U
    have hProduct (v : W.E) (hv : ‖v‖ = 1) (P : Op H) (T : Op K) :
        (process A (station_environmentColumn J v hv)).pull
          (S.left.pull P * S.right.pull T) = ev v (E.pull T) • P := by
      change isometry (station_environmentColumn J v hv)
        (A.pull (S.left.pull P * S.right.pull T)) = _
      rw [show A = product J S (identityChannel H) E from rfl, product_pull, identity_pull,
        station_processed_product]
    have hFresh : Fresh S σ Λ.pull := by
      refine ⟨⟨Λ, fun _ => rfl⟩, fun P T => ?_⟩
      change (process A (station_environmentColumn J z hz)).pull _ = _
      rw [hProduct, hσ T, pureRead, hΦ]
      change ev z (E.pull T) • P =
        ⟪u, sandwich V.toContinuousLinearMap (Q.left.pull (S.right.pull T)) u⟫_ℂ • P
      rw [sandwichEntry]
      rfl
    have hΛ₀ : Λ₀ = process A U₀ := by
      apply channel_eq_of_pull_eq
      intro F
      apply station_finiteLeftTestExt S Λ₀.pull (process A U₀).pull _ F
      intro P T
      change isometry V₀ (Q.left.pull (S.left.pull P * S.right.pull T)) =
        (process A (station_environmentColumn J z₀ hz₀)).pull (S.left.pull P * S.right.pull T)
      rw [left_mul, ← hLeft, ← hRight, station_processed_product, hProduct]
      have hz₀Read : ev z₀ (E.pull T) = ev w (R.left.pull T) := by
        change ev (B.pair u w) (Q.left.pull (S.right.pull T)) = _
        rw [← hRight, station_environment_read B u hu]
      rw [hz₀Read]
    have hdiff : ‖U₀.toContinuousLinearMap - U.toContinuousLinearMap‖ ≤
        ‖V.toContinuousLinearMap - V₀.toContinuousLinearMap‖ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      intro x hx
      change ‖J.pair x z₀ - J.pair x z‖ ≤ _
      have hp : J.pair x (z₀ - z) = J.pair x z₀ - J.pair x z :=
        map_sub (pairWith (swapLegs J) x) z₀ z
      rw [← hp, pairNorm, hx, one_mul, norm_sub_rev]
      simpa only [sub_apply, LinearIsometry.coe_toContinuousLinearMap, hu, mul_one]
        using (V.toContinuousLinearMap - V₀.toContinuousLinearMap).le_opNorm u
    have h₁ : completeError Φ Λ₀ Set.univ ≤ 2 * (4 * Real.sqrt ε) := by
      rw [hΦ]
      exact (processedDistance Q.left V V₀ Set.univ).trans (mul_le_mul_of_nonneg_left hnear zero_le_two)
    have h₂ : completeError Λ₀ Λ Set.univ ≤ 2 * (4 * Real.sqrt ε) := by
      rw [hΛ₀]
      exact (processedDistance A U₀ U Set.univ).trans
        (mul_le_mul_of_nonneg_left (hdiff.trans hnear) zero_le_two)
    refine ⟨Λ.pull, hFresh, Φ, Λ, fun _ => ⟨rfl, rfl⟩, ?_⟩
    exact (completeError_triangle Φ Λ₀ Λ Set.univ).trans (by linarith [Real.sqrt_nonneg ε])
  · let Λ := partialExpectation S σ
    refine ⟨Λ.pull, blankFresh S σ, Φ, Λ, fun _ => ⟨rfl, rfl⟩,
      (station_completeError_le_two Φ Λ).trans ?_⟩
    have hroot := Real.sqrt_le_sqrt (le_of_not_gt hsmall)
    rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      norm_num] at hroot
    linarith

end QG.Scalar.Measurements.Stations
