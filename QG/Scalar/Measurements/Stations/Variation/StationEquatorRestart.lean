import QG.Scalar.Measurements.Stations.Variation.SeedWard
import QG.Scalar.Fields.Peierls.WaitGaugeRestoredSpectrum

/-! Return to the original Cauchy datum in the second signed wait. The
jet radius is imposed on the seed alone, before selection of the prior. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow
open private stripHistory_starts from QG.Scalar.Measurements.Stations.Optics.SignedRestart

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label}

theorem stationEquator_restart (hτ : 0 < τ) (hd : Canonical.Regular e (stripHistory z τ)) :
    Canonical.segment e (stripHistory z τ) 1 τ =ᵐ[volume] energyData c z := by
  obtain ⟨hy,δ,hδ,hyδ,ha⟩ := validWaitBounds e hd le_rfl
    (show 0 < (stripHistory z τ).length by simp [stripHistory])
  obtain ⟨_,ε,hε,hzε,hs⟩ := validWaitBounds e hd le_rfl
    (show 1 < (stripHistory z τ).length by simp [stripHistory])
  obtain ⟨h₀,h₁⟩ := stripHistory_starts e z τ
  rw [h₀] at hy hyδ
  change |-τ| ≤ e.time/δ at ha
  change |2*τ| ≤ e.time/ε at hs
  have hneg : |-τ| ≤ e.time/ε := by
    rw [abs_of_pos (by positivity : 0 < 2*τ)] at hs
    rw [abs_neg,abs_of_pos hτ]
    linarith
  simpa only [neg_neg,Canonical.segment] using
    (signedRestartReturn e hy hδ hyδ ha (EventuallyEq.of_eq h₁) hε hzε hneg).1

/-- The two original Legendre slots can be evaluated through the inverse
translation on the common open interval. -/
theorem stationEquator_legendre (D : Canonical.Null.Diamond e b z)
    (hτ : 0 < τ) (hd : Canonical.Regular e (stripHistory z τ)) (v : Source) (r : Space3) :
    let d := stripHistory z τ
    boundaryLegendreDirection c D.g D.field (faceTranslateSource τ v) (0,r) =
      boundaryLegendreDirection c (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1)
        v (τ,r) := by
  intro d
  let T := faceTimeTranslate τ
  let U := ScalarModel.interior d 1
  have hT : T (0,r) = (τ,r) := by ext <;> simp [T]
  have hI : τ ∈ ScalarModel.interior (stripHistory z τ) 1 := by
    rw [stripHistory_interior z hτ]
    exact ⟨hτ,by linarith⟩
  have ho : IsOpen U := isOpen_Ioo
  have hnear : ∀ᶠ p in 𝓝 ((0 : ℝ),r), (T p).1 ∈ U :=
    (continuous_fst.comp T.continuous).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by rw [Function.comp_apply,hT]; exact hI))
  have hi (p : Four) : faceTimeTranslate (-τ) (T p) = p := by ext <;> simp [T]
  obtain ⟨hg,hφ⟩ := stripHistory_fields D hτ hd
  have hg' : D.g =ᶠ[𝓝 (0,r)] Canonical.waitMetric e d 1 ∘ T := by
    filter_upwards [hnear] with p hp
    exact (congrArg D.g (hi p)).symm.trans (hg (x := T p) hp).symm
  have hφ' : D.field =ᶠ[𝓝 (0,r)] Canonical.waitScalar e d 1 ∘ T := by
    filter_upwards [hnear] with p hp
    exact (congrArg D.field (hi p)).symm.trans (hφ (x := T p) hp).symm
  exact (legendre_shift c v hg' hφ').trans (congrArg
    (boundaryLegendreDirection c (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1) v) hT)

theorem stationEquator_rate (B : StationaryEnergy c) :
    ∃ a > 0, ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y < a →
      let A := B.lift y
      let u := Canonical.Energy.data y
      let p := Canonical.Energy.potentials A
      HamiltonianRateJetBounds (u.metric c p) (u.momentum c p) (1 + A.2.1) A.2.2
        u.pi (partialD u.phi) := by
  obtain ⟨s,hs,hRate⟩ := B.hamiltonian_rate_bounds
  obtain ⟨K,hK,hQuad⟩ := B.graph_quadratic
  let a := min B.radius (min (1/K) (s/2))
  have haB : a ≤ B.radius := min_le_left ..
  have haK : a ≤ 1/K := (min_le_right ..).trans (min_le_left ..)
  have has : a ≤ s/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨a,lt_min B.positive (lt_min (one_div_pos.mpr hK) (half_pos hs)),?_⟩
  intro y hy hn
  have hN : xNorm 2 y < a := (lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans_lt hn
  have hY : inBall B.radius y := ⟨hy 2,hN.trans_le haB⟩
  have hq : ‖coordinates 2 y‖ < a := (coordinates_norm_le_xNorm (hy 2)).trans_lt hN
  have hQ : coordinates 2 y ∈ Metric.ball 0 B.radius := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hq.trans_le haB
  have hKq : K * ‖coordinates 2 y‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hq.le.trans haK)
  have hw : ‖B.w (coordinates 2 y)‖ ≤ ‖coordinates 2 y‖ :=
    (hQuad _ hQ).trans (by nlinarith [norm_nonneg (coordinates 2 y)])
  exact hRate hY hy (by linarith [hw.trans_lt hq])

end QG.Scalar.Measurements.Stations
