import QG.Scalar.Measurements.Survey.Rim.PilotRimSite
import QG.Scalar.Measurements.Survey.Rim.PilotRimCarrierNonzero

/-! The two scheduled stationary commands have normalized literal compact sites. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency probeShape)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}
  {B : SeedBox e hχ b τ center}

/-- The literal sine carrier for each of the two commands is fixed
before selecting a predicted or actual member of the prior. -/
theorem SeedPilotAnnulus.eventually_rimCarrierSite (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (D : Design) (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i) :
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∀ᶠ N : ℕ in atTop,
      ∀ {t₀ C : ℝ}, t₀ ≤ J.T/2 → 3*D.depth ≤ C*b →
      ∀ (A : PilotChosenSchedule D κ N t₀ C) (disk : Fin 5) (i : Fin 6), i.val < 2 →
      let y := (b - D.depth/N) • (P.disks disk).center
      let K := κ i * frequency N i
      let r := D.depth/(8*N)
      ∃ (p : Space3) (f : TT), ‖p‖ = K ∧ ⟪y,p⟫_ℝ = 0 ∧
        flat (f,0) (f,0) = 1 ∧ tensorSite f ⊆ closedBall y r ∧
        tensorSite f ⊆ ball y (C/N) ∧ ‖y‖ < b ∧ b - ‖y‖ ≤ C/N ∧
        StationPlacement.direction y ∈ (P.disks disk).region ∧
        (∃ (hr : 0 < r)
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖)
          (a : ℝ), 0 < a ∧ f = a • grazingLiteralTT χrim pilotRimTest (isCompact_closedBall 0 1)
            (fun _ hq => pilotRimTest_zero_off hq) y p hr K 1 true hAnn) ∧
        ∀ {h₀ : ℝ → ℝ}, probeShape h₀ →
          let d := pilotChosenRimDuration D N i K
          let dates := tsupport (fun t => h₀ ((t-A.start i)/d)/d)
          ∀ β : P.box,
            StationPlacement.fits (P.D β.val) (P.D β.val).domain (Ioc 0 (P.D β.val).rim)
              (P.disks disk) (C*b/N) dates (fun _ => tensorSite f) ∧
            StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim)
              (P.disks disk) (C*b/N) dates (fun _ => tensorSite f) := by
  intro P χrim
  obtain ⟨K₀,_,hNonzero⟩ := exists_pilotRim_literal_nonzero χrim (hi := b) J.posRadius
  have hRes (i : Fin 6) : ∀ᶠ N : ℕ in atTop, K₀/κ i < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have hRes' := eventually_all.mpr hRes
  have hScale : Tendsto (fun N : ℕ => D.depth/(8*(N:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,← div_eq_mul_inv,div_div,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D.depth/8)
  filter_upwards [J.eventually_rimSite hτ V hI D κ hκ,hRes',
    hScale.eventually_lt_const (half_pos J.posRadius)] with N hSite hLarge hSmall
  intro t₀ C ht₀ hC A disk i hi y K r
  obtain ⟨p,hp,hTan,hyLo,hyHi,hYDepth,hDir,hBall,hFit⟩ :=
    hSite.2 ht₀ hC A disk i hi
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hSite.1
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hSite.1
  have hFreq : (N : ℝ) ≤ frequency N i := by
    simp only [frequency,hi,↓reduceIte]
    simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (show (1 : ℝ) ≤ 25/24 by norm_num)
  have hK : K₀ < K := by
    have h := (div_lt_iff₀ (hκ i)).mp (hLarge i)
    exact (h.trans_le (mul_le_mul_of_nonneg_right hFreq (hκ i).le)).trans_eq (mul_comm _ _)
  have hr : 0 < r := div_pos D.depthPositive (mul_pos (by norm_num) hn)
  have hχr : χrim.rOut + r < ‖y‖ := by
    change J.lo/2 + r < ‖y‖
    change r < J.lo/2 at hSmall
    linarith only [hSmall,hyLo]
  obtain ⟨hAnn,hSupport⟩ := pilotRim_literal_support χrim y p hr K true hχr
  let f₀ := grazingLiteralTT χrim pilotRimTest (isCompact_closedBall 0 1)
    (fun _ hq => pilotRimTest_zero_off hq) y p hr K 1 true hAnn
  have hNz : f₀ ≠ 0 := by
    have h := hNonzero y p hyLo.le hyHi.le (hp.symm ▸ hK) hTan hr hAnn
    change grazingLiteralTT χrim pilotRimTest (isCompact_closedBall 0 1)
      (fun _ hq => pilotRimTest_zero_off hq) y p hr ‖p‖ 1 true hAnn ≠ 0 at h
    rwa [hp] at h
  obtain ⟨f,a,ha,hf,hFlat,hFun⟩ := exists_pilotRim_normalized f₀ hNz
  have hTensor := hFun.trans hSupport
  exact ⟨p,f,hp,hTan,hFlat,hTensor,hTensor.trans hBall,hyHi,hYDepth,hDir,
    ⟨hr,hAnn,a,ha,hf⟩,fun h => hFit h f hTensor⟩

end QG.Scalar.Measurements.Stations
