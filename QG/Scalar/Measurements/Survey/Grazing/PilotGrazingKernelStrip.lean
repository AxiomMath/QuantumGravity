import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredOrbit
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension

/-! The signed flow strip can be chosen independently of the seed box width. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingSecantExtension
open scoped Classical Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {τ : ℝ}

theorem pilotGrazingKernelStrip (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ d A δ cap : ℝ, F.TangentWindow d A ∧ δ ∈ Ioc 0 d ∧ 4*τ < F.time/δ ∧
      0 < cap ∧ ∀ {x : Realized c} {e : Canonical.Background x}
        {χ : Test} {hχ : Completion χ} {b τ₀ : ℝ} {center : Param}
        (B : SeedBox e hχ b τ₀ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      ∃ O : Set Param, IsOpen O ∧ closedBall center B.r ⊆ O ∧ O ⊆ B.V ∧
        (∀ β ∈ O, 0 < β.1) ∧
        F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ τ ∧
        ∀ m, ContDiffOn ℝ ∞
          (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
          (O ×ˢ Ioo (-τ) τ) := by
  obtain ⟨d, A, δ, cap₀, W, hδ, hTime, hcap₀, hOrbit⟩ := pilotGrazing_orbitCap F hτ
  obtain ⟨d₀, hd₀, _, τ₀, hτ₀, _, hFamily⟩ :=
    F.family_smooth_buffered_below (half_pos hcap₀)
  let cap := min d₀ (τ₀ / (2*τ))
  have hTwoTime : 0 < 2*τ := mul_pos zero_lt_two hτ
  have hcap : 0 < cap := lt_min hd₀ (div_pos hτ₀ hTwoTime)
  have hLong : τ ≤ τ₀ / cap := by
    apply (le_div_iff₀ hcap).mpr
    have h := (le_div_iff₀ hTwoTime).mp (min_le_right d₀ (τ₀/(2*τ)))
    change cap * (2*τ) ≤ τ₀ at h
    nlinarith [mul_nonneg hτ.le hcap.le]
  refine ⟨d, A, δ, cap, W, hδ, hTime, hcap, ?_⟩
  intro x e χ hχ b τBox center B hSize
  let X := closedBall center B.r
  let U := B.V ∩ {β : Param | 0 < β.1}
  let y (β : Param) := energyData c (seedLabel c χ β)
  have hU : IsOpen U := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hSub : X ⊆ U := fun β hβ => ⟨B.covers hβ, B.pilot_positive hβ⟩
  have hSmooth : TangentBuffer.SmoothFamily y U := seed_smooth_on c χ U (fun _ h => h.2)
  have hLocal (p : X) : ∃ ρ > 0, ball p.val ρ ⊆ U ∧
      F.KernelDomain y (ball p.val ρ) δ τ ∧
      ∀ m, ContDiffOn ℝ ∞ (fun q : Param × ℝ => coordinates m (F.flow (y q.1) q.2))
        (ball p.val ρ ×ˢ Ioo (-τ) τ) := by
    have hpSize : xNorm 6 (y p.val) ≤ cap := by
      change xNorm 6 (energyData c (seedLabel c χ p.val)) ≤ cap
      rw [← B.label p.val (hSub p.property).1]
      exact (hSize p.val p.property).le
    obtain ⟨ρ, hρ, hBall, T, hT, ε, _, hε, _, hData, hCoords, _⟩ :=
      hFamily hU (hSub p.property) hSmooth hpSize ⟨hcap, min_le_left _ _⟩
    refine ⟨ρ, hρ, hBall, ?_, ?_⟩
    · intro q hq
      have hqSize : xNorm 6 (y q) < cap₀ :=
        (hData q hq).2.1.trans_lt (hε.2.trans_lt (half_lt_self hcap₀))
      exact hOrbit (seedLabel c χ q) hqSize
    · intro m
      have hτT := hLong.trans hT.le
      exact (hCoords m).mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hτT) hτT))
  choose ρ hρ hBall hKernel hCoords using hLocal
  let O := ⋃ p : X, ball p.val (ρ p)
  have hCover : X ⊆ O := fun p hp => mem_iUnion.mpr
    ⟨⟨p,hp⟩, mem_ball_self (hρ ⟨p,hp⟩)⟩
  have hInside : O ⊆ U := fun p hp => by
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact hBall q hq
  refine ⟨O, isOpen_iUnion (fun _ => isOpen_ball), hCover, fun p hp => (hInside hp).1,
    fun p hp => (hInside hp).2, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact hKernel q p hq
  · intro m
    change ContDiffOn ℝ ∞ (fun q : Param × ℝ => coordinates m (F.flow (y q.1) q.2))
      ((⋃ p : X, ball p.val (ρ p)) ×ˢ Ioo (-τ) τ)
    rw [iUnion_prod_const]
    exact ContDiffOn.iUnion_of_isOpen (fun p => hCoords p m) (fun _ => isOpen_ball.prod isOpen_Ioo)

end QG.Scalar.Measurements.Stations
