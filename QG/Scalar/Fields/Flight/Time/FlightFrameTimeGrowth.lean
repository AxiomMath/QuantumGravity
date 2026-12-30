import QG.Scalar.Fields.Flight.Grazing.FlightGrazingStrip
import QG.Scalar.Fields.Flight.Grazing.FlightFrameOpenStrip
import QG.Scalar.Geometry.Flow.JetUniform
import QG.Scalar.Geometry.Flow.ReadingWeighted
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSigned

/-! Uniform weighted bounds for the tangent and its reverse on the signed prior. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Canonical.BH.RegularFlow Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Measurements.Stations
open scoped ContDiff

open private family_xNorm_continuousOn from QG.Scalar.Geometry.Flow.AffineBounds

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem flight_frame_time_growth {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
      (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
      ∀ m : ℕ, ∃ C ≥ (1:ℝ), ∀ θ ∈ closedBall center B.r,
      let z := energyData c (B.z θ)
      ∀ t : ℝ, |t| ≤ τ/4 → ∀ v, SmoothEnergy v →
        xNorm m (F.tangent z v t) ≤ C * xNorm m v ∧
        xNorm m (F.tangent (F.flow z t) v (-t)) ≤ C * xNorm m v := by
  obtain ⟨r, hr, hrGradient, hJet⟩ := F.gradient.jet_uniform
  obtain ⟨d, A, δ, cap₁, W, hδ, hδr, hTime, hcap₁, hStrip⟩ := flight_grazing_strip F hτ hr
  obtain ⟨cap₂, hcap₂, hOpen⟩ := flight_frame_open_strip F hτ hr
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, ?_⟩
  intro x e χ hχ b center B hSmall
  obtain ⟨ρ, _, _, _, _, hKernel, _⟩ := hStrip B
    (fun θ hθ => (hSmall θ hθ).trans_le (min_le_left _ _))
  obtain ⟨O, _, _, ⟨ρ', _, hCover⟩, hSmooth, hRegular⟩ := hOpen B
    (fun θ hθ => (hSmall θ hθ).trans_le (min_le_right _ _))
  let z (θ : Param) := energyData c (seedLabel c χ θ)
  let y (q : Param × ℝ) := F.flow (z q.1) q.2
  let S := closedBall center B.r ×ˢ Icc (-(3*τ/4)) (3*τ/4)
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hSI : S ⊆ O ×ˢ Ioo (-τ) τ :=
    Set.prod_mono (fun θ hθ => hCover (self_subset_cthickening (δ := ρ') _ hθ))
      (Icc_subset_Ioo (by linarith only [hτ]) (by linarith only [hτ]))
  have hFamily : TangentBuffer.SmoothFamily y (O ×ˢ Ioo (-τ) τ) :=
    ⟨fun q hq => (hSmooth q hq).1, hRegular⟩
  let T := τ / 2
  have hTτ : T ≤ τ := by dsimp only [T]; linarith only [hτ]
  have hQuarter : τ / 4 < T := by dsimp only [T]; linarith only [hτ]
  have hTimeT : 4*T < F.time / δ := (mul_le_mul_of_nonneg_left hTτ (by norm_num)).trans_lt hTime
  have hWithin : τ ≤ F.time / δ := by linarith only [hτ, hTime]
  intro m
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    ((family_xNorm_continuousOn hFamily (m+1+2)).mono hSI)
  have hHigh (θ : Param) (hθ : θ ∈ closedBall center B.r)
      (s : ℝ) (hs : |s| ≤ 3*τ/4) : xNorm (m+1+2) (F.flow (z θ) s) ≤ max 0 M := by
    have h := hM (θ,s) ⟨hθ, abs_le.mp hs⟩
    exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs, y] using h :
      |xNorm (m+1+2) (F.flow (z θ) s)| ≤ M).trans (le_max_right _ _))
  obtain ⟨J, hJ, hJetBound⟩ := hJet (m+1+1)
  obtain ⟨L, hL, hCommutator⟩ :=
    F.gradient.linearizedVelocityCommutator_bound (m+1) (le_max_left (0:ℝ) M) hJ.le
  let G := EinsteinFlow.TangentWindow.weightedGrowth m A L T
  let C := max 1 G
  have hWeighted {u : Amp} (hu : SmoothEnergy u) (huSmall : xNorm 6 u ≤ δ)
      (hLow : ∀ s, |s| ≤ T → xNorm 6 (F.flow u s) ≤ δ)
      (hHigh : ∀ s, |s| ≤ T → xNorm (m+1+2) (F.flow u s) ≤ max 0 M)
      {v : Amp} (hv : SmoothEnergy v) (s : ℝ) (hs : |s| < T) :
      xNorm m (F.tangent u v s) ≤ C * xNorm m v := by
    have hComm (q : ℝ) (hq : |q| < T) {w : Amp} (hw : SmoothEnergy w)
        {n : ℕ} (hn : n ≤ m) (a : Fin n → Axis) :
        normAmp (vectorField (F.gradient.linearizedWordRemainder a (F.flow u q) w)) ≤
          L * xNorm n w := by
      have hDate := hq.le.trans (hTτ.trans hWithin)
      have hSolved := ((W.interval hδ hu huSmall).solved.2 q (abs_le.mp hDate)).2.1
      have hBall : inBall r (F.flow u q) :=
        ⟨hSolved 2, (((lower_X (by decide : 2 ≤ 6) (hSolved 6)).2.trans
          (hLow q hq.le)).trans_lt hδr)⟩
      exact hCommutator ⟨hBall.1, hBall.2.trans_le hrGradient⟩ hSolved hw
        (hHigh q hq.le) (hJetBound _ hBall) (by omega) a
    exact (W.weighted_bound_of_commutator (m := m) hδ hu huSmall hTimeT hLow hL hComm hv s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 G) (xNorm_nonneg m v))
  refine ⟨C, le_max_left 1 G, ?_⟩
  intro θ hθ z₀ t ht v hv
  have hLabel : z₀ = z θ := by dsimp only [z₀, z]; rw [B.label θ (B.covers hθ)]
  rw [hLabel]
  obtain ⟨hz, hzSmall, hLow⟩ :=
    hKernel θ (self_subset_cthickening (δ := ρ) _ hθ)
  have htτ : |t| ≤ τ := (ht.trans_lt hQuarter).le.trans hTτ
  have hBase := W.interval hδ hz hzSmall
  have hRestart := W.at_date hδ hz hzSmall hTime hLow htτ
  have htTime : |t| ≤ F.time / δ := htτ.trans hWithin
  have hRestartSmooth := (hBase.solved.2 t (abs_le.mp htTime)).2.1
  have hSum (s : ℝ) (hs : |s| ≤ T) : |t+s| ≤ 3*τ/4 := by
    dsimp only [T] at hs
    linarith only [abs_add_le t s, ht, hs]
  have hShift (s : ℝ) (hs : |s| ≤ T) :
      F.flow (z θ) (t+s) =ᵐ[volume] F.flow (F.flow (z θ) t) s :=
    F.solves_autonomy hBase.solved hRestart.solved htTime hRestart.solved.1.symm
      ((hSum s hs).trans (by linarith only [hτ, hWithin])) (hs.trans (hTτ.trans hWithin))
  refine ⟨hWeighted hz hzSmall (fun s hs => hLow s (hs.trans hTτ))
    (fun s hs => hHigh θ hθ s (hs.trans (by dsimp only [T]; linarith only [hτ])))
    hv t (ht.trans_lt hQuarter), ?_⟩
  refine hWeighted (u := F.flow (z θ) t) hRestartSmooth (hLow t htτ) ?_ ?_ hv (-t) ?_
  · intro s hs
    rw [← xNorm_eq_of_ae 6 (hShift s hs)]
    exact hLow (t+s) ((hSum s hs).trans (by linarith only [hτ]))
  · intro s hs
    rw [← xNorm_eq_of_ae (m+1+2) (hShift s hs)]
    exact hHigh θ hθ (t+s) (hSum s hs)
  · exact (abs_neg t).le.trans_lt (ht.trans_lt hQuarter)

end QG.Scalar.Fields
