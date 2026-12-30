import QG.Scalar.Measurements.Stations.Readout.StationSeedDates
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMenu

/-! Uniform radial and angular margins for the fitted launches. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Canonical.Stations QG.Canonical.StationPlacement
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open private prior_positive_strength from QG.Scalar.Measurements.Stations.SeedInteriorFits

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The closed radial interval above the lower affine mark has a positive
physical radius uniformly over the original seed box. -/
theorem SeedBox.station_launchRadius {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {p : Param} {H : Harmonics}
    (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ ρ > (0:ℝ), ∀ θ : P.box, ∀ J : Cell, J.range ⊆ P.layer.range →
    ∀ r ∈ hits (P.D θ.val) J, ρ ≤ ((P.D θ.val).q (0,r)).2 := by
  intro P
  obtain ⟨_, _, _, _, K, hK, hSec⟩ := B.station_secants E hLift hRadius hτ V I hI
  have hA : 0 < I.A := sub_pos.mpr I.inside.2
  let lo := I.A/K
  have hLo : 0 < lo := div_pos hA hK
  let S := priorRadiusPairs P ∩ Prod.snd ⁻¹' Ici lo
  let R (a : Param × ℝ) := ((P.D a.1).q (0,a.2)).2
  let W := B.V ∩ {θ : Param | 0 < θ.1}
  have hBW : P.box ⊆ W := fun θ hθ => ⟨B.covers hθ, prior_positive_strength hθ⟩
  obtain ⟨hRim, d, _, hArc, hQ, _⟩ := IncomingTube.smooth_arc B.opened B.spans B.tracks
  have hPairs : IsCompact (priorRadiusPairs P) :=
    priorRadiusPairs_compact (hRim.continuousOn.mono hBW) (fun _ _ => rfl)
  have hCompact : IsCompact S := hPairs.inter_right (isClosed_Ici.preimage continuous_snd)
  have hCont : ContinuousOn R S := hQ.continuousOn.snd.mono
    (fun a ha => ⟨hBW ha.1.1, hArc _ (hBW ha.1.1) ha.1.2⟩)
  have hPositive (a : Param × ℝ) (ha : a ∈ S) : 0 < R a := by
    obtain ⟨F, hSeed, hF, _⟩ := (B.tracks a.1 (B.covers ha.1.1)).chart
    have hAgree : F.realize hχ hSeed = P.D a.1 := hF
    have hInterval : a.2 ∈ Icc 0 F.rim := by
      have h := ha.1.2
      rwa [← hAgree] at h
    change 0 < ((P.D a.1).q (0,a.2)).2
    rw [← hAgree]
    exact (F.fields.orientation (0,a.2) ⟨F.zero_u, F.arc hInterval⟩ (hLo.trans_le ha.2)).1
  have hHit (θ : P.box) (J : Cell) (hLayer : J.range ⊆ P.layer.range)
      (r : ℝ) (hr : r ∈ hits (P.D θ.val) J) : (θ.val,r) ∈ S := by
    let D := P.D θ.val
    have hrInterval : r ∈ Icc 0 D.rim := Ioo_subset_Icc_self hr.1
    have hZero : (0 : ℝ) ∈ Icc 0 D.rim := ⟨le_rfl, D.regular.2.2.2.2.2.1.le⟩
    have hUpper : D.affine r ≤ K*r := by
      have h := (hSec θ hZero hrInterval hrInterval.1).2.2.2
      change D.affine r - D.affine 0 ≤ K*(r-0) at h
      simpa only [D.ends.1, sub_zero] using h
    have hMark : I.A < D.affine r := (hLayer hr.2).1
    have hrLo : lo ≤ r := (div_le_iff₀ hK).mpr (by
      rw [mul_comm r K]
      exact hMark.le.trans hUpper)
    exact ⟨⟨θ.property, hrInterval⟩, hrLo⟩
  by_cases hNonempty : S.Nonempty
  · obtain ⟨q, hq, hMin⟩ := hCompact.exists_isMinOn hNonempty hCont
    exact ⟨R q, hPositive q hq, fun θ J hLayer r hr => hMin (hHit θ J hLayer r hr)⟩
  · exact ⟨1, zero_lt_one, fun θ J hLayer r hr => (hNonempty ⟨_, hHit θ J hLayer r hr⟩).elim⟩

/-- The common fixed bump determines the disk clearance before the scale
and the finite mixing are chosen. -/
theorem stationLaunchAngular {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ ρ > (0:ℝ), ∀ {N : ℕ} {k : Scale N} {l A u D K ε : ℝ} {W : ℕ → ℝ}
      (M : StationAngularMenu T l A u D K W ε k) (d : Fin 5) (i : Fin k.cols × Fin k.s),
      ∀ n ∈ tsupport (M.menu.test d i), Metric.ball n ρ ⊆ (O d).region := by
  have hLocal (d : Fin 5) : ∃ δ > (0:ℝ), thickening δ (tsupport (T d).bump) ⊆ (O d).region :=
    (T d).bump_compact.exists_thickening_subset_open isOpen_ball (T d).bump_region
  choose δ hδ hDisk using hLocal
  let ρ := Finset.univ.inf' Finset.univ_nonempty δ
  refine ⟨ρ, (Finset.lt_inf'_iff _).mpr (fun d _ => hδ d), ?_⟩
  intro N k l A u D K ε W M d i n hn
  have hRaw (j : Fin k.cols × Fin k.s) :
      tsupport ((T d).raw N (M.grid.m j)) ⊆ tsupport (T d).bump := by
    rw [show (T d).raw N (M.grid.m j) = (T d).bump * (fun q =>
        ((N:ℝ)^2)⁻¹ * stationAngularOsc ((p:ℝ)*(M.grid.m j).1) ((p:ℝ)*(M.grid.m j).2) 0 q) from
      funext ((T d).raw_apply N (M.grid.m j))]
    exact tsupport_mul_subset_left
  have hSupport := (stationAngularMix_support (fun j => (T d).raw N (M.grid.m j)) (M.mix d)
    (fun j => ⟨((T d).raw_supported N (M.grid.m j)).1,
      ((T d).raw_supported N (M.grid.m j)).2.1, hRaw j⟩) i).2.2
  rw [M.test d] at hn
  exact (ball_subset_ball (Finset.inf'_le δ (Finset.mem_univ d))).trans
    ((ball_subset_thickening (hSupport hn) (δ d)).trans (hDisk d))

end QG.Scalar.Measurements.Stations
