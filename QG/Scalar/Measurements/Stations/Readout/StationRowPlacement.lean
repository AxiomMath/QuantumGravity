import QG.Scalar.Measurements.Stations.Readout.StationHitChange

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Stations QG.Canonical.StationPlacement Set Metric
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false

/-- At distance at most `a/N`, a row with reserved timing and support margins
fits the actual member's window and the common collar. -/
theorem SeedBox.station_rowPlacement {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {p : Param} {H : Harmonics}
    (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ a > (0:ℝ), ∀ θ β : P.box, ∀ J : Cell, J.range ⊆ P.layer.range →
    ∀ {N : ℕ} {width t σ : ℝ}, 0 < N → ‖θ.val-β.val‖ ≤ a/N →
    J.upper-J.lower ≤ width →
    (∀ r ∈ hits (P.D θ.val) J,
      t + σ + b/N ≤ date (P.D θ.val) r ∧ date (P.D θ.val) r - (t-σ) ≤ width - b/N) →
    QG.Canonical.StationPlacement.Window (P.D β.val) J width t σ ∧
    ∀ (j : Fin 5) (K : Footprint),
      fits (P.D θ.val) (P.D θ.val).domain (hits (P.D θ.val) J) (P.disks j) (width-b/N)
        (Icc (t-σ) (t+σ)) K →
      fits (P.D β.val) P.collar (hits (P.D β.val) J) (P.disks j) width
        (Icc (t-σ) (t+σ)) K := by
  intro P
  obtain ⟨K₀, hK₀, hHit⟩ := B.station_hitChange E hLift hRadius hτ V I hI
  have hK : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hb : 0 < b := B.spans.1
  let a := b/(2*K₀)
  refine ⟨a, div_pos hb (mul_pos (by norm_num) hK), ?_⟩
  intro θ β J hLayer N width t σ hN hDist hWidth hTiming
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let gap := b/(2*(N:ℝ))
  have hGap : 0 < gap := div_pos hb (mul_pos (by norm_num) hN₀)
  have hSplit : b/(N:ℝ) = 2*gap := by dsimp only [gap]; field_simp [hN₀.ne']
  have hMove : K₀*‖θ.val-β.val‖ ≤ gap := calc
    _ ≤ K₀*(a/N) := mul_le_mul_of_nonneg_left hDist hK.le
    _ = _ := by dsimp only [a, gap]; field_simp [hK.ne', hN₀.ne']
  have hInside : J.range ⊆ Ioo 0 (P.D β.val).B :=
    hLayer.trans (subset_closure.trans (P.interior β.val β.property))
  obtain ⟨s₀, hs₀, hCenter⟩ := stationReserved_centre_exists (P.D β.val) J hInside
  refine ⟨⟨hInside, hWidth, ⟨s₀, hs₀, hCenter⟩, gap, hGap, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨r, hr, _, hDate, _⟩ := hHit β θ J hLayer s hs
    change |date (P.D β.val) s - date (P.D θ.val) r| ≤ K₀*‖β.val-θ.val‖ at hDate
    rw [norm_sub_rev β.val θ.val] at hDate
    obtain ⟨hDateLower, hDateUpper⟩ := abs_le.mp (hDate.trans hMove)
    obtain ⟨hStart, hEnd⟩ := hTiming r hr
    exact ⟨by linarith only [hStart, hDateLower, hSplit],
      by linarith only [hEnd, hDateUpper, hSplit, hGap]⟩
  · intro j K hFit
    have hDomain : (P.D θ.val).domain ⊆ P.collar :=
      subset_closure.trans (P.common.choose_spec.choose_spec.2.2 θ.val θ.property).2.2.1
    have hSlab : (P.D β.val).slab = (P.D θ.val).slab :=
      (B.slab β.val).trans (B.slab θ.val).symm
    obtain ⟨ε, hε, hSupport⟩ := hFit
    refine ⟨ε, hε, ?_⟩
    intro u hu
    obtain ⟨hTime, hFoot⟩ := hSupport u hu
    refine ⟨by rwa [hSlab], ?_⟩
    intro y hy
    obtain ⟨hBall, hy₀, hDisk, r, hr, hNear⟩ := hFoot hy
    obtain ⟨s, hs, _, _, hSpatial⟩ := hHit θ β J hLayer r hr
    have hUnit : ‖direction y‖ = 1 := norm_smul_inv_norm hy₀
    refine ⟨hBall.trans hDomain, hy₀, hDisk, s, hs, ?_⟩
    let q := radialMap (P.D θ.val).q (0,r) (direction y)
    let q' := radialMap (P.D β.val).q (0,s) (direction y)
    change dist (u,y) q' ≤ width
    calc
      _ ≤ dist (u,y) q + dist q q' := dist_triangle _ _ _
      _ ≤ (width-b/(N:ℝ))+gap := add_le_add hNear ((hSpatial _ hUnit).trans hMove)
      _ ≤ width := by linarith only [hSplit, hGap]

end QG.Scalar.Measurements.Stations
