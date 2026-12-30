import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledArm
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCommonRay
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchOffset
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCompactAxes

/-! Simultaneous installation of the four scheduled grazing arms. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Canonical
open QG.Canonical.Stations QG.Canonical.PilotSettings QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.ScalarModel.Stations (frequency levels)
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The four grazing arms share the predicted rays, the localization
tolerance, and one compact set containing all their endpoint axes. -/
theorem SeedBox.installedGrazingGrid
    {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8)
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (J : SeedPilotAnnulus B) (D : Design) (cutoff : ContDiffBump (0 : Space3)) (hCut : cutoff.rOut < J.lo)
    (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
    (boundary : x.θ.boundary = shear.boundary sector white)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {δ radius η low high R : ℝ} (hδ : 0 < δ) (hB : 0 < radius) (hη : 0 < η) (hR : 0 ≤ R)
    (hAperture : 2*δ ≤ D.depth/16) (hWidth : ∀ i, (2*J.M)*D.width i ≤ D.depth/16)
    (hLow : low < (J.lo*((J.lo/J.hi*D.grazingSine)/2))/2)
    (hHigh : 2*((J.hi+1)*(J.hi/J.lo*D.grazingSine+(J.lo/J.hi*D.grazingSine)/2)) < high) :
    let P := B.prior hτ V I hI
    let α := (J.lo/J.hi*D.grazingSine)/2
    let U := J.hi/J.lo*D.grazingSine + α
    ∃ a > (0:ℝ), ∃ cost : Fin 6 → PilotGrazingInstalledCosts, ∃ Cgram Agram O : Fin 6 → ℝ,
    ∃ hO : ∀ i, 0 ≤ O i, ∃ Cmin ≥ (1:ℝ), ∃ err : ℕ → ℝ,
    (∀ N, 0 < err N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) err ∧
    ∃ t₁ > (0:ℝ), t₁ ≤ J.T/2 ∧ t₁ < P.time ∧ ∀ t₀ ∈ Ioc 0 t₁, ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let d := δ*ε^4
      let K := fun i => κ i * frequency N i
      ∀ (rim : P.box), ∃ y p : P.box → Fin 5 → ℝ → Space3,
      (∀ θ disk, let Y := y θ disk; let q := p θ disk
        ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ Y q ∧
        b - ‖Y 0‖ = D.depth/N ∧ ‖q 0‖ = 1 ∧
        1 - (⟪Y 0,q 0⟫_ℝ/‖Y 0‖)^2 = D.grazingSine^2/N ∧
        (∀ t ∈ Icc 0 t₀, ‖Y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖q t‖ ∧ ‖q t‖ ≤ 2 ∧
          D.depth/(2*N) ≤ (B.F θ.val).radius t - ‖Y t‖ ∧
          (B.F θ.val).radius t - ‖Y t‖ ≤ 2*D.depth/N ∧ ⟪Y t,q t⟫_ℝ < 0)) ∧
      ∃ axes : Set Amp, IsCompact (ampLp '' axes) ∧ (∀ g ∈ axes, Amplitude g) ∧
      ∀ {C M ξ : ℝ}, Cmin ≤ C → err N ≤ ξ →
      ∀ (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C)
        (Z : PilotChosenBands N C low high 2 K M),
      ∀ L > (0:ℝ), ∀ (disk : Fin 5) (i : Fin 6), 2 ≤ i.val → ∀ θ ∈ pilotGrid N rim,
      ∀ f : Amp, Amplitude (toAmp c f) → normAmp (toAmp c f) ≤ R →
        let Y := y θ disk
        let q := fun t => K i • p θ disk t
        let u := D.endBump N i
        let date := pilotChosenGrazingDate t₀ i
        let rawBand := grazingOddAnnulus (K i*ε^(2:ℕ)) (J.lo*α) ((J.hi+(1:ℝ))*U)
        ∃ (row : PilotChosenGridArm w L A Z disk ξ i θ) (E : Bool → BumpFrame w),
          row.site = .grazing Y q u date E ∧
          (∀ β : P.box, dist β.val θ.val ≤ a/N → Flight P disk row.arm N C β row.site) ∧
          (∀ side j, (E side).q (K i) j ∈ axes ∧ (E side).p (K i) j ∈ axes) ∧
          ∀ side : Bool,
            let z := Y (date side)
            let v := q (date side)
            ∃ input : PilotGrazingReciprocalInput cutoff N δ (κ i) radius J.lo J.hi α U
              (Cgram i) (Agram i) ε z v,
              PilotGrazingInstalledBank (cost i) N C L (K i) d (C*levels N i (K i)) ε ξ z v
                rawBand (Z.bands i) input.tensor (E side) ∧
              (E side).coefficients = pilotGrazingFlightCoefficients S θ (E side) (K i) f := by
  intro P α U
  let grazingIndex (i : Fin 6) : Fin 6 := if 2 ≤ i.val then i else 2
  have hGrazingIndex (i : Fin 6) : 2 ≤ (grazingIndex i).val := by
    unfold grazingIndex
    split
    · assumption
    · decide
  have hκpos (i : Fin 6) : 0 < κ i := zero_lt_one.trans_le (hκ i)
  have arm (i : Fin 6) :=
    B.pilot_installedGrazingArm (w := w) hτ V hI F.base hLift hRadius J D cutoff hCut
      shear sector white boundary κ (grazingIndex i) (hGrazingIndex i) (hκpos _) hδ hB hη
      hAperture (hWidth _) hLow hHigh
  dsimp only at arm
  choose localRadius hLocalRadius cost Cgram Agram localError hLocalError hLocalRapid armEventually using arm
  let a := Finset.univ.inf' Finset.univ_nonempty localRadius
  have ha : 0 < a := (Finset.lt_inf'_iff _).mpr (fun i _ => hLocalRadius i)
  let err (N : ℕ) : ℝ := ∑ i, localError i N
  have hErr (N : ℕ) : 0 < err N :=
    Finset.sum_pos (fun i _ => hLocalError i N) Finset.univ_nonempty
  have hErrAt (i : Fin 6) (N : ℕ) : localError i N ≤ err N :=
    Finset.single_le_sum (fun j _ => (hLocalError j N).le) (Finset.mem_univ i)
  have hRapid : rapid atTop (fun N : ℕ => (N:ℝ)) err := by
    intro power hPower
    choose price hPrice estimate using fun i => hLocalRapid i power hPower
    refine ⟨∑ i, price i, Finset.sum_pos (fun i _ => hPrice i) Finset.univ_nonempty, ?_⟩
    filter_upwards [eventually_all.mpr estimate] with N hEst
    rw [abs_of_pos (hErr N), Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (le_abs_self _).trans (hEst i))
  let rankCap := Finset.univ.sup' Finset.univ_nonempty (fun i => pilotGrazingInstalledRankCap radius δ (κ i))
  let Cmin := max 2 (max (3*D.depth/b) (max ((radius+η)*δ) (max (2*δ+1) rankCap)))
  obtain ⟨O, hO, offset⟩ := pilotGrazingLaunchOffset hF cost hR
  obtain ⟨t₁, ht₁, hTime, hPrior, rays⟩ := B.pilot_commonGrazingRay hτ V hI F.base hLift hRadius J D
  refine ⟨a, ha, cost, Cgram, Agram, O, hO, Cmin, one_le_two.trans (le_max_left _ _),
    err, hErr, hRapid, t₁, ht₁, hTime, hPrior, ?_⟩
  intro t₀ ht₀
  filter_upwards [rays t₀ ht₀, eventually_all.mpr armEventually, eventually_ge_atTop (1:ℕ)]
    with N rayAt armsAt hN
  intro ε d K rim
  choose y p raySpec using rayAt
  refine ⟨y, p, ?_, ?_⟩
  · intro θ disk Y q
    have unit := raySpec θ disk 1 zero_lt_one
    dsimp only at unit
    simp only [one_smul, mul_one] at unit
    obtain ⟨hRay, _, hDepth, hLaunch, hSine, _, hBounds⟩ := unit
    refine ⟨hRay, hDepth, hLaunch, hSine, ?_⟩
    intro t ht
    obtain ⟨hAnn, hLo, hHi, hDepthLo, hDepthHi, hIn, _⟩ := hBounds t ht
    exact ⟨hAnn, hLo, hHi, hDepthLo, hDepthHi, hIn⟩
  · let Endpoint := ↥(pilotGrid N rim) × Fin 5 × Fin 6 × Bool
    let endpointDate (j : Endpoint) := pilotChosenGrazingDate t₀ j.2.2.1 j.2.2.2
    let position (j : Endpoint) := y j.1.val j.2.1 (endpointDate j)
    let momentum (j : Endpoint) := K j.2.2.1 • p j.1.val j.2.1 (endpointDate j)
    have compactAt (j : Endpoint) :=
      PilotGrazingReciprocalInput.compactAxes c (K j.2.2.1) cutoff N δ (κ j.2.2.1) radius
        J.lo J.hi α U (Cgram j.2.2.1) (Agram j.2.2.1) ε (position j) (momentum j)
    choose axes hCompact hAmp hAxes using compactAt
    refine ⟨⋃ j, axes j, ?_, ?_, ?_⟩
    · rw [image_iUnion]
      exact isCompact_iUnion hCompact
    · intro g hg
      obtain ⟨j, hj⟩ := mem_iUnion.mp hg
      exact hAmp j g hj
    · intro C M ξ hCap hξ A Z L hL disk i hi θ hθ f hf hNorm Y q u date rawBand
      have hIndex : grazingIndex i = i := ite_eq_left hi
      have armAt := armsAt i
      rw [hIndex] at armAt
      obtain ⟨hCarrier, build⟩ := armAt
      change κ i * (ε^9)⁻¹ = K i at hCarrier
      have hNreal : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hN)
      have hK : 0 < K i := by
        change 0 < κ i * frequency N i
        apply mul_pos (hκpos i)
        unfold frequency
        split <;> exact Real.rpow_pos_of_pos hNreal _
      obtain ⟨hRay, hStart, hDepth, hLaunch, hSine, hDirection, hBounds⟩ := raySpec θ disk (K i) hK
      have hRankCap : pilotGrazingInstalledRankCap radius δ (κ i) ≤ rankCap :=
        Finset.le_sup' (fun j => pilotGrazingInstalledRankCap radius δ (κ j)) (Finset.mem_univ i)
      dsimp only [Cmin] at hCap
      simp only [max_le_iff] at hCap
      obtain ⟨hTwo, hDepthCap, hCover, hBox, hRank⟩ := hCap
      have hEarly : t₀ < P.time := ht₀.2.trans_lt hPrior
      obtain ⟨row, E, _, hSite, hFlight, banks⟩ :=
        build hL ((div_le_iff₀ B.spans.1).mp hDepthCap) hCover
          ((lt_add_one (2*δ)).trans_le hBox) (hRankCap.trans hRank)
          ⟨ht₀.1, ht₀.2.trans hTime⟩ hEarly hTwo ((hErrAt i N).trans hξ)
          A Z θ disk Y q hRay hStart hDepth (hLaunch.trans hCarrier.symm)
          (by rw [hCarrier]; exact hSine) hDirection
          (by rw [hCarrier]; exact hBounds) S f (by
            intro side ι G frame bank t ht
            have hDates := A.bumpInside i hi side ht
            exact offset θ i bank hf hNorm t
              ⟨(A.ready_pos.trans (A.ready_lt_start i)).trans_le hDates.1,
                hDates.2.trans_lt (((A.stop_lt_finish i).trans A.finish_lt).trans hEarly)⟩)
      -- Keep the tensor's index fixed when changing the bank's carrier.
      let bankAt (side : Bool) (carrier : ℝ) : Prop :=
        let z := Y (date side)
        let v := q (date side)
        ∃ input : PilotGrazingReciprocalInput cutoff N δ (κ i) radius J.lo J.hi α U
          (Cgram i) (Agram i) ε z v,
          PilotGrazingInstalledBank (cost i) N C L carrier d (C*levels N i carrier) ε ξ z v
            (grazingOddAnnulus (carrier*ε^(2:ℕ)) (J.lo*α) ((J.hi+(1:ℝ))*U))
            (Z.bands i) input.tensor (E side) ∧
          (E side).coefficients = pilotGrazingFlightCoefficients S θ (E side) carrier f
      have hBanks (side : Bool) : bankAt side (K i) :=
        Eq.mp (congrArg (bankAt side) hCarrier) (banks side)
      refine ⟨row, E, hSite, ?_, ?_, hBanks⟩
      · intro β hβ
        have hMin : a ≤ localRadius i := Finset.inf'_le _ (Finset.mem_univ i)
        exact hFlight β (hβ.trans (div_le_div_of_nonneg_right hMin hNreal.le))
      · intro side j
        obtain ⟨input, bank, _⟩ := hBanks side
        let endpoint : Endpoint := (⟨θ, hθ⟩, disk, i, side)
        obtain ⟨hq, hp⟩ := hAxes endpoint input bank j
        exact ⟨mem_iUnion.mpr ⟨endpoint, hq⟩, mem_iUnion.mpr ⟨endpoint, hp⟩⟩

end QG.Scalar.Measurements.Stations
