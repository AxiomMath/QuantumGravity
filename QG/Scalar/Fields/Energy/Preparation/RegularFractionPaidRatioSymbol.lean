import QG.Scalar.Fields.Energy.Preparation.RegularFractionCompactSymbol
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInstalledRatio
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateProfile
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMultiplier
import QG.Scalar.Geometry.CalibrationNative.NativeLaunchPlacedGerms

/-! The selected-depth compact symbol with a subpower bound at each fixed order. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover
  NativeMeshInputSymbol NativeRadialRatio
open QG.Scalar.Integration (ScheduleInputs)

open private tubeRatio_subpower_const tubeRatio_subpower_max tubeRatio_subpower_mul tubeRatio_subpower_pow
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio
open private scheduledTube_ball_volume_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateProfile

private theorem probe_norm_sum_eq {m n : ℕ} {p : Fin m → Amp} {q : Fin n → Amp}
    (h : m = n) (hp : HEq p q) : (∑ i, normAmp (p i)) = ∑ i, normAmp (q i) := by
  subst n
  rw [eq_of_heq hp]

private theorem ratio_cutoff_bounds {s : Schedule} (S : ∀ j, Stage s j) {count : ℕ}
    {cut : ℝ → ℝ} {e : ℝ} (he : 0 < e) (hCut : step cut e (2 * e))
    (hCount : ∀ j, (S j).count = count) (hSame : ∀ j, (S j).cutoff = cut) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ j n, 1 ≤ n → n ≤ k → ∀ u : Fin (S j).count → ℂ,
      ‖iteratedFDeriv ℝ n (fun v : Fin (S j).count → ℂ => (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C := by
  classical
  choose K hK hBound using fun m : Fin k =>
    regularHeatScheduled_aperture_cutoff_profile (n := count) he hCut
      (m.val + 1) (Nat.le_add_left 1 m.val)
  let C := 1 + ∑ m, K m
  refine ⟨C, le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hK m), ?_⟩
  intro j n hn₁ hn u
  let m : Fin k := ⟨n - 1, by omega⟩
  have hm : m.val + 1 = n := by dsimp [m]; omega
  have h := hBound m
  rw [hm, ← hCount j, ← hSame j] at h
  exact (h u).trans ((Finset.single_le_sum (fun m _ => hK m) (Finset.mem_univ m)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- When installing the coefficient charts, choose the overlap width and
the cost before selecting the starts. The cost pays every fixed order
through the selected depth. On the finite initial exceptions to any
fixed-order quantitative estimate, compactness gives that order a finite
price. Each stage uses a single extension smooth through its selected
depth and each fixed derivative has a subpower bound. -/
theorem regularFraction_compact_symbol_of_stage_prices {J : ℝ} (pair : QG.Canonical.BH.Pair J) :
    ∃ ε : ℕ → Bool → ℝ, ∃ W : ℕ → ℝ,
      (∀ m i, 0 < ε m i ∧ ((ε m i)⁻¹) ^ (2 : ℕ) ≤ W m) ∧ (∀ m, 0 ≤ W m) ∧
      ∀ {s : Schedule} (S : ∀ j, Stage s j) {R₀ : ℝ}, 0 < R₀ →
      ∀ (U : ∀ j, Set (MeshSpace (S j).modes)) (a b X ρ H l : ℕ → ℝ),
      (subpower atTop r (fun j => ∑ i, normAmp ((S j).probe i)) 0) →
      ∀ (C M₀ : ℕ → ℕ → ℝ),
      (∀ n, subpower atTop r (C n) 0) →
      (∀ n, ∀ᶠ j in atTop, 1 ≤ C n j ∧
        ∀ k, 1 ≤ k → k ≤ n → ∀ u : Fin (S j).count → ℂ,
          ‖iteratedFDeriv ℝ k (fun v : Fin (S j).count → ℂ =>
            (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C n j) →
      (∀ j n, 0 ≤ M₀ j n) → (∀ n, subpower atTop r (fun j => M₀ j n) 0) →
      (∀ j n, n ≤ s.m j → ∀ p : Coeff (S j),
        ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier (S j)) p‖ ≤
          M₀ j n * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ)) ^ n) →
      (∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
      (∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
        (r j ^ ScheduleInputs.exponent (s.m j))) →
      (∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) →
      (∀ᶠ j in atTop, ρ j ≤ (s.band j ^ (8 : ℕ))⁻¹) →
      (∀ᶠ j in atTop, 0 ≤ H j + X j ∧ 0 < l j) →
      subpower atTop r (fun j => H j + X j) 0 → subpower atTop r (fun j => (l j)⁻¹) 0 →
      (∀ j, 0 < a j) → (∀ j, 0 < b j) →
      subpower atTop r (fun j => (a j)⁻¹) 0 → subpower atTop r (fun j => (b j)⁻¹) 0 →
      ∀ start : ℕ,
      let V j := closure (projectCoefficients (S j) ''
        {w ∈ U j | (S j).edge < probePower (S j).probe
          (amplitude (S j) (projectCoefficients (S j) w))})
      (∀ j ≥ start, (S j).valid) → (∀ j ≥ start, IsCompact (U j)) →
      (∀ j ≥ start, cthickening (4 * a j) (V j) ⊆
        ⋃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
          placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ) (X j) (ρ j)) →
      (∀ j ≥ start, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        (pair.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
          regularHeatScheduledTubeSlab pair (s.m j) γ.val.2.1 ∧
        ∀ p ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ) (X j) (ρ j),
          amplitude (S j) p ∈ (S j).tube ∧ l j ≤ aperture (S j) p ∧
          Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
            closedBall (0 : Space3) (H j + X j) ∧
          xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum (S j) p)) -
            referencePath pair γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
      ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (P : ℕ → ℕ → ℝ≥0),
        (∀ j, ContDiff ℝ (s.m j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
        (∀ j, ∀ n ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ n (B j) w‖ ≤ P j n) ∧
        (∀ n, subpower atTop r (fun j => (P j n : ℝ)) 0) ∧
        ∀ j ≥ start, ∀ w ∈ U j,
          B j w = (S j).localSymbol (amplitude (S j) (projectCoefficients (S j) w)) := by
  classical
  choose εB W₀ hεB hW₀ hBound using regularHeatScheduledTube_paid_installed_ratio pair
  have hSlab (m : ℕ) (i : Bool) : IsCompact (regularHeatScheduledTubeSlab pair m i) :=
    isCompact_Icc
  have hSlab₀ (m : ℕ) (i : Bool) : (regularHeatScheduledTubeSlab pair m i).Nonempty := by
    refine ⟨(pair.ref i).evolution.launch 8, le_rfl, le_add_of_nonneg_right ?_⟩
    positivity
  choose εQ hεQ hSmooth using fun m i =>
    continuation_compact_ratio_overlap (pair.ref i).evolution (hSlab m i) (hSlab₀ m i) m
  let ε m i := min (εQ m i) ((Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
    (fun n => εB n m i))
  let W m := (∑ n ∈ Finset.range (m + 1), W₀ n m) +
    (((ε m false)⁻¹) ^ (2 : ℕ) + ((ε m true)⁻¹) ^ (2 : ℕ))
  have hSmall m i n (hn : n ≤ m) : ε m i ≤ εB n m i :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range_succ_iff.mpr hn))
  have hPos m i : 0 < ε m i := lt_min (hεQ m i)
    ((Finset.lt_inf'_iff _).mpr fun n _ => (hεB n m i).1)
  have hSum m : 0 ≤ ∑ n ∈ Finset.range (m + 1), W₀ n m :=
    Finset.sum_nonneg fun n _ => hW₀ n m
  have hCost m n (hn : n ≤ m) : W₀ n m ≤ W m :=
    (Finset.single_le_sum (fun n _ => hW₀ n m) (Finset.mem_range_succ_iff.mpr hn)).trans
      (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hPrice m i : ((ε m i)⁻¹) ^ (2 : ℕ) ≤ W m := by
    cases i <;> dsimp [W] <;> linarith only [hSum m, sq_nonneg ((ε m false)⁻¹),
      sq_nonneg ((ε m true)⁻¹)]
  refine ⟨ε, W, fun m i => ⟨hPos m i, hPrice m i⟩, fun m => (sq_nonneg _).trans (hPrice m false), ?_⟩
  intro s S R₀ hR₀ U a b X ρ H l hProbe C M₀ hCS hCut hM₀ hM₀Slow hMGlobal hModes
    hReference hPaid hρ hMargins hRadius hFloor ha hb haSlow hbSlow start
    V hValid hU hCover hChart
  let I j (γ : regularHeatScheduledTubeActivationIndex s R₀ j) :=
    placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ) (X j) (ρ j)
  let Kchart j := cthickening (4 * a j) (V j)
  have hOpen j (γ : regularHeatScheduledTubeActivationIndex s R₀ j) : IsOpen (I j γ) := by
    apply isOpen_placedCoefficients
    exact (continuation_active_native_fourier (pair.ref γ.val.2.1).evolution
      ((pair.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2) γ.val.1 j γ.property.2.1).1
  have hRegular j (hj : start ≤ j) p (hp : p ∈ Kchart j) :
      ContDiffAt ℝ (s.m j) (ratio (S j)) p := by
    obtain ⟨γ, hpγ⟩ := mem_iUnion.mp (hCover j hj hp)
    let i := γ.val.2.1
    have hL : 0 < γ.val.1 / r j := div_pos (hR₀.trans_le γ.property.1) (by unfold r; positivity)
    have hDiff := hSmooth (s.m j) i ⟨_, (hChart j hj γ).1⟩ (S j) (hValid j hj) hL
      (hOpen j γ) (fun q hq =>
        ⟨((hChart j hj γ).2 q hq).1,
          (((hChart j hj γ).2 q hq).2.2.2).trans_le (min_le_left _ _)⟩) p hpγ
    exact hDiff.of_le (le_add_of_nonneg_right zero_le_one)
  have hCompact j (hj : start ≤ j) : IsCompact (Kchart j) := by
    have hImage := (hU j hj).image (projectCoefficients_contDiff (S j) 0).continuous
    exact (hImage.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono (fun _ hw => hw.1)) hImage.isClosed)).cthickening
  have hFinite (j n : ℕ) : ∃ D ≥ (0 : ℝ), start ≤ j → n ≤ s.m j →
      ∀ p ∈ Kchart j, ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ D := by
    by_cases h : start ≤ j ∧ n ≤ s.m j
    · have hCont : ContinuousOn (fun p => ‖iteratedFDeriv ℝ n (ratio (S j)) p‖) (Kchart j) :=
        fun p hp => ((hRegular j h.1 p hp).continuousAt_iteratedFDeriv
          (by exact_mod_cast h.2)).continuousWithinAt.norm
      obtain ⟨D, hD⟩ := ((hCompact j h.1).image_of_continuousOn hCont).bddAbove
      exact ⟨max D 0, le_max_right _ _, fun _ _ p hp =>
        (hD (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun hj hn => (h ⟨hj, hn⟩).elim⟩
  choose D₀ hD₀ hFinite using hFinite
  have hAdmit : ∀ᶠ j in atTop, ∀ γ, ∀ p ∈ I j γ, l j ≤ aperture (S j) p ∧
      Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
        closedBall (0 : Space3) (H j + X j) :=
    (eventually_ge_atTop start).mono fun j hj γ p hp =>
      ⟨((hChart j hj γ).2 p hp).2.1, ((hChart j hj γ).2 p hp).2.2.1⟩
  choose F B hFB hF hB hFourier using fun n =>
    regularHeatScheduledTube_paid_coordinate_profile pair S (n + 1) (C (n + 1))
      (hCS (n + 1)) (hCut (n + 1)) hProbe hModes hReference X ρ H l
      hρ hMargins hRadius hFloor hAdmit
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    apply tubeRatio_subpower_of_paid_le (regularHeatScheduledTube_rank_subpower s)
    filter_upwards [hModes] with j hj
    exact ⟨Nat.cast_nonneg _, by rw [hj]⟩
  let M j n := M₀ j n * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ)) ^ n
  have hM (j n : ℕ) : 0 ≤ M j n :=
    mul_nonneg (hM₀ j n) (pow_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Nat.cast_nonneg _)) _)
  have hMSlow (n : ℕ) : subpower atTop r (fun j => M j n) 0 :=
    tubeRatio_subpower_mul (hM₀Slow n) (tubeRatio_subpower_pow
      (tubeRatio_subpower_mul hProbe hRank) n)
  have hVolume := scheduledTube_ball_volume_subpower (fun j => H j + X j)
    (hMargins.mono fun _ h => h.1) hRadius
  let G n j := max (max (C n j) (l j)⁻¹) (max (volume.real (closedBall (0 : Space3) (H j + X j)))
    (max (∑ i, normAmp ((S j).probe i)) ((S j).modes.d : ℝ)))
  have hG n : subpower atTop r (G n) 0 :=
    tubeRatio_subpower_max (tubeRatio_subpower_max (hCS n) hFloor)
      (tubeRatio_subpower_max hVolume (tubeRatio_subpower_max hProbe hRank))
  have hUseFloor n : ∀ᶠ j in atTop, 0 < l j ∧ (l j)⁻¹ ≤ G n j :=
    hMargins.mono fun j h => ⟨h.2, (le_max_right _ _).trans (le_max_left _ _)⟩
  have hDepth n : ∀ᶠ j in atTop, n ≤ s.m j := by
    filter_upwards [((s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop (n : ℝ))]
      with j hj
    exact_mod_cast hj
  choose D' hSlow hLocal using fun n =>
    hBound n S hR₀ X ρ (fun j => H j + X j) l (G n) (F n) (B n) (hFB n)
  have hSlow' n : subpower atTop r (fun j => D' n j n) 0 :=
    hSlow n (hG n) (hF n) (hB n) (hUseFloor n)
      ((hPaid.and (hDepth n)).mono fun j h => (hCost (s.m j) n h.2).trans h.1) n le_rfl
  have hBudget n : ∀ᶠ j in atTop, ∀ p ∈ Kchart j, ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ max 0 (D' n j n) := by
    filter_upwards [hDepth n, eventually_ge_atTop start, hMargins, hFourier n, hCut n] with
      j hDepth hj hMargin hFourier hCut p hp
    obtain ⟨γ, hpγ⟩ := mem_iUnion.mp (hCover j hj hp)
    obtain ⟨hCoord, hJet⟩ := hFourier γ
    have hGeo := hChart j hj γ
    have h := hLocal n j (hValid j hj)
      ⟨hCut.1.trans ((le_max_left _ _).trans (le_max_left _ _)), hMargin.2, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        fun d hd₁ hd u => (hCut.2 d hd₁ hd u).trans
          ((le_max_left _ _).trans (le_max_left _ _))⟩ γ hGeo.1
      (fun q hq =>
        ⟨(hGeo.2 q hq).1, (hGeo.2 q hq).2.1, (hGeo.2 q hq).2.2.1,
          ((hGeo.2 q hq).2.2.2).trans_le (hSmall (s.m j) γ.val.2.1 n hDepth)⟩)
      ((hCoord _).of_le (by simp)) hJet
    exact (h.2.2 n le_rfl p hpγ).trans (le_max_right _ _)
  let D j n := if ∀ p ∈ Kchart j, ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ max 0 (D' n j n)
    then max 0 (D' n j n) else D₀ j n
  have hD₀' j n : 0 ≤ D j n := by
    unfold D
    split
    · exact le_max_left _ _
    · exact hD₀ j n
  have hDSlow n : subpower atTop r (fun j => D j n) 0 := by
    intro η hη
    filter_upwards [hBudget n, tubeRatio_subpower_max (tubeRatio_subpower_const 0) (hSlow' n) η hη]
      with j hGood hGrowth
    rw [show D j n = max 0 (D' n j n) from ite_eq_left hGood]
    exact hGrowth
  have hD j (hj : start ≤ j) n (hn : n ≤ s.m j) p (hp : p ∈ thickening (4 * a j) (V j)) :
      ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ D j n := by
    have hpC : p ∈ Kchart j := thickening_subset_cthickening _ _ hp
    unfold D
    split
    next h => exact h p hpC
    next _ => exact hFinite j n hj hn p hpC
  obtain ⟨Z, P, hSmoothSymbol, hSupport, hBounds, hPSlow, hAgree⟩ :=
    regularFraction_compact_symbol S start U a b s.m V (fun _ _ => rfl)
      hValid hU ha hb haSlow hbSlow hRank M D hM hD₀' hMSlow hDSlow
      (fun j hj p hp => (hRegular j hj p (thickening_subset_cthickening _ _ hp)).contDiffWithinAt)
      (fun j _ n hn p _ => hMGlobal j n hn p) hD
  refine ⟨Z, P, hSmoothSymbol, hSupport, hBounds, hPSlow, fun j hj w hw => hAgree j hj w hw ?_⟩
  intro hActive
  have hp : projectCoefficients (S j) w ∈ V j :=
    subset_closure (mem_image_of_mem _ ⟨hw, hActive⟩)
  obtain ⟨γ, hpγ⟩ := mem_iUnion.mp (hCover j hj (self_subset_cthickening (V j) hp))
  exact ((hChart j hj γ).2 _ hpγ).1


/-- The common-bank case uses cutoff and multiplier prices independent of
the selected depth. -/
theorem regularFraction_compact_symbol_of_paid_ratio {J : ℝ} (pair : QG.Canonical.BH.Pair J) :
    ∃ ε : ℕ → Bool → ℝ, ∃ W : ℕ → ℝ,
      (∀ m i, 0 < ε m i ∧ ((ε m i)⁻¹) ^ (2 : ℕ) ≤ W m) ∧ (∀ m, 0 ≤ W m) ∧
      ∀ {s : Schedule} (S : ∀ j, Stage s j) {R₀ : ℝ}, 0 < R₀ →
      ∀ (U : ∀ j, Set (MeshSpace (S j).modes)) (a b X ρ H l : ℕ → ℝ),
      ∀ {count : ℕ} (probe : Fin count → Amp) {cut : ℝ → ℝ} {e : ℝ},
      0 < e → step cut e (2 * e) →
      (∀ j, (S j).count = count) → (∀ j, (S j).cutoff = cut) →
      (∀ᶠ j in atTop, HEq (S j).probe probe) →
      (∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
      (∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
        (r j ^ ScheduleInputs.exponent (s.m j))) →
      (∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) →
      (∀ᶠ j in atTop, ρ j ≤ (s.band j ^ (8 : ℕ))⁻¹) →
      (∀ᶠ j in atTop, 0 ≤ H j + X j ∧ 0 < l j) →
      subpower atTop r (fun j => H j + X j) 0 → subpower atTop r (fun j => (l j)⁻¹) 0 →
      (∀ j, 0 < a j) → (∀ j, 0 < b j) →
      subpower atTop r (fun j => (a j)⁻¹) 0 → subpower atTop r (fun j => (b j)⁻¹) 0 →
      ∀ start : ℕ,
      let V j := closure (projectCoefficients (S j) ''
        {w ∈ U j | (S j).edge < probePower (S j).probe
          (amplitude (S j) (projectCoefficients (S j) w))})
      (∀ j ≥ start, (S j).valid) → (∀ j ≥ start, IsCompact (U j)) →
      (∀ j ≥ start, cthickening (4 * a j) (V j) ⊆
        ⋃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
          placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ) (X j) (ρ j)) →
      (∀ j ≥ start, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        (pair.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
          regularHeatScheduledTubeSlab pair (s.m j) γ.val.2.1 ∧
        ∀ p ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ) (X j) (ρ j),
          amplitude (S j) p ∈ (S j).tube ∧ l j ≤ aperture (S j) p ∧
          Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
            closedBall (0 : Space3) (H j + X j) ∧
          xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum (S j) p)) -
            referencePath pair γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
      ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (P : ℕ → ℕ → ℝ≥0),
        (∀ j, ContDiff ℝ (s.m j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
        (∀ j, ∀ n ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ n (B j) w‖ ≤ P j n) ∧
        (∀ n, subpower atTop r (fun j => (P j n : ℝ)) 0) ∧
        ∀ j ≥ start, ∀ w ∈ U j,
          B j w = (S j).localSymbol (amplitude (S j) (projectCoefficients (S j) w)) := by
  classical
  obtain ⟨ε, W, hε, hW, hSymbol⟩ := regularFraction_compact_symbol_of_stage_prices pair
  refine ⟨ε, W, hε, hW, ?_⟩
  intro s S R₀ hR₀ U a b X ρ H l count probe cut e he hCut hCount hSame hProbes
  have hProbe : subpower atTop r (fun j => ∑ i, normAmp ((S j).probe i)) 0 := by
    apply tubeRatio_subpower_of_paid_le (tubeRatio_subpower_const (∑ i, normAmp (probe i)))
    filter_upwards [hProbes] with j hP
    exact ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, (probe_norm_sum_eq (hCount j) hP).le⟩
  choose C hC hBounds using ratio_cutoff_bounds S he hCut hCount hSame
  obtain ⟨M, hM, hGlobal⟩ :=
    regularHeatScheduledTube_multiplier_fixed_cutoff S hCount (fun j => (hSame j).trans (hSame 0).symm)
  exact hSymbol S hR₀ U a b X ρ H l hProbe (fun n _ => C n) (fun _ n => M n)
    (fun _ => tubeRatio_subpower_const _) (fun n => .of_forall fun j => ⟨hC n, hBounds n j⟩)
    (fun _ => hM) (fun _ => tubeRatio_subpower_const _) (fun j n _ => hGlobal j n)

end QG.Scalar.Fields
