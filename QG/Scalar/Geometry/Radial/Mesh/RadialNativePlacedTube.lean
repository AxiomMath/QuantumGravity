import QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
import QG.Scalar.Geometry.Radial.Mesh.RadialStageActualProbe

/-! Fixed-stage translated tube estimates for the actual native ratio interval. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open Dirichlet (x_sub)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

open private amplitude_translated scalar_L2_eq_dist scalar_L2_triangle
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private reference_dilation_pos reference_dilation_valid
  from QG.Scalar.Geometry.Radial.Mesh.RadialStageActualProbe
open private native_dilation_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

private theorem scalar_compact_finite_neighbourhoods {ι : Type*} [TopologicalSpace ι]
    [CompactSpace ι] [Nonempty ι] {F : ι → RealFrameAmbient} (hc : Continuous F)
    (D : ι → ℝ) (hD : ∀ i, 0 < D i) :
    ∃ d > (0 : ℝ), ∃ U : Finset ι, ∀ t, ∃ u ∈ U, d ≤ D u / 2 ∧ dist (F t) (F u) < D u / 2 := by
  let V (u : ι) := ball (F u) (D u / 2)
  obtain ⟨U, hU⟩ := (isCompact_range hc).elim_finite_subcover V (fun _ => isOpen_ball) (by
    rintro _ ⟨u, rfl⟩
    exact mem_iUnion.mpr ⟨u, mem_ball_self (half_pos (hD u))⟩)
  have hUn : U.Nonempty := by
    obtain ⟨t⟩ := ‹Nonempty ι›
    obtain ⟨u, hu, _⟩ := mem_iUnion₂.mp (hU (mem_range_self t))
    exact ⟨u, hu⟩
  let d := U.inf' hUn (fun u => D u / 2)
  refine ⟨d, (Finset.lt_inf'_iff _).2 (fun u _ => half_pos (hD u)), U, fun t => ?_⟩
  obtain ⟨u, hu, hnear⟩ := mem_iUnion₂.mp (hU (mem_range_self t))
  exact ⟨u, hu, Finset.inf'_le (fun v => D v / 2) hu, hnear⟩

private theorem translate_zero_amp (w : Amp) : DS.translate 0 w = w := by
  funext k i
  simp [DS.translate, cis]

private theorem xNorm_sub_symm {u v : Amp} {m : ℕ} (hu : X m u) (hv : X m v) :
    xNorm m (u - v) = xNorm m (v - u) := by
  have he : xWeight m (u - v) = -xWeight m (v - u) := by
    funext k i
    simp only [xWeight, weightedAmp, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_sub]
    abel
  have huv : Amplitude (xWeight m (u - v)) := x_sub hu hv
  have hvu : Amplitude (xWeight m (v - u)) := x_sub hv hu
  rw [xNorm, xNorm, ← ampLp_norm huv, ← ampLp_norm hvu, he, ampLp_neg hvu, norm_neg]

private theorem stage_radialData_uniform_near_compact_placed {s : Schedule} {j : ℕ}
    (S : Stage s j) (m : ℕ) {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    (f : ι → Amp) (hf : ∀ t, Amplitude (f t)) (hr : ∀ t, radialScalar (f t))
    (hc : Continuous (fun t => ampLp (scalar (f t))))
    (hhit : ∀ t, 0 < weight S.probe S.cutoff (f t) 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ t (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (f t) k sc) 2 volume < d →
      xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData (f t))) < ε := by
  classical
  choose D hD hNear using fun u =>
    stage_radialData_xNorm_small_near_placed_translate S m (hf u) (hr u) 0 (hhit u) (ε / 2) (half_pos hε)
  obtain ⟨d, hd, U, hU⟩ := scalar_compact_finite_neighbourhoods hc D hD
  refine ⟨d, hd, fun t z a hz hzt => ?_⟩
  obtain ⟨u, _, hdu, htu⟩ := hU t
  rw [scalar_L2_eq_dist (hf t) (hf u)] at htu
  have ha : lpNorm (fun k => DS.translate a (f t) k sc - DS.translate a (f u) k sc) 2 volume < D u / 2 := by
    rwa [scalar_L2_distance_translate (hf t) (hf u)]
  have hzu := (scalar_L2_triangle hz (amplitude_translated (hf t) a)
    (amplitude_translated (hf u) a)).trans_lt (add_lt_add (hzt.trans_le hdu) ha)
  have h1 := hNear u z a hz (hzu.trans_eq (add_halves (D u)))
  have h2 := hNear u (f t) 0 (hf t) (by rw [translate_zero_amp]; exact htu.trans (half_lt_self (hD u)))
  let q (v : Amp) := toEnergy units (S.radialData v)
  have hs (v : Amp) (hv : Amplitude v) : X m (q v) := stage_radialData_smoothEnergy S hv m
  change xNorm m (q z - q (f u)) < ε / 2 at h1
  change xNorm m (q (f t) - q (f u)) < ε / 2 at h2
  rw [xNorm_sub_symm (hs _ (hf t)) (hs _ (hf u))] at h2
  change xNorm m (q z - q (f t)) < ε
  rw [show q z - q (f t) = (q z - q (f u)) + (q (f u) - q (f t)) by abel]
  exact (xNorm_add_le (x_sub (hs _ hz) (hs _ (hf u))) (x_sub (hs _ (hf u)) (hs _ (hf t)))).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves ε))

private theorem stage_active_projected_bounded_near_compact {s : Schedule} {j : ℕ}
    (S : Stage s j) {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    (f : ι → Amp) (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (scalar (f t)))) :
    ∃ d > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ t (z : Amp), Amplitude z →
      lpNorm (fun k => z k sc - f t k sc) 2 volume < d →
      ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) → y ∈ closedBall (0 : Space3) H := by
  classical
  choose D hD R hR using fun t => stage_active_projected_bounded_near S (hf t)
  obtain ⟨d, hd, U, hU⟩ := scalar_compact_finite_neighbourhoods hc D hD
  let H := ∑ u ∈ U, max (R u) 0
  have hH : 0 ≤ H := Finset.sum_nonneg fun t _ => le_max_right _ _
  refine ⟨d, hd, H, hH, fun t z hz hzt y hy => ?_⟩
  obtain ⟨u, hu, hdu, htu⟩ := hU t
  rw [scalar_L2_eq_dist (hf t) (hf u)] at htu
  have hzu := (scalar_L2_triangle hz (hf t) (hf u)).trans_lt
    ((add_lt_add (hzt.trans_le hdu) htu).trans_eq (add_halves (D u)))
  have hRu : R u ≤ H := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun v => max (R v) 0) (fun t _ => le_max_right _ _) hu)
  exact closedBall_subset_closedBall hRu (hR u z hz hzu y hy)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem active_at_ratio (L : Icc (1 / 4 : ℝ) 4) (j : ℕ) : active ((L : ℝ) * r j) j := by
  have hp : 0 ≤ r j := by unfold r; positivity
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right L.property.2 hp],
    by nlinarith [mul_le_mul_of_nonneg_right L.property.1 hp]⟩

/-- All native dilation ratios at a fixed continuation date have the same
weighted Fourier envelope as the active staged references. -/
private theorem continuation_native_dilation_fourier (A : Continuation g J) (t : ℝ)
    (L : Icc (1 / 4 : ℝ) 4) (j : ℕ) :
    let y := toEnergy units (scalar ((L : ℝ) • dilate L (toAmp units (A.y t))))
    SmoothEnergy y ∧ ∀ m, xNorm m y ≤ 2 * 4 ^ m * xNorm m (A.y t) := by
  have hn : r j ≠ 0 := by unfold r; positivity
  have he : ((L : ℝ) * r j) / r j = L := mul_div_cancel_right₀ _ hn
  have h := (continuation_active_native_fourier A t ((L : ℝ) * r j) j (active_at_ratio L j)).2
  simpa only [native, he] using h

/-- One scalar Fourier L² width controls the order-`m` distance of the
actual recentered radial datum to its corresponding native dilation.
The fixed-stage width is uniform over the entire ratio interval and over
all physical translations. The reference consumes the stated band budget. -/
theorem continuation_native_radialData_overlap (A : Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j) (m : ℕ)
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t))))
    {d : ℝ} (hBand : 2 / s.band j * (2 * 4 ^ (m + 1) * xNorm (m + 1) (A.y t)) < d) :
    ∃ ρ > (0 : ℝ), ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ →
      let y := toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))
      SmoothEnergy (toEnergy units (S.radialData z)) ∧
      xNorm m (toEnergy units (S.radialData z) - y) < d := by
  classical
  obtain ⟨w, hw, _, hr, _, he⟩ := continuation_scalar_fourier_representative A t
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty I := ⟨⟨1, by norm_num [I]⟩⟩
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  let F (L : I) : Amp := (L : ℝ) • dilate L (toAmp units (A.y t))
  let E := 2 / s.band j * (2 * 4 ^ (m + 1) * xNorm (m + 1) (A.y t))
  have hf (L : I) : Amplitude (f L) := reference_dilation_valid hw L
  have hrad (L : I) : radialScalar (f L) := by
    intro k l hkl
    have h := hr ((L : ℝ) • k) ((L : ℝ) • l) (by rw [norm_smul, norm_smul, hkl])
    simp only [f, dilate, Pi.smul_apply, h]
  have hAE (L : I) : (fun k => f L k sc) =ᵐ[volume] (fun k => F L k sc) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (reference_dilation_pos L).ne').ae he] with k hk
    change w ((L : ℝ) • k) sc = toAmp units (A.y t) ((L : ℝ) • k) sc at hk
    simp only [f, F, dilate, Pi.smul_apply, hk]
  have hscalar (L : I) : scalar (f L) =ᵐ[volume] scalar (F L) := by
    filter_upwards [hAE L] with k hk
    funext i
    cases i <;> simp [scalar, hk]
  have henergy (L : I) : toEnergy units (scalar (f L)) =ᵐ[volume] toEnergy units (scalar (F L)) := by
    filter_upwards [hscalar L] with k hk
    simp only [toEnergy, weightedAmp, hk]
  have hhit (L : I) : 0 < weight S.probe S.cutoff (f L) 0 := by
    have heq : probePower S.probe (f L) = probePower S.probe (F L) := by
      unfold probePower
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [realFrame_pair_congr (EventuallyEq.rfl (f := S.probe i)) (hscalar L)]
    have hplateau : 2 * S.edge ≤ probePower S.probe (f L) := by
      rw [heq]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) S.edgePositive.le).trans
        (hpower L L.property)
    rw [stage_weight_one_at_placed_origin S hplateau]
    exact zero_lt_one
  obtain ⟨ρ, hρ, hnear⟩ := stage_radialData_uniform_near_compact_placed S m f hf hrad
    (native_dilation_continuous hw) hhit (d - E) (sub_pos.mpr hBand)
  refine ⟨ρ, hρ, fun L hL z a hz hd => ?_⟩
  let u : I := ⟨L, hL⟩
  let v := toEnergy units (scalar (f u))
  let y := toEnergy units (scalar (F u))
  let q := toEnergy units (S.radialData z)
  let q₀ := toEnergy units (S.radialData (f u))
  have hdiff : (fun k => z k sc - DS.translate a (f u) k sc) =ᵐ[volume]
      (fun k => z k sc - DS.translate a (F u) k sc) := by
    filter_upwards [hAE u] with k hk
    simp only [DS.translate, Pi.smul_apply, hk]
  have hd' : lpNorm (fun k => z k sc - DS.translate a (f u) k sc) 2 volume < ρ := by
    rw [show lpNorm (fun k => z k sc - DS.translate a (f u) k sc) 2 volume =
      lpNorm (fun k => z k sc - DS.translate a (F u) k sc) 2 volume from
      congrArg ENNReal.toReal (eLpNorm_congr_ae hdiff)]
    exact hd
  have hy := continuation_native_dilation_fourier A t u j
  have hv : X (m + 1) v := by
    exact (amplitude_congr (xWeight_congr (henergy u))).mpr (hy.1 (m + 1))
  obtain ⟨hT, ht⟩ := stage_radialData_xNorm_error S (hrad u) hv
  have hpos : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hTaper : xNorm m (q₀ - v) ≤ E := by
    change xNorm m (q₀ - v) ≤ 2 / s.band j * xNorm (m + 1) v at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [xNorm_eq_of_ae (m + 1) (henergy u)]
    exact hy.2 _
  have hSmooth := stage_radialData_smoothEnergy S hz
  refine ⟨hSmooth, ?_⟩
  change xNorm m (q - y) < d
  have hq : q - v =ᵐ[volume] q - y := (EventuallyEq.rfl (f := q)).sub (henergy u)
  rw [← xNorm_eq_of_ae m hq, show q - v = (q - q₀) + (q₀ - v) by abel]
  have hz0 := x_sub (hSmooth m) (stage_radialData_smoothEnergy S (hf u) m)
  have hPert := hnear u z a hz hd'
  exact (xNorm_add_le hz0 hT).trans_lt ((add_lt_add_of_lt_of_le hPert hTaper).trans_eq (sub_add_cancel d E))

/-- Admissible amplitudes within a scalar Fourier L² radius of a placed
native reference over the full ratio interval at one selected date. -/
def nativePlacedScalarTube (A : Continuation g J) (t H ρ : ℝ) : Set Amp :=
  {z | Amplitude z ∧ ∃ L ∈ Icc (1 / 4 : ℝ) 4, ∃ a ∈ closedBall (0 : Space3) H,
    lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ}

/-- At a fixed stage the actual native family admits a common placed tube.
Each member has probe margins and prescribed radial-data overlap with its
own dilation. Active projected translates of half-width inputs belong
to the full tube whenever the mesh error on the chosen reference ball is
at most half the width. The same membership gives `Stage.onTube` under
stage validity and continuity of the actual projected symbol. -/
theorem continuation_native_placed_tube (A : Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j) (m : ℕ) (H₀ : ℝ)
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t))))
    {d : ℝ} (hBand : 2 / s.band j * (2 * 4 ^ (m + 1) * xNorm (m + 1) (A.y t)) < d) :
    ∃ H ≥ max H₀ 0, ∃ ρ > (0 : ℝ),
      let T := { S with tube := nativePlacedScalarTube A t H ρ }
      (∃ lower > (0 : ℝ), ∃ B > (0 : ℝ), ∀ z ∈ T.tube,
        Function.support (weight T.probe T.cutoff z) ⊆ closedBall (0 : Space3) B ∧
        Integrable (weight T.probe T.cutoff z) ∧
        Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
        lower ≤ normalization T.probe T.cutoff z ∧
        SmoothEnergy (toEnergy units (T.radialData z)) ∧
        ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ a ∈ closedBall (0 : Space3) H,
          lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc)
            2 volume < ρ →
          xNorm m (toEnergy units (T.radialData z) -
            toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) < d) ∧
      ((∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ a ∈ closedBall (0 : Space3) H,
          let w := DS.translate a (L • dilate L (toAmp units (A.y t)))
          lpNorm (fun k => S.project w k sc - w k sc) 2 volume ≤ ρ / 2) →
        ∀ z ∈ nativePlacedScalarTube A t H (ρ / 2),
          z ∈ T.tube ∧
          (∀ y, T.edge < probePower T.probe (T.project (DS.translate y z)) →
            T.project (DS.translate y z) ∈ T.tube) ∧
          (T.valid → Continuous (fun y => T.localSymbol (T.project (DS.translate y z))) → T.onTube z)) := by
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty I := ⟨⟨1, by norm_num [I]⟩⟩
  let w := toAmp units (A.y t)
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  have hw := (continuation_scalar_reference_fourier A t).1
  have hf (L : I) : Amplitude (f L) := reference_dilation_valid hw L
  have hfc : Continuous (fun L : I => ampLp (scalar (f L))) := native_dilation_continuous (w := w) hw
  obtain ⟨ρ₁, hρ₁, H₁, _, hActive⟩ := stage_active_projected_bounded_near_compact S f hf hfc
  let H := max (max H₀ 0) H₁
  obtain ⟨ρ₂, hρ₂, lower, hl, B, hB, hMargins⟩ := continuation_stage_probe_margins A t S H hpower
  obtain ⟨ρ₃, hρ₃, hOverlap⟩ := continuation_native_radialData_overlap A t S m hpower hBand
  let ρ := min (min ρ₁ ρ₂) ρ₃
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) hρ₃
  have hle₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : ρ ≤ ρ₃ := min_le_right _ _
  let T : Stage s j := { S with tube := nativePlacedScalarTube A t H ρ }
  refine ⟨H, le_max_left _ _, ρ, hρ, ?_, ?_⟩
  · refine ⟨lower, hl, B, hB, fun z hz => ?_⟩
    change z ∈ nativePlacedScalarTube A t H ρ at hz
    obtain ⟨hz, L, hL, a, ha, hza⟩ := hz
    obtain ⟨hSupport, hInt, hMoment, hNorm⟩ := hMargins z hz ⟨L, hL, a, ha, hza.trans_le hle₂⟩
    refine ⟨hSupport, hInt, hMoment, hNorm, stage_radialData_smoothEnergy T hz, ?_⟩
    intro L hL a _ hdist
    exact (hOverlap L hL z a hz (hdist.trans_le hle₃)).2
  · intro hMesh z hz
    obtain ⟨hz, L, hL, a, ha, hza⟩ := hz
    let u : I := ⟨L, hL⟩
    have hIn : z ∈ T.tube := ⟨hz, L, hL, a, ha, hza.trans (half_lt_self hρ)⟩
    have hProj : ∀ y, T.edge < probePower T.probe (T.project (DS.translate y z)) →
        T.project (DS.translate y z) ∈ T.tube := by
      intro y hy
      let z₀ := DS.translate (-a) z
      have hz₀ : Amplitude z₀ := amplitude_translated hz (-a)
      have he : DS.translate (-a) (DS.translate a (f u)) = f u := by
        rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp]
      have hDist : lpNorm (fun k => z₀ k sc - f u k sc) 2 volume < ρ₁ := by
        rw [← he, scalar_L2_distance_translate hz (amplitude_translated (hf u) a)]
        exact hza.trans ((half_lt_self hρ).trans_le hle₁)
      have hShift : DS.translate (y + a) z₀ = DS.translate y z := by
        rw [show z₀ = DS.translate (-a) z from rfl, QG.Canonical.BH.FractionSymbol.translate_add,
          add_assoc, add_neg_cancel, add_zero]
      have hy' : S.edge < probePower S.probe (S.project (DS.translate (y + a) z₀)) := by
        rw [hShift]
        exact hy
      have hb : y + a ∈ closedBall (0 : Space3) H :=
        closedBall_subset_closedBall (le_max_right _ _) (hActive u z₀ hz₀ hDist (y + a) hy')
      have hError := stage_project_translation_error S hz (amplitude_translated (hf u) a) y
      rw [QG.Canonical.BH.FractionSymbol.translate_add] at hError
      have hClose := hError.trans_lt ((add_lt_add_of_lt_of_le hza (hMesh L hL (y + a) hb)).trans_eq
        (add_halves ρ))
      exact ⟨stage_project_amplitude S _, L, hL, y + a, hb, hClose⟩
    exact ⟨hIn, hProj, fun hValid hCont =>
      stage_onTube_of_continuous_active_projected T hz hValid hIn hProj hCont⟩

end QG.Scalar.Geometry
