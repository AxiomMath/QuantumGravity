import QG.Scalar.Geometry.Radial.Evolution.RadialBandPairingAtSix
import QG.Scalar.Geometry.Radial.Evolution.RadialBandReading
import QG.Scalar.Geometry.Radial.Evolution.RadialBandUncutComparison
import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedForcedEnergyAtOrder
import QG.Scalar.Geometry.Flow.TangentLaws
import QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit

/-! Passage of the selected two-ended band pairing to the uncut paths. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open private band_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialBandUncutComparison
open private smoothEnergy_congr from QG.Scalar.Geometry.Flow.FlowSelection
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification
open private radial_toAmp_toEnergy radial_toEnergy_toAmp from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected physical energy estimate supplies one pair of constants
for all positive radial band radii and additive forces on the signed slab. -/
theorem radial_band_forced_stability_at_six
    (A : Canonical.BH.Continuation g J) (t : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (L : ℝ → Amp → Amp)
    (hL : ∀ s ∈ Icc (-T) T, ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ RadialAffinePhaseRate A (t+s) y (coordinates 6 (L s y))) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ (w : ℝ → Amp) (E : ℝ → Phase) (M : ℝ), 0 ≤ M →
        (∀ s ∈ Icc (-T) T, SmoothEnergy (w s)) →
        (∀ s ∈ Icc (-T) T,
          let χ := radialBandTaper a b
          HasDerivAt (fun r => coordinates 6 (w r))
            (coordinates 6 (weightedAmp (L s (weightedAmp (w s) χ)) χ) + E s) s) →
        (∀ s ∈ Icc (-T) T, ‖E s‖ ≤ M) →
        ∀ s ∈ Icc (-T) T, xNorm 6 (w s)^2 ≤ C₀ * xNorm 6 (w 0)^2 + C₁ * M^2 := by
  obtain ⟨C,hC,hSymbol⟩ := radialBandTaper_difference_weighted
  obtain ⟨C₀,hC₀,C₁,hC₁,hBound⟩ := radial_tapered_forced_energy_at_order A t (le_refl 6) hT hC.le
  refine ⟨C₀,hC₀,C₁,hC₁,fun a b ha hb w E M hM hw hEq hForce s hs => ?_⟩
  let χ := radialBandTaper a b
  let wAmp (r : ℝ) := toAmp units (w r)
  let v (r : ℝ) := L r (weightedAmp (w r) χ)
  have he (r : ℝ) : toEnergy units (wAmp r) =ᵐ[volume] w r := radial_toEnergy_toAmp _
  have hχM : Measurable χ := (radialBandTaper_smooth a b).continuous.measurable
  have hEven (k : Space3) : χ (-k) = χ k := by simp [χ, radialBandTaper, radialUpperTaper]
  have hCoords : (fun r => coordinates 6 (toEnergy units (wAmp r))) =
      fun r => coordinates 6 (w r) :=
    funext fun r => tangent_coordinates_congr 6 (he r)
  have h := hBound χ hχM (radialBandTaper_mem a b) hEven (hSymbol a b ha hb)
    wAmp v E hM (fun r hr => ?_) s hs
  · simpa only [xNorm_eq_of_ae 6 (he s), xNorm_eq_of_ae 6 (he 0)] using h
  · have hY := band_smooth a b (hw r hr)
    obtain ⟨hv, hRate⟩ := hL r hr _ hY
    have hTaper : weightedAmp (w r) χ =ᵐ[volume] weightedAmp (toEnergy units (wAmp r)) χ :=
      (he r).symm.mono (fun k hk => by simp only [weightedAmp, hk])
    refine ⟨(smoothEnergy_congr (he r)).mpr (hw r hr), hv,
      radial_affine_phase_rate_congr hY ((smoothEnergy_congr hTaper).mp hY) hTaper hRate,
      ?_, hForce r hr⟩
    rw [hCoords]
    exact hEq r hr

private theorem coordinates_zero_of_order_six_limit {v : ℕ → Amp} {u : Amp}
    (hv : ∀ n, X 6 (v n)) (hu : X 6 u)
    (hConverge : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, xNorm 6 (v n - u) < ε) :
    Tendsto (fun n => coordinates 0 (v n)) atTop (𝓝 (coordinates 0 u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hConverge ε hε] with n hn
  have hDown := lower_X (show 0 ≤ (6 : ℕ) by omega) (x_sub (hv n) hu)
  rw [dist_eq_norm, ← coordinates_sub
    (lower_X (Nat.zero_le 6) (hv n)).1 (lower_X (Nat.zero_le 6) hu).1]
  exact ((coordinates_norm_le_xNorm hDown.1).trans hDown.2).trans_lt hn

/-- The same band paths that conserve the signed endpoint pairing
converge to the fixed uncut paths, with the second entrance centered at
the opposite date. Both fixed entrances are ordinary annular amplitudes. -/
theorem radial_uncut_endpoint_pairing_at_six
    (A : Canonical.BH.Continuation g J) (t : ℝ) {d H C : ℝ}
    (hd : 0 ≤ d) (hdH : d < H) (hC : 0 ≤ C)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hInner : Tendsto a atTop (𝓝 0)) (hOuter : Tendsto b atTop atTop)
    {L : ℝ → Amp → Amp} (Hessian : ℕ → ℝ → Amp → Amp)
    (B : ℝ → Phase →L[ℝ] Phase)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-d-1) (2*d+1)))
    (hB : ∀ s ∈ Icc (-d-1) (2*d+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-d-1) (2*d+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 7 y) = coordinates 6 (L s y) ∧
      RadialAffinePhaseRate A (t+s) y (coordinates 6 (L s y)))
    (hH : ∀ n s, s ∈ Icc 0 d → ∀ z, X 0 z →
      let χ := radialBandTaper (a n) (b n)
      weightedAmp (L s (weightedAmp z χ)) χ =ᵐ[volume] radialBandRate χ (Hessian n s) z)
    (hSym : ∀ n s, s ∈ Icc 0 d → ∀ z w, X 0 z → X 0 w →
      let χ := radialBandTaper (a n) (b n)
      (pairAmp (Hessian n s (weightedAmp z χ)) (weightedAmp w χ)).re =
        (pairAmp (Hessian n s (weightedAmp w χ)) (weightedAmp z χ)).re)
    {f b₀ : Amp} (hf : Annular f) (hb₀ : Annular b₀)
    (u v : ℝ → Amp) (hu₀ : u 0 =ᵐ[volume] toEnergy units f)
    (hv₀ : v 0 =ᵐ[volume] toEnergy units b₀)
    (hu : ∀ s ∈ Icc (-H) H, SmoothEnergy (u s))
    (hv : ∀ s ∈ Icc (-H) H, SmoothEnergy (v s))
    (huDeriv : ∀ s ∈ Icc (-d) d, ∀ m,
      HasDerivAt (fun r => coordinates m (u r)) (coordinates m (L s (u s))) s)
    (hvDeriv : ∀ s ∈ Icc (-d) d, ∀ m,
      HasDerivAt (fun r => coordinates m (v r)) (coordinates m (L (s+d) (v s))) s) :
    (pairAmp (toAmp units (u d)) b₀).im = (pairAmp f (toAmp units (v (-d)))).im := by
  let S := Icc (-d) d
  let χ (n : ℕ) := radialBandTaper (a n) (b n)
  have hWide : S ⊆ Icc (-d-1) (2*d+1) := Icc_subset_Icc (by linarith) (by linarith)
  have hShift (s : ℝ) (hs : s ∈ S) : s+d ∈ Icc (-d-1) (2*d+1) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hBig : S ⊆ Icc (-H) H := Icc_subset_Icc (by linarith) hdH.le
  have hRight : d ∈ S := ⟨by linarith, le_rfl⟩
  have hLeft : -d ∈ S := ⟨le_rfl, by linarith⟩
  have hPairPaths (n : ℕ) := radial_band_paths_between_endpoints_at_six units (H := Hessian n) B hd hC hBc hB
    (fun s hs z hz => ⟨(hL s hs z hz).1, (hL s hs z hz).2.1⟩)
    (ha n) (hb n) (annular_toEnergy_smooth hf 0) (annular_toEnergy_smooth hb₀ 0)
    (hH n) (hSym n)
  choose fBand gBand hfBand hgBand hSmooth hSigned hPair using hPairPaths
  obtain ⟨C₀,hC₀,C₁,hC₁,hStable⟩ := radial_band_forced_stability_at_six A t hd L
    (fun s hs z hz => ⟨(hL s (hWide hs) z hz).1, (hL s (hWide hs) z hz).2.2⟩)
  obtain ⟨D₀,hD₀,D₁,hD₁,hStableShift⟩ := radial_band_forced_stability_at_six A (t+d) hd
    (fun s => L (s+d)) (fun s hs z hz => by
      obtain ⟨hSm,_,hRate⟩ := hL (s+d) (hShift s hs) z hz
      exact ⟨hSm, by simpa only [add_assoc, add_comm d s] using hRate⟩)
  have hForward := radial_band_paths_converge_to_uncut_at_six ha hb hInner hOuter
    B hd hdH hC hC₀ hC₁ (fun s hs => hB s (hWide hs)) (fun p => (hBc p).mono hWide)
    (fun s hs z hz => ⟨(hL s (hWide hs) z hz).1, (hL s (hWide hs) z hz).2.1⟩)
    u fBand hu (fun n s => (hSmooth n s).1) huDeriv
    (fun n s hs => (hSigned n s hs 6).1)
    (fun n => (hfBand n).trans (hu₀.symm.mono (fun k hk => by simp only [weightedAmp, hk])))
    (fun n => hStable (a n) (b n) (ha n) (hb n))
  have hShiftStart (n : ℕ) : gBand n (0+d) =ᵐ[volume] weightedAmp (v 0) (χ n) := by
    rw [zero_add]
    exact (hgBand n).trans (hv₀.symm.mono (fun k hk => by simp only [weightedAmp, hk, χ]))
  have hBackward := radial_band_paths_converge_to_uncut_at_six ha hb hInner hOuter
    (fun s => B (s+d)) hd hdH hC hD₀ hD₁
    (fun s hs => hB (s+d) (hShift s hs))
    (fun p => (hBc p).comp (continuous_id.add continuous_const).continuousOn hShift)
    (fun s hs z hz => ⟨(hL (s+d) (hShift s hs) z hz).1, (hL (s+d) (hShift s hs) z hz).2.1⟩)
    v (fun n s => gBand n (s+d)) hv (fun n s => (hSmooth n (s+d)).2) hvDeriv
    (fun n s hs => (hSigned n s hs 6).2) hShiftStart
    (fun n => hStableShift (a n) (b n) (ha n) (hb n))
  have hULimit := coordinates_zero_of_order_six_limit
    (fun n => (hSmooth n d).1 6) (hu d (hBig hRight) 6)
    (fun ε hε => (hForward ε hε).mono (fun _ hn => hn d hRight))
  have hVLimit := coordinates_zero_of_order_six_limit
    (fun n => (hSmooth n 0).2 6) (hv (-d) (hBig hLeft) 6)
    (fun ε hε => (hBackward ε hε).mono (fun _ hn => by simpa using hn (-d) hLeft))
  have hPair' : ∀ᶠ n in atTop,
      (pairAmp (toAmp units (weightedAmp (fBand n d) (χ n))) b₀).im =
        (pairAmp f (toAmp units (weightedAmp (gBand n 0) (χ n)))).im := by
    refine .of_forall fun n => ?_
    have hn := hPair n
    rw [QG.Boson.realFrame_pair_congr EventuallyEq.rfl (radial_toAmp_toEnergy b₀),
      QG.Boson.realFrame_pair_congr (radial_toAmp_toEnergy f) EventuallyEq.rfl] at hn
    exact hn
  exact radial_band_endpoint_pairing_of_energy_limits units
    (fun n => (hSmooth n d).1 0) (fun n => (hSmooth n 0).2 0)
    (hu d (hBig hRight) 0) (hv (-d) (hBig hLeft) 0)
    hf hb₀ hULimit hVLimit
    (radial_band_taper_eventually_fixes_annular ha hb hInner hOuter hf)
    (radial_band_taper_eventually_fixes_annular ha hb hInner hOuter hb₀) hPair'

/-- The literal entrance-velocity readings identify the Hessian separately
on each Fourier band, giving the signed pairing of the fixed uncut paths. -/
theorem radial_uncut_endpoint_pairing_of_entrance_readings
    (A : Canonical.BH.Continuation g J) (t : ℝ) {d H C : ℝ}
    (hd : 0 ≤ d) (hdH : d < H) (hC : 0 ≤ C)
    {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-d-1) (2*d+1)))
    (hB : ∀ s ∈ Icc (-d-1) (2*d+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-d-1) (2*d+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 7 y) = coordinates 6 (L s y) ∧
      RadialAffinePhaseRate A (t+s) y (coordinates 6 (L s y)))
    (hRead : ∀ s ∈ Icc 0 d, ∀ y, SmoothEnergy y → ∀ c : Label,
      HasDerivAt (fun z : ℝ => deriv (fun r : ℝ =>
        ell units (amplitude 1 c) (A.flow (t+s) r (A.y (t+s) + z • y))) (t+s))
        (ell units (amplitude 1 c) (L s y)) 0)
    {f b₀ : Amp} (hf : Annular f) (hb₀ : Annular b₀)
    (u v : ℝ → Amp) (hu₀ : u 0 =ᵐ[volume] toEnergy units f)
    (hv₀ : v 0 =ᵐ[volume] toEnergy units b₀)
    (hu : ∀ s ∈ Icc (-H) H, SmoothEnergy (u s))
    (hv : ∀ s ∈ Icc (-H) H, SmoothEnergy (v s))
    (huDeriv : ∀ s ∈ Icc (-d) d, ∀ m,
      HasDerivAt (fun r => coordinates m (u r)) (coordinates m (L s (u s))) s)
    (hvDeriv : ∀ s ∈ Icc (-d) d, ∀ m,
      HasDerivAt (fun r => coordinates m (v r)) (coordinates m (L (s+d) (v s))) s) :
    (pairAmp (toAmp units (u d)) b₀).im = (pairAmp f (toAmp units (v (-d)))).im := by
  let b (n : ℕ) : ℝ := (n : ℝ)+1
  let a (n : ℕ) : ℝ := (b n)⁻¹
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (hb n)
  have hOuter : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hInner : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hOuter
  have hDom : Icc 0 d ⊆ Icc (-d-1) (2*d+1) := Icc_subset_Icc (by linarith) (by linarith)
  have hSelected (n : ℕ) (s : Icc (0 : ℝ) d) :=
    radial_selected_band_velocity A (t+s) (L s)
      (fun y hy => ⟨(hL s (hDom s.2) y hy).1, hRead s s.2 y hy⟩) (ha n) (hb n)
  choose F hSym hRate using hSelected
  let Hessian (n : ℕ) (s : ℝ) : Amp → Amp :=
    if hs : s ∈ Icc 0 d then F n ⟨s,hs⟩ else 0
  refine radial_uncut_endpoint_pairing_at_six A t hd hdH hC ha hb hInner hOuter Hessian B hBc hB hL
    (fun n s hs z hz => ?_) (fun n s hs z w hz hw => ?_)
    hf hb₀ u v hu₀ hv₀ hu hv huDeriv hvDeriv
  · simpa only [Hessian, dite_eq_left hs] using (hRate n ⟨s,hs⟩ z hz).symm
  · simpa only [Hessian, dite_eq_left hs] using hSym n ⟨s,hs⟩ z w hz hw

end QG.Scalar.Geometry.Dirichlet
