import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMarkerLaw
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingJoinReads

/-! The canonically normalized filling in the original Bose shell and marker bands. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Scalar.Binding
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalNormalizedFilling

open BandFockProduct (InRegion join join_coherent eq_of_coherent)
open PhysicalFillingCentreCut (cut cut_wave unitMask)
open PhysicalFillingMomentumLaw (cutRestore)
open BodyPlacement (RotationSinglet Supported nearestScale markerBand)
open PhysicalLocalizedFillingPrice (FillingShell momentumBudget windowWidth)
open PhysicalCopyTrueMarker (referenceRadius referenceScale)
open PhysicalFillingGeometry (scale markerWindow_subset)
open PhysicalFillingJoinReads (Fill Marker cut_join_filling_support)
open private joinOn from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMarkerLaw
open QG.Scalar.Binding.PressureFillingSmoothCut (energyMomentumMask)
open QG.Scalar.Binding.BindingSourceRotation (wave_boost_rest)
open private spinMix_smul from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private boost_right_inverse from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

theorem join_singlet {V : Set Space3} (hV : MeasurableSet V) {f T : x.H.E}
    (hf : InRegion x Vᶜ f) (hT : InRegion x V T)
    (hrF : RotationSinglet x f) (hrT : RotationSinglet x T) :
    RotationSinglet x (join hV hf hT) := by
  intro A hA
  apply eq_of_coherent
  intro a ha
  have hProbe (v : x.H.E) :
      ⟪x.F.expVec a, x.F.boost A v⟫_ℂ =
        ⟪x.F.expVec (transformAmp (inverseBoost A) a), v⟫_ℂ := by
    rw [← x.F.helicity _ a ha,
      ← (x.F.boost A).inner_map_map (x.F.boost (inverseBoost A) (x.F.expVec a)) v,
      boost_right_inverse]
  rw [hProbe, join_coherent hV hf hT (transform_valid _ ha), ← hProbe, ← hProbe,
    hrF A hA, hrT A hA, join_coherent hV hf hT ha]

theorem cut_singlet (σ : ℝ) {v : x.H.E} (h : RotationSinglet x v) :
    RotationSinglet x (cut x σ v) := by
  intro L hL
  let R := (vacancyLorentzRotation L hL).val
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  have hFixed := wave_boost_rest x.F L hL n v
  rw [h L hL] at hFixed
  filter_upwards [wave_boost_rest x.F L hL n (cut x σ v), hFixed,
    hJ.ae (cut_wave x σ n v), cut_wave x σ n v] with k hB hS hF hV
  change x.F.wave n (cut x σ v) (J k) = _ at hF
  have hP : Body.momentum c (J k) = R.symm (Body.momentum c k) := by
    simp only [Body.momentum, J, vacancyShellIsometry_apply, map_smul, map_sum]
  have hMask : unitMask (σ⁻¹ • Body.momentum c (J k)) = unitMask (σ⁻¹ • Body.momentum c k) := by
    simp only [unitMask, energyMomentumMask, hP, ← map_smul, R.symm.norm_map]
  funext j
  rw [hB j, hF, hV, spinMix_smul, hMask, ← hS j]
  rfl

/-- The three-leg marker remains a singlet for the same actual Fock rotation. -/
theorem marker_singlet {q : ℕ} (hq : 0 < q) (τ : ℝ) {T : x.H.E}
    (hT : x.F.wave 3 T =ᵐ[volume] FlatMarkerPhysical.coefficient c hq τ)
    (hOff : ∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0) : RotationSinglet x T := by
  intro A hA
  apply vacancyFock_boost_singleScalar x.F A hA hT hT hOff hOff
  apply ae_of_all
  intro k
  exact FlatMarkerPhysical.coefficient_rotation c hq τ k (fun _ => sc) (vacancyLorentzRotation A hA).val

variable {m τ rate count ext : ℝ} {bound : ℕ → ℝ}
  (W : FillingShell x p m τ rate count ext bound) {q : ℕ} (hq : 0 < q)
  {V : Set Space3} (hV : MeasurableSet V) {T : x.H.E} (hTV : InRegion x V T)
  (hFV : ∀ u, InRegion x Vᶜ (W.install u))
  (hT : x.F.wave 3 T =ᵐ[volume] FlatMarkerPhysical.coefficient c hq τ)
  (hOff : ∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0)
  (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
  (hRoom : windowWidth m τ ≤ momentumBudget q τ)

/-- Attach the same physical marker to the entire attained Bose code, apply
one common smooth momentum cut and normalize by its measured mass. -/
def install : W.coefficients →ₗᵢ[ℂ] x.H.E where
  toLinearMap := (8 : ℂ) • ((cut x (momentumBudget q τ)).toLinearMap.comp
    (joinOn hV W.install.toContinuousLinearMap hFV hTV).toLinearMap)
  norm_map' u := by
    change ‖(8 : ℂ) • cut x (momentumBudget q τ) (join hV (hFV u) hTV)‖ = ‖u‖
    rw [PhysicalFillingMarkerLaw.normalized_join hq τ hw hV (hFV u) hTV hT hOff]
    · exact W.install.norm_map u
    · intro n
      exact (W.support u n).mono fun _ hk j hj => (hk j hj).2.2.2.le.trans hRoom

theorem install_apply (u : W.coefficients) :
    install W hq hV hTV hFV hT hOff hw hRoom u =
      (8 : ℂ) • cut x (momentumBudget q τ) (join hV (hFV u) hTV) := rfl

/-- The checked installation is a canonical `Filling` on every unit
code vector, with the literal three-marker read and rounded occupation. -/
theorem install_filling {C : ℝ} (hC : max 2 count ≤ C) (hm : 1 ≤ m) (hτ : 0 < τ)
    (hτ' : τ ≤ 1 / 8) (hScale : scale q = nearestScale m)
    (hSep : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)))
    (u : W.coefficients) (hu : ‖u‖ = 1) :
    BodyPlacement.Filling x p m τ C (install W hq hV hTV hFV hT hOff hw hRoom u) := by
  have hC₁ : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hC)
  have hC₂ : 2 ≤ C := (le_max_left _ _).trans hC
  have hσ : 0 < momentumBudget q τ := by
    have hd := PhysicalCopyTrueMarker.dilation_pos hq
    have hρ : 0 < referenceRadius q τ := by
      unfold referenceRadius referenceScale
      positivity
    exact div_pos (mul_pos hd hρ) (by norm_num)
  refine ⟨?_, (install W hq hV hTV hFV hT hOff hw hRoom).norm_map u |>.trans hu, ?_⟩
  · intro L hL
    rw [install_apply, map_smul, cut_singlet _ (join_singlet hV (hFV u) hTV
      (W.rotations u) (marker_singlet hq τ hT hOff)) L hL]
  have hFill : Supported x (W.install u) (fun n k _ => Fill (c := c) p m τ C W.degree n k) := by
    intro n
    refine (W.support u n).mono fun k hk j hj => ?_
    obtain ⟨hn, hLegs, hE, hP⟩ := hk j hj
    refine ⟨hn, hLegs, ?_⟩
    have hWidth : windowWidth m τ ≤ m ^ (-1 + 2 * τ : ℝ) := by
      unfold windowWidth
      exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    have hPrice : QG.Scalar.Binding.PressureFillingPriceChart.priceTarget p true m =
        (m / Body.kappa p true) ^ (8 / 3 : ℝ) / nearestScale m := rfl
    change |Body.energy c k - QG.Scalar.Binding.PressureFillingPriceChart.priceTarget p true m| <
      windowWidth m τ at hE
    rw [← hPrice]
    calc
      _ ≤ 2 * windowWidth m τ := by linarith
      _ ≤ C * m ^ (-1 + 2 * τ) :=
        mul_le_mul hC₂ hWidth (by unfold windowWidth; positivity) (by linarith)
  have hMark : Supported x T (Marker (c := c) m τ C) := by
    intro n
    by_cases hn : n = 3
    · subst n
      filter_upwards [hT] with k hk j hj
      rw [hk] at hj
      have h := FlatMarkerPhysical.coefficient_support c hq hτ' hC₁ hw hj
      exact ⟨rfl, fun i => ⟨hScale ▸ markerWindow_subset q (h.2.2 i), congrFun h.1 i⟩,
        by simpa only [Body.momentum, hScale] using h.2.1.le⟩
    · filter_upwards [hOff n hn] with k hk j hj
      exact False.elim (hj (congrFun hk j))
  have hN : (W.degree : ℝ) + 3 ≤ C * m ^ 2 := W.count_with_marker.trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) (sq_nonneg m))
  have hSupp := cut_join_filling_support p hV (hFV u) hTV hFill hMark hSep hN hσ
  rw [install_apply]
  intro n
  filter_upwards [hSupp n, ((QG.Scalar.Binding.RowTableSpectrum.sectors x).wave_smul n (8 : ℂ)
    (cut x (momentumBudget q τ) (join hV (hFV u) hTV)))] with k hS h8 j hj
  have he := congrFun h8 j
  change x.F.wave n ((8 : ℂ) • cut x (momentumBudget q τ) (join hV (hFV u) hTV)) k j =
    (8 : ℂ) • x.F.wave n (cut x (momentumBudget q τ) (join hV (hFV u) hTV)) k j at he
  exact (hS j (fun hz => hj (by rw [he, hz, smul_zero]))).1

/-- Orthogonal coordinates remain orthogonal under independent spatial
restorations of the normalized filling in the same level. -/
theorem install_restore_inner_eq_zero (u v : W.coefficients) (h : ⟪u,v⟫_ℂ = 0) (X Y : Space3) :
    ⟪IdleLaw.restore x 0 X (install W hq hV hTV hFV hT hOff hw hRoom u),
      IdleLaw.restore x 0 Y (install W hq hV hTV hFV hT hOff hw hRoom v)⟫_ℂ = 0 := by
  let : FiniteDimensional ℂ W.coefficients := W.finite
  let : CompleteSpace W.coefficients := FiniteDimensional.complete ℂ _
  have hF (w : W.coefficients) : Supported x (W.install w)
      (fun _ k _ => ‖Body.momentum c k‖ ≤ momentumBudget q τ) :=
    fun n => (W.support w n).mono fun _ hk j hj => (hk j hj).2.2.2.le.trans hRoom
  rw [install_apply, install_apply, map_smul, map_smul, inner_smul_left, inner_smul_right]
  change _ * ((8 : ℂ) * ⟪cutRestore (x := x) (momentumBudget q τ) X (join hV (hFV u) hTV),
    cutRestore (x := x) (momentumBudget q τ) Y (join hV (hFV v) hTV)⟫_ℂ) = 0
  have hPair := PhysicalFillingMarkerLaw.restored_join_pair hq τ hw hV hTV hT hOff
    W.install.toContinuousLinearMap hFV hF X Y u v
  have hZero : ⟪cutRestore (x := x) (momentumBudget q τ) X (join hV (hFV u) hTV),
      cutRestore (x := x) (momentumBudget q τ) Y (join hV (hFV v) hTV)⟫_ℂ = 0 := by
    change _ = _ * ⟪W.install u, W.install v⟫_ℂ at hPair
    rw [W.install.inner_map_map, h, mul_zero] at hPair
    exact hPair
  rw [hZero, mul_zero, mul_zero]


end QG.Scalar.Microscopic.PhysicalNormalizedFilling
