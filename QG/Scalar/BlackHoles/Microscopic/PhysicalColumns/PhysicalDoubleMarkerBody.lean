import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerMount

/-! The literal normalized stationary body, with one or two scalar triples. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

open BodyPlacement (Filling RotationSinglet Supported markerBand nearestScale)
open BandFockProduct (InRegion join join_coherent eq_of_coherent)
open PhysicalFillingLevelReads (Input)
open PhysicalFillingGeometry (scale markerWindow_subset)
open PhysicalSecondaryMarker (Triple)
open PhysicalNormalizedFilling (join_singlet cut_singlet marker_singlet)
open PhysicalFillingCentreCut (cut)
open PhysicalLocalizedFillingPrice (momentumBudget windowWidth)
open PhysicalMountedFillingParity (phase_of_support flat_marker_sign centre_cut_sign filling_column_sign)
open private primary_measurable_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerMount
open private joinOn from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMarkerLaw
open private band_full band_empty band_statistics from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads
open private coherent_product_action sign_coherentInverse from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedBodyActions
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

variable {c : Constants} {x : Realized c} {b : BH.Radius} {p : Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

theorem secondary_sign (S : Triple x (nearestScale m) τ) :
    x.θ.boundary.symmetry.sign S.vector = (-1 : ℂ) • S.vector := by
  apply phase_of_support
  intro n
  refine (S.supported n).mono fun k hk σ hn => ?_
  obtain ⟨h, hs, _⟩ := hk σ hn
  subst n
  have hσ : σ = vacancyScalarSpin 3 := funext fun j => (hs j).2
  rw [hσ]
  norm_num [RowSign.weight, vacancyScalarSpin]

theorem secondary_rotation (S : Triple x (nearestScale m) τ) : RotationSinglet x S.vector := by
  intro L hL
  let g := PrivateFockMarker.wave c false (nearestScale m) τ
  have hg : g = vacancyScalarSector (fun k => g k (vacancyScalarSpin 3)) := by
    funext k σ
    by_cases hσ : σ = vacancyScalarSpin 3
    · simp [vacancyScalarSector, hσ]
    · have hz : g k σ = 0 := by
        by_contra hn
        exact hσ (PrivateFockMarker.scalar _ _ _ _ k σ hn)
      simp [vacancyScalarSector, hσ, hz]
  have hOn : x.F.wave 3 S.vector =ᵐ[volume]
      vacancyScalarSector (fun k => g k (vacancyScalarSpin 3)) := S.sector.trans (EventuallyEq.of_eq hg)
  apply vacancyFock_boost_singleScalar x.F L hL hOn hOn S.off S.off
  apply ae_of_all
  intro k
  exact PrivateFockMarker.radial _ _ _ _ (vacancyLorentzRotation L hL).val k _

private theorem join_sign {V : Set Space3} (hV : MeasurableSet V) {u v : x.H.E}
    (hu : InRegion x Vᶜ u) (hv : InRegion x V v) {a b : ℂ}
    (hSu : x.θ.boundary.symmetry.sign u = a • u)
    (hSv : x.θ.boundary.symmetry.sign v = b • v) :
    x.θ.boundary.symmetry.sign (join hV hu hv) = (a*b) • join hV hu hv := by
  apply eq_of_coherent
  intro f hf
  have hp : ∀ g, Amplitude g →
      ⟪x.F.expVec g, join hV hu hv⟫_ℂ = ⟪x.F.expVec g, u⟫_ℂ * ⟪x.F.expVec g, v⟫_ℂ :=
    fun _ hg => join_coherent hV hu hv hg
  rw [coherent_product_action sign_coherentInverse hp f hf, hSu, hSv,
    inner_smul_right, inner_smul_right, inner_smul_right, hp f hf]
  ring

variable (A : Input x p m τ rate count ext bound) (R : Room A)
  (S : Triple x (nearestScale m) τ)

theorem column_rotation (u : A.shell.coefficients) : RotationSinglet x (column A R S u) := by
  have hRes := join_singlet secondary_measurable (fill_outside A u) (secondary_inside S)
    (A.shell.rotations u) (secondary_rotation S)
  have hM := join_singlet (primary_measurable_pos A) (residual_outside A R S u)
    (primary_inside A R) hRes (marker_singlet A.bands.pos τ A.marker_wave A.marker_off)
  change RotationSinglet x (marked A R S u) at hM
  intro L hL
  unfold column
  rw [map_smul, cut_singlet _ hM L hL]

/-- Each marker is odd, so the normalized two-marker column has exactly
the input eigenphase. The Fock sign commutes with the original cut. -/
theorem column_sign (u : A.shell.coefficients) (ε : ℂ)
    (hPhase : x.θ.boundary.symmetry.sign (A.shell.install u) = ε • A.shell.install u) :
    x.θ.boundary.symmetry.sign (column A R S u) = ε • column A R S u := by
  have hRes := join_sign secondary_measurable (fill_outside A u) (secondary_inside S)
    hPhase (secondary_sign S)
  have hMain := flat_marker_sign A.bands.pos τ A.marker_wave A.marker_off
  have hM := join_sign (primary_measurable_pos A) (residual_outside A R S u)
    (primary_inside A R) hRes hMain
  have h : ε * (-1 : ℂ) * (-1) = ε := by ring
  rw [h] at hM
  change x.θ.boundary.symmetry.sign (marked A R S u) = ε • marked A R S u at hM
  unfold column
  rw [map_smul, centre_cut_sign, hM, map_smul, smul_comm (8 : ℂ)]

/-- Before any digit basis is read, the two-marker normalization is a
linear isometry on the whole attained shell space. -/
def columnIso : A.shell.coefficients →ₗᵢ[ℂ] x.H.E where
  toLinearMap :=
    let U := joinOn secondary_measurable A.shell.install.toContinuousLinearMap
      (fill_outside A) (secondary_inside S)
    let V := joinOn (primary_measurable_pos A) U (residual_outside A R S) (primary_inside A R)
    (8 : ℂ) • (cut x (momentumBudget A.q τ)).toLinearMap.comp V.toLinearMap
  norm_map' u := column_norm A R S u

theorem columnIso_apply (u : A.shell.coefficients) : columnIso A R S u = column A R S u := rfl

/-- Preserve the physical one-marker column when the compression selected odd parity. -/
def parityColumn (even : Bool) (u : A.shell.coefficients) : x.H.E :=
  if even then columnIso A R S u else A.column u

@[simp] theorem parityColumn_odd (u : A.shell.coefficients) :
    parityColumn A R S false u = A.column u := rfl

theorem parityColumn_fixed (even : Bool) (u : A.shell.coefficients)
    (hPhase : x.θ.boundary.symmetry.sign (A.shell.install u) =
      RowSign.eigenvalue even • A.shell.install u) :
    x.θ.boundary.symmetry.sign (parityColumn A R S even u) = parityColumn A R S even u := by
  cases even
  · have h := filling_column_sign A u _ hPhase
    simpa [parityColumn, RowSign.eigenvalue] using h
  · have h := column_sign A R S u _ hPhase
    simpa [parityColumn, columnIso_apply, RowSign.eigenvalue] using h

/-- The installed even column meets the existing six-marker clause of
the physical filling predicate, with its original shell energy and momentum. -/
theorem column_filling {C : ℝ} (hm : 1 ≤ m) (ha : 1 ≤ nearestScale m)
    (hτ : 0 < τ) (hC : max 2 (count+3) ≤ C)
    (u : A.shell.coefficients) (hu : ‖u‖ = 1) :
    Filling x p m τ C (column A R S u) := by
  refine ⟨column_rotation A R S u, (column_norm A R S u).trans hu, ?_⟩
  intro n
  refine (column_support A R S u n).mono fun k hk σ hn => ?_
  obtain ⟨inner, primary, e, hInner, hP⟩ := (hk σ hn).1
  obtain ⟨filling, secondary, e', hF, hS⟩ := hInner
  let E := (Equiv.sumCongr e' (Equiv.refl (Fin primary))).trans e
  let f : Shell filling := fun j => k (E (.inl (.inl j)))
  let s : Shell secondary := fun j => k (E (.inl (.inr j)))
  let t : Shell primary := fun j => k (E (.inr j))
  change FillingRead c p m τ A.shell.degree filling f at hF
  have hmBand (j : Fin secondary) : frequency c (s j) ∈ markerBand (nearestScale m) :=
    Or.inr ((hS.2.1 j).1)
  have hpBand (j : Fin primary) : frequency c (t j) ∈ markerBand (nearestScale m) := by
    rw [← A.scale_eq]
    exact markerWindow_subset _ ((hP.2.1 j).1)
  have hDis : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)) := by
    rw [← A.scale_eq, Set.disjoint_left]
    exact fun h hh hf => (A.bands.separates h hf).not_ge hh.1
  have hFM := band_empty (c := c) (I := markerBand (nearestScale m))
    (k := f) (fun j => Set.disjoint_left.mp hDis (hF.2.1 j))
  have hSF := band_empty (c := c) (I := Body.filling (nearestScale m))
    (k := s) (fun j => Set.disjoint_right.mp hDis (hmBand j))
  have hTF := band_empty (c := c) (I := Body.filling (nearestScale m))
    (k := t) (fun j => Set.disjoint_right.mp hDis (hpBand j))
  have hFF := band_full (c := c) (k := f) hF.2.1
  have hSfull := band_full (c := c) (k := s) hmBand
  have hTfull := band_full (c := c) (k := t) hpBand
  have hMread := band_statistics (c := c) (k := k) E (markerBand (nearestScale m))
  have hFread := band_statistics (c := c) (k := k) E (Body.filling (nearestScale m))
  have hOcc : n = A.shell.degree+3+3 := by
    have hh := Fintype.card_congr E
    simpa only [Fintype.card_sum, Fintype.card_fin, hF.1, hS.1, hP.1] using hh.symm
  have hTwo : 2 ≤ C := (le_max_left _ _).trans hC
  have hC' : count+3 ≤ C := (le_max_right _ _).trans hC
  refine ⟨?_, Or.inr ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨(j | j) | j, rfl⟩ := E.surjective i
    · exact Or.inl (hF.2.1 j)
    · exact Or.inr ⟨hmBand j, (hS.2.1 j).2⟩
    · exact Or.inr ⟨hpBand j, (hP.2.1 j).2⟩
  · rw [hMread.1, hFM.1, hSfull.1, hTfull.1, hS.1, hP.1]
  · have hSq : 1 ≤ m^2 := one_le_pow₀ hm
    rw [hOcc]
    push_cast
    have hN := A.shell.count_with_marker
    nlinarith [mul_le_mul_of_nonneg_right hC' (sq_nonneg m)]
  · rw [hMread.2.2, hFM.2.2, hSfull.2.2, hTfull.2.2, zero_add]
    have hS' := hS.2.2.trans (Real.rpow_le_rpow_of_exponent_le ha (by linarith :
      -1+4*τ/5 ≤ -1+τ))
    have hP' : ‖Body.momentum c t‖ ≤ (nearestScale m)^(-1+τ:ℝ) :=
      A.scale_eq ▸ hP.2.2
    refine (norm_add_le _ _).trans ((add_le_add hS' hP').trans ?_)
    linarith [mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg (zero_le_one.trans ha) (-1+τ))]
  · rw [hFread.2.2, hFread.2.1, hFF.2.2, hFF.2.1, hSF.2.2, hSF.2.1, hTF.2.2, hTF.2.1,
      add_zero, add_zero, add_zero, add_zero]
    have hW : windowWidth m τ ≤ m^(-1+2*τ:ℝ) := by
      unfold windowWidth
      exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    have hTarget := hF.2.2.1.le
    change |Body.energy c f - PhysicalLargeFilling.target p m| ≤ windowWidth m τ at hTarget
    have hQ := hF.2.2.2.le
    change ‖Body.momentum c f‖ ≤ windowWidth m τ at hQ
    change ‖Body.momentum c f‖ + |Body.energy c f - PhysicalLargeFilling.target p m| ≤ _
    linarith [mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg (zero_le_one.trans hm) (-1+2*τ))]

end QG.Scalar.Microscopic.PhysicalDoubleMarkerMount
