import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLevelFilling

/-! Uniform physical fillings for the selected openings at a fixed stage. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStationaryLevelFilling

open BodyPlacement (nearestScale markerBand)
open PhysicalFillingGeometry (scale)
open PhysicalFillingOpening (HighLevel)
open PhysicalFillingLevelReads (Input marker_in eventually_cross_level_of_massRange)
open PhysicalLocalizedFillingPrice (apertureRate)
open PhysicalStationaryFillingRank (exists_family fits)
open PhysicalCopyTrueMarker (referenceRadius referenceScale)
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)
open QG.Canonical.BH.IdleLaw (Live)
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

/-- One actual family of local Bose shells pays the whole rounded mesh
at every high level of the original live openings. Choose its collar and
count bound before the dyad and before the interior decay order. -/
theorem exists_uniform_meshFilling (p : Body.Calibration b) {τ maxRate : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : maxRate < 4 * Real.pi) :
    ∃ (rate count exteriorRadius : ℝ) (bound : ℕ → ℝ),
      maxRate < rate ∧ 0 < count ∧ 0 < exteriorRadius ∧ exteriorRadius < dagger b.b ∧
      (∀ n, 0 ≤ bound n) ∧
      ∀ᶠ j : ℕ in atTop,
        ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
          {B : QG.Canonical.BH.System w f J F}, ∀ key : Live B, key.val.1 = j →
        ∀ (P : QG.Canonical.BH.IdleLaw.Opening B key.val), P.d.rate ≤ maxRate →
        ∀ C ≥ max 2 count, Nonempty (MeshFilling p P τ C rate count exteriorRadius bound) := by
  have hτ₈ : τ ≤ 1/8 := hτ'.trans (by norm_num)
  obtain ⟨slack, _, hSlack, ⟨A⟩⟩ := exists_family x p hτ (hτ₈.trans (by norm_num)) hRate
  let rate := apertureRate p (dagger b.b) - slack
  obtain ⟨marker, hMarker, _⟩ := FlatMarkerFamily.exists_interior_family x hτ hτ₈
  obtain ⟨m₀, hM₀⟩ := eventually_atTop.mp (hMarker.and
    ((eventual_reference (oneDateMarkerRadius_strict_eventually hτ₈)).and
      ((PhysicalFillingThreshold.eventually_room p (C := 11) (by norm_num)).and
        (eventually_ge_atTop (max 1 A.floor)))))
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hHigh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp hR
  refine ⟨rate, A.count, A.exteriorRadius, A.bound, hSlack, A.count_pos, A.exteriorRadius_pos,
    A.exteriorRadius_lt, A.bound_nonneg, ?_⟩
  filter_upwards [hHigh.eventually_ge_atTop m₀, eventually_cross_level_of_massRange (x := x) p hτ.le hτ']
    with j hj hCross w f J F B key hKey P hP C hC
  have mass_floor (i : HighLevel key.val) : m₀ ≤ mass key.val i.1 := by
    have hh : m₀ ≤ threshold key.val := by simpa only [Function.comp_apply, threshold, hKey] using hj
    exact hh.trans i.2.le
  have level_nonempty (i : HighLevel key.val) :
      Nonempty (Level (x := x) p (mass key.val i.1) τ rate A.count A.exteriorRadius A.bound
        (dimension P.d i.1)) := by
    let m := mass key.val i.1
    obtain ⟨hFlat, hGuard, ⟨q, Q⟩, hMass⟩ := hM₀ m (mass_floor i)
    obtain ⟨_, _, hGuard⟩ := hGuard q Q.scale_eq
    obtain ⟨hUnit, hRead, hOff, _⟩ := hFlat q Q.bands.pos Q.scale_eq
    let ms : Ici A.floor := ⟨m, (le_max_right _ _).trans hMass⟩
    let W := A.shell ms
    have hOutside : ∀ n, n ≠ 3 → x.F.wave n (marker q) =ᵐ[volume] 0 :=
      fun n hn => hOff n hn.symm
    let I : Input x p m τ rate A.count A.exteriorRadius A.bound :=
      ⟨W, q, Q.bands, Q.scale_eq, marker q, hRead, hOutside,
        marker_in Q.bands Q.scale_eq hτ₈ hRead hOutside hGuard.le⟩
    have hSeparate : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m)) := by
      rw [← Q.scale_eq, Set.disjoint_left]
      exact fun e he he' => (Q.bands.separates e he').not_ge he.1
    have hm : 0 < m := (show (0:ℝ) < 1 by norm_num).trans_le ((le_max_left _ _).trans hMass)
    exact ⟨⟨I, hUnit, hGuard.le, (A.marker_room ms q Q.bands.pos Q.scale_eq).le,
      hSeparate, fits P.d W hm (hP.trans hSlack.le)⟩⟩
  let level (i : HighLevel key.val) := Classical.choice (level_nonempty i)
  refine ⟨⟨level, hC, fun i => (le_max_left _ _).trans (hM₀ _ (mass_floor i)).2.2.2,
    ⟨hτ, hτ₈⟩, ?_⟩⟩
  intro i i' hne a a' X Y
  exact hCross key.val hKey (hKey ▸ key.property.2.1) i.1 i'.1 (fun hi => hne (Subtype.ext hi)) i.2 i'.2
    (level i).input (level i').input ((level i).coefficients (ket a))
    ((level i').coefficients (ket a')) X Y

theorem exists_eventually_meshFilling (p : Body.Calibration b) {τ maxRate : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : maxRate < 4 * Real.pi) :
    ∃ (rate count exteriorRadius : ℝ) (bound : ℕ → ℝ),
      maxRate < rate ∧ 0 < count ∧ 0 < exteriorRadius ∧ exteriorRadius < dagger b.b ∧
      (∀ n, 0 ≤ bound n) ∧
      ∀ᶠ j : ℕ in atTop, ∀ key : Live B, key.val.1 = j →
        ∀ (P : QG.Canonical.BH.IdleLaw.Opening B key.val), P.d.rate ≤ maxRate →
        ∀ C ≥ max 2 count, Nonempty (MeshFilling p P τ C rate count exteriorRadius bound) := by
  obtain ⟨rate, count, ext, bound, hRate, hCount, hExt, hRoom, hBound, h⟩ :=
    exists_uniform_meshFilling (x := x) p hτ hτ' hRate
  exact ⟨rate, count, ext, bound, hRate, hCount, hExt, hRoom, hBound,
    h.mono fun _ hj key hKey P hP C hC => hj key hKey P hP C hC⟩

end QG.Scalar.Microscopic.PhysicalStationaryLevelFilling
