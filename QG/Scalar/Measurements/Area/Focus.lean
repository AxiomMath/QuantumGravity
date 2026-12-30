import QG.Scalar.Measurements.Area.VacuumArea
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics

/-! Positivity and the admission implication in the area test. -/

noncomputable section

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null

variable {c : Constants} {x : Realized c}

/-- The focus is positive on the full nonzero smooth domain. This makes
the joint antecedent in the canonical statement equivalent to the
separate positivity assertion and the admitted-letter implication. -/
theorem areaSlope_iff_positive (w : Field x) (e : Canonical.Background x) (Gm : ℝ) :
    Canonical.AreaSlope w e Gm ↔
      MeasuredG w Gm ∧ ∃ H : Harmonics, ∀ I, ∃ B : FlatInverse e H I,
        SharpSlope w B Gm ∧ ∀ Y, smoothList Y I.range → Y ≠ 0 →
          0 < focus I Y ∧ (B.Admitted Y → ∀ S, chosen S Y → RarePrior w B S Y Gm) := by
  constructor
  · rintro ⟨measured, H, h⟩
    refine ⟨measured, H, fun I => ?_⟩
    obtain ⟨B, hs, hY⟩ := h I
    refine ⟨B, hs, fun Y smooth ne => ?_⟩
    have pos := QG.Scalar.Laboratory.focus_pos smooth ne
    exact ⟨pos, fun adm => hY Y smooth ne ⟨pos, adm⟩⟩
  · rintro ⟨measured, H, h⟩
    refine ⟨measured, H, fun I => ?_⟩
    obtain ⟨B, hs, hY⟩ := h I
    exact ⟨B, hs, fun Y smooth ne h => (hY Y smooth ne).2 h.2⟩

/-- The same inverse controls all smooth menus and every admitted letter.
This step includes sharpness and the vacuum case. -/
theorem areaSlope_of_fixedMenus (w : Field x) (e : Canonical.Background x)
    (measured : MeasuredG w c.G)
    (B : ∀ I, FlatInverse e Barriers.modes I)
    (fixed : ∀ I, FixedMenus w (B I))
    (rare : ∀ I Y, Y ≠ 0 → (B I).Admitted Y → ∀ S, chosen S Y →
      RarePrior w (B I) S Y c.G) :
    Canonical.AreaSlope w e c.G := by
  refine (areaSlope_iff_positive w e c.G).mpr ⟨measured, Barriers.modes, fun I => ?_⟩
  exact ⟨B I, QG.Scalar.Laboratory.sharpSlope_of_fixedMenus rfl (fixed I) (rare I),
    fun Y hY hn => ⟨QG.Scalar.Laboratory.focus_pos hY hn, rare I Y hn⟩⟩

end QG.Scalar.Measurements.Area
