import QG.Scalar.Measurements.Area.Exhaustion
import QG.Scalar.Measurements.Area.Modular.Entropy
import QG.Scalar.Measurements.Area.Modular.AreaFrameMenuStates
import QG.Scalar.Measurements.Area.Modular.AreaFrameMenuTrace

/-! Frame-independent subtractions for physical menus at each positive scale. -/

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Boson Canonical.Null Canonical.AreaSource QG.Scalar.Laboratory
open private frameRelative_self from QG.Scalar.Measurements.Area.Modular.AreaFrameMenuTrace

section Costs

variable {H : Hilbert} {M : Algebra H}

theorem intervalCost_congr (M : Algebra H) {ρ σ ρ' σ' : State H}
    (hρ : SameState ρ ρ') (hσ : SameState σ σ') :
    intervalCost M ρ σ = intervalCost M ρ' σ' := by
  simp only [intervalCost, relativeEnvelope, RelativeVariational.operatorTest,
    show ∀ A, ρ.read A = ρ'.read A from hρ, show ∀ A, σ.read A = σ'.read A from hσ]

theorem frameSubtraction_cost {F : Corners H M} {ρ σ : State H} {s k : ℝ} {D : ℝ≥0∞}
    (h : FrameSubtraction F ρ σ s k D) :
    D = intervalCost M ρ σ ∧ D ≠ ⊤ ∧ s = k - D.toReal := by
  obtain ⟨r, z, hr, hz, _, _, _, hLim, hFin, hEq⟩ := h
  exact ⟨tendsto_nhds_unique hLim (frameRelative_tendsto F ρ σ r z hr hz), hFin, hEq⟩

/-- The shared constants are determined before making a frame choice. -/
theorem menuFrames_values {n : ℕ} {F : Corners H M}
    {entry : Option (Fin n) → State H} {ρ : State H} {p : Fin n → ℝ} {s k : ℝ}
    (h : MenuFrames F entry ρ p s k) :
    k = ∑ i, menuWeight p i * (intervalCost M (entry i) (entry none)).toReal ∧
    s = k - (intervalCost M ρ (entry none)).toReal := by
  obtain ⟨d, _, hd, ⟨D, hD⟩, hk, _⟩ := h
  obtain ⟨rfl, _, hEq⟩ := frameSubtraction_cost hD
  refine ⟨hk.trans (Finset.sum_congr rfl fun i _ => ?_), hEq⟩
  rw [(frameSubtraction_cost (hd i)).1]

end Costs

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- Fixed menus on any chosen species set. Only the single smooth letter
cost bound remains here, with no energy regularity or lower scale cutoff. -/
theorem fixedMenus_of_intervalCost (w : Field x) (B : FlatInverse e H I)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (finite : ∀ S Y, chosen S Y → smoothList Y I.range →
      ∀ L > (0 : ℝ), ∀ σ ω, displaced w B L Y σ → (∀ A, ω.read A = ev x.o A) →
        intervalCost (intervalAlgebra w B S L) σ ω < ⊤) :
    FixedMenus w B := by
  intro n Y S hY L hL p hp hpSum
  obtain ⟨entry, ρ, hω, he, hρ, hFrames, hF⟩ :=
    physicalMenu_states w B S hL Y hY p hp hpSum
  let M := intervalAlgebra w B S L
  let d (i : Option (Fin n)) := intervalCost M (entry i) (entry none)
  let k := ∑ i, menuWeight p i * (d i).toReal
  refine ⟨entry, ρ, k - (intervalCost M ρ (entry none)).toReal, k, hω, he, hρ,
    hFrames, fun F hPhys => ?_⟩
  obtain ⟨r, z, hr, hz, hEqual, _⟩ := hF F hPhys
  have hBlank := Ground.physicalFrames_blank_vonNeumann w B S hL F hPhys
    (entry none) hω (z none) (hz none) hAssigned a T b hBoundary
  have hd : ∀ i, d i < ⊤ := by
    rintro (_ | i)
    · unfold d
      rw [intervalCost_eq_iSup F _ _ _ _ (hz none) (hz none)]
      simp [frameRelative_self]
    · exact finite S (Y i) (hY i).1 (hY i).2 L hL _ _ (he i) hω
  have hEntry (i : Option (Fin n)) (j : ℕ) : relative (z i j) (z none j) ≤ d i :=
    frameRelative_le_of_interval_tests F _ _ _ _ (hz i) (hz none) _
      (intervalCost_test_le _ _) j
  obtain ⟨s', k', h⟩ := sameFrame_menu_of_ground_relative F entry ρ p hp hpSum hρ
    r z hr hz hEqual hBlank d hd hEntry
  obtain ⟨hk, hs⟩ := menuFrames_values h
  rw [hs, hk] at h
  exact h

end QG.Scalar.Measurements.Area
