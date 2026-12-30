import QG.Scalar.Laboratory.Communication.Apertures.ApertureLists

/-! A single finite aperture accommodates a compact set of low amplitudes,
additional exact annular waves, and the forty physical high lists. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory.ApertureLists

open ScalarModel Boson
open ScalarModel.Lab (Aperture cell projectOn resolvedSlot)
open private projection_error_le_of_fixed from QG.Scalar.Laboratory.Communication.Apertures.ApertureSpan
open private eventually_resolved_low_list from QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
open private dilate_mate_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

/-- Adding an arbitrary finite unit-scale annular list preserves the
compact-low approximation and gives exact projection on the appended
list and on each high slot. The low data are chosen before the physical
index, radius and high lists. -/
theorem exists_aperture_with_compact_low_append
    {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    {K : Set Amp} (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f)
    {mExtra : ℕ} (extra : Fin mExtra → Amp) (hExtra : ∀ i, Annular (extra i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Amp) (R₀ : ℝ), 1 ≤ R₀ ∧ (∀ i, Annular (g i)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ R ≥ R₀,
        ∀ (n : Fin 40 → ℕ) (high : (l : Fin 40) → Fin (n l) → Amp),
          (∀ l i, resolvedSlot c j R (high l i) (some l)) →
          (∀ l, ∃ i, ampLp (high l i) ≠ 0) →
          ∃ (P : DS.Modes) (Z : Aperture w j P.d),
            P.d ≤ m + mExtra + ∑ l, n l ∧
            Z.f = P.b ∧ Z.R = R ∧ Z.P = QG.Scalar.Laboratory.labApertureProjection x P ∧
            (∀ l i, projectOn Z.f (high l i) =ᵐ[volume] high l i) ∧
            (∀ i, projectOn Z.f (dilate (physicalS j) (g i)) =ᵐ[volume]
              dilate (physicalS j) (g i)) ∧
            (∀ i, projectOn Z.f (dilate (physicalS j) (extra i)) =ᵐ[volume]
              dilate (physicalS j) (extra i)) ∧
            ∀ f ∈ K, normAmp (projectOn Z.f (dilate (physicalS j) f) - dilate (physicalS j) f) ≤ ε := by
  obtain ⟨m, g, Rg, hRg, hg, hNonzero, hNear, hLow⟩ :=
    ApertureLow.exists_low_approximating_list c hK hValid hε
  obtain ⟨Re, hRe, hExtraLow⟩ := eventually_resolved_low_list c extra hExtra
  refine ⟨m, g, max Rg Re, hRg.trans (le_max_left _ _), hg, ?_⟩
  filter_upwards [hLow, hExtraLow, eventually_ge_atTop (2 : ℕ)] with
    j hj he hTwo R hR n high hHigh hHighNonzero
  have hR1 := hRg.trans ((le_max_left Rg Re).trans hR)
  have hdg := hj R ((le_max_left Rg Re).trans hR)
  have hde := he R ((le_max_right Rg Re).trans hR)
  let count : Option (Fin 40) → ℕ
    | none => m + mExtra
    | some l => n l
  let f : (l : Option (Fin 40)) → Fin (count l) → Amp
    | none => Fin.addCases (dilate (physicalS j) ∘ g) (dilate (physicalS j) ∘ extra)
    | some l => high l
  have hSlot (l : Option (Fin 40)) (i : Fin (count l)) : resolvedSlot c j R (f l i) l := by
    cases l with
    | none =>
      change resolvedSlot c j R
        (Fin.addCases (dilate (physicalS j) ∘ g) (dilate (physicalS j) ∘ extra) i) none
      refine Fin.addCases ?_ ?_ i
      · intro k
        simpa only [Fin.addCases_left, Function.comp_apply] using hdg k
      · intro k
        simpa only [Fin.addCases_right, Function.comp_apply] using hde k
    | some l => exact hHigh l i
  have hListNonzero (l : Option (Fin 40)) : ∃ i, ampLp (f l i) ≠ 0 := by
    cases l with
    | none =>
      obtain ⟨i, hi⟩ := hNonzero j
      exact ⟨i.castAdd mExtra, by simpa only [f, Fin.addCases_left, Function.comp_apply] using hi⟩
    | some l => exact hHighNonzero l
  obtain ⟨P, Z, hBound, hZF, hZR, hZP, _, hProj⟩ :=
    ApertureSpan.exists_aperture_spanning w a S b hx hTwo hR1 count f hSlot hListNonzero
  have hProjG (i : Fin m) : projectOn Z.f (dilate (physicalS j) (g i)) =ᵐ[volume]
      dilate (physicalS j) (g i) := by
    simpa only [f, Fin.addCases_left, Function.comp_apply] using hProj none (i.castAdd mExtra)
  refine ⟨P, Z, ?_, hZF, hZR, hZP, fun l => hProj (some l), hProjG, ?_, ?_⟩
  · simpa only [Fintype.sum_option, count] using hBound
  · intro i
    simpa only [f, Fin.addCases_right, Function.comp_apply] using hProj none (i.natAdd m)
  · intro u hu
    obtain ⟨i, hi⟩ := hNear j u hu
    have hS := QG.Scalar.Laboratory.physicalS_pos_score j
    exact (projection_error_le_of_fixed Z (dilate_valid hS (hValid u hu))
      (dilate_valid hS (hg i).1) (hProjG i)).trans hi

/-- A compact low family containing the unit-scale working axes and
both orientations of the preset-indexed clock gives the canonical
approximation estimate on the physical aperture. -/
theorem preset_approximates_of_compact_low {c : Constants} {x : Realized c}
    {w w₀ : Field x} {j d n r : ℕ} (Z : Aperture w j d)
    {A₀ : OscFrame w₀ (StageIndex n)} {A : OscFrame w (StageIndex n)}
    {hd₀ : 0 < c.length * cell 1 n} {hd : 0 < c.length * cell (physicalS j) n}
    (h₀ : StationAxes A₀ (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀))
    (hA : StationAxes A (c.length * cell (physicalS j) n)
      (StageTemplates.shapes c (physicalS j) hd))
    (B₀ B : Canonical.Timing.DialBank x r)
    (hBank : ∀ s k, B.f s k = dilate (physicalS j) (B₀.f s k))
    {K : Set Amp} (hWorking : ∀ i, A₀.q i ∈ K ∧ A₀.p i ∈ K)
    (hClock : ∀ s k, B₀.f s k ∈ K ∧ realMate (B₀.f s k) ∈ K)
    {ε : ℝ}
    (hProj : ∀ f ∈ K, normAmp (projectOn Z.f (dilate (physicalS j) f) - dilate (physicalS j) f) ≤ ε) :
    Canonical.Timing.approximates Z A B ε := by
  obtain ⟨hq, hp⟩ := StageScaling.axes_dilate (QG.Scalar.Laboratory.physicalS_pos_score j) h₀ hA
  refine ⟨fun i => ⟨?_, ?_⟩, fun s k => ⟨?_, ?_⟩⟩
  · rw [hq]
    exact hProj (A₀.q i) (hWorking i).1
  · rw [hp]
    exact hProj (A₀.p i) (hWorking i).2
  · rw [hBank s k]
    exact hProj (B₀.f s k) (hClock s k).1
  · rw [hBank s k, dilate_mate_amp]
    exact hProj (realMate (B₀.f s k)) (hClock s k).2

end QG.Scalar.Measurements.Laboratory.ApertureLists
