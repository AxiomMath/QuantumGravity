import QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
import QG.Scalar.Laboratory.Communication.Apertures.ApertureSpan
import QG.Scalar.Laboratory.Communication.Offers.StageScaling
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! The fixed low list can be adjoined to arbitrary finite lists on the
forty high slots without changing their aperture radius. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ApertureLists

open ScalarModel ScalarModel.Lab Boson
open private projection_error_le_of_fixed from QG.Scalar.Laboratory.Communication.Apertures.ApertureSpan
open private dilate_mate_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-- The low list and its dimension cost are fixed before choosing the
physical index, the radius, or any of the forty high lists. -/
theorem exists_aperture_with_compact_low {c : Constants} {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    {K : Set Amp} (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Amp) (R₀ : ℝ), 1 ≤ R₀ ∧ (∀ i, Annular (g i)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ R ≥ R₀,
        ∀ (n : Fin 40 → ℕ) (high : (l : Fin 40) → Fin (n l) → Amp),
          (∀ l i, resolvedSlot c j R (high l i) (some l)) →
          (∀ l, ∃ i, ampLp (high l i) ≠ 0) →
          ∃ (P : DS.Modes) (Z : Aperture w j P.d),
            P.d ≤ m + ∑ l, n l ∧ Z.f = P.b ∧ Z.R = R ∧ Z.P = QG.Scalar.Laboratory.labApertureProjection x P ∧
            (∀ l i, projectOn Z.f (high l i) =ᵐ[volume] high l i) ∧
            (∀ i, projectOn Z.f (dilate (physicalS j) (g i)) =ᵐ[volume]
              dilate (physicalS j) (g i)) ∧
            ∀ f ∈ K, normAmp (projectOn Z.f (dilate (physicalS j) f) - dilate (physicalS j) f) ≤ ε := by
  obtain ⟨m, g, R₀, hR₀, hg, hNonzero, hNear, hLow⟩ :=
    ApertureLow.exists_low_approximating_list c hK hValid hε
  refine ⟨m, g, R₀, hR₀, hg, ?_⟩
  filter_upwards [hLow, eventually_ge_atTop (2 : ℕ)] with j hj hTwo R hR n high hHigh hHighNonzero
  let count : Option (Fin 40) → ℕ
    | none => m
    | some l => n l
  let f : (l : Option (Fin 40)) → Fin (count l) → Amp
    | none, i => dilate (physicalS j) (g i)
    | some l, i => high l i
  have hSlot (l : Option (Fin 40)) (i : Fin (count l)) : resolvedSlot c j R (f l i) l := by
    cases l with
    | none => exact hj R hR i
    | some l => exact hHigh l i
  have hListNonzero (l : Option (Fin 40)) : ∃ i, ampLp (f l i) ≠ 0 := by
    cases l with
    | none => exact hNonzero j
    | some l => exact hHighNonzero l
  obtain ⟨P, Z, hBound, hZF, hZR, hZP, _, hProj⟩ :=
    ApertureSpan.exists_aperture_spanning w a S b hx hTwo (hR₀.trans hR) count f hSlot hListNonzero
  refine ⟨P, Z, ?_, hZF, hZR, hZP, fun l => hProj (some l), hProj none, ?_⟩
  · simpa only [Fintype.sum_option, count] using hBound
  · intro u hu
    obtain ⟨i, hi⟩ := hNear j u hu
    have hS := QG.Scalar.Laboratory.physicalS_pos_score j
    exact (projection_error_le_of_fixed Z (dilate_valid hS (hValid u hu))
      (dilate_valid hS (hg i).1) (hProj none i)).trans hi

/-- The compact-family error gives the actual laboratory approximation
clause if the family contains the unit-scale axes and bank waves. -/
theorem stage_approximates_of_compact_low {c : Constants} {x : Realized c}
    {w w₀ : Field x} {j d n r : ℕ} (Z : Aperture w j d)
    {A₀ : OscFrame w₀ (StageIndex n)} {A : OscFrame w (StageIndex n)}
    {hd₀ : 0 < c.length * cell 1 n} {hd : 0 < c.length * cell (physicalS j) n}
    (h₀ : StationAxes A₀ (c.length * cell 1 n) (StageTemplates.shapes c 1 hd₀))
    (hA : StationAxes A (c.length * cell (physicalS j) n) (StageTemplates.shapes c (physicalS j) hd))
    (D : DialBank x r) (g : Program → Frequency r → Amp)
    (hBank : ∀ s k, D.f s k = dilate (physicalS j) (g s k))
    {K : Set Amp} (hWorking : ∀ i, A₀.q i ∈ K ∧ A₀.p i ∈ K)
    (hClock : ∀ s k, g s k ∈ K ∧ realMate (g s k) ∈ K)
    {ε : ℝ}
    (hProj : ∀ f ∈ K, normAmp (projectOn Z.f (dilate (physicalS j) f) - dilate (physicalS j) f) ≤ ε) :
    approximates Z A D ε := by
  obtain ⟨hq, hp⟩ := StageScaling.axes_dilate (QG.Scalar.Laboratory.physicalS_pos_score j) h₀ hA
  refine ⟨fun i => ⟨?_, ?_⟩, fun s k => ⟨?_, ?_⟩⟩
  · rw [hq]
    exact hProj (A₀.q i) (hWorking i).1
  · rw [hp]
    exact hProj (A₀.p i) (hWorking i).2
  · rw [hBank s k]
    exact hProj (g s k) (hClock s k).1
  · rw [hBank s k, dilate_mate_amp]
    exact hProj (realMate (g s k)) (hClock s k).2

end QG.Scalar.Measurements.Laboratory.ApertureLists
