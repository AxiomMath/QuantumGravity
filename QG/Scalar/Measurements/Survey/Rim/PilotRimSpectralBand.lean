import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralAngular

/-! Transfer from the centered odd band to the registered finite band. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources Canonical.StationPlacement QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1300000

private abbrev DegreeCoefficients := (l : ℕ) → Fin (2*l+1) → ℝ → ℂ

private def oddDegreeRead (H : Harmonics) (coeff : DegreeCoefficients)
    (p : Space3) (ij : Axis × Axis) (l : ℕ) : ℂ :=
  if hl : 2 ≤ l then
    ∑ j : Fin (2*l+1), coeff l j ‖p‖ *
      (tensorHarmonic H ⟨.odd,l,j,fun _ => hl⟩ (direction p) ij.1 ij.2 : ℂ)
  else 0

private theorem oddDegreeRead_attach (H : Harmonics) (A : Annulus) (coeff : DegreeCoefficients)
    (p : Space3) (ij : Axis × Axis) :
    (∑ l ∈ A.band.attach, ∑ j : Fin (2*l.val+1), coeff l.val j ‖p‖ *
      (tensorHarmonic H ⟨.odd,l.val,j,fun _ =>
        A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩ (direction p) ij.1 ij.2 : ℂ)) =
      ∑ l ∈ A.band, oddDegreeRead H coeff p ij l := by
  rw [← Finset.sum_attach A.band (oddDegreeRead H coeff p ij)]
  apply Finset.sum_congr rfl
  intro l _
  rw [oddDegreeRead, dite_eq_left (A.degrees.1.trans (Finset.mem_Icc.mp l.property).1)]

/-- A larger degree set uses the original approximation with the
new coefficients set to zero. This keeps the error in the same norm. -/
theorem pilotRimAngularTail_enlarge {H : Harmonics} {A B : Annulus} {a : Amp} {D : ℝ}
    (hAB : A.band ⊆ B.band) (h : angularTail H D A a) : angularTail H D B a := by
  obtain ⟨coeff,h⟩ := h
  let new : DegreeCoefficients := fun l j ρ => if l ∈ A.band then coeff l j ρ else 0
  refine ⟨new, ?_⟩
  have hSum (p : Space3) (ij : Axis × Axis) :
      (∑ l ∈ B.band, oddDegreeRead H new p ij l) =
        ∑ l ∈ A.band, oddDegreeRead H coeff p ij l := by
    calc
      _ = ∑ l ∈ A.band, oddDegreeRead H new p ij l := by
        symm
        apply Finset.sum_subset hAB
        intro l _ ha
        simp [oddDegreeRead, new, ha]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [oddDegreeRead, new, hl]
  have hEq : (fun p : Space3 => (Sum.elim (fun ij : Axis × Axis =>
      ∑ l ∈ B.band.attach, ∑ j : Fin (2*l.val+1), new l.val j ‖p‖ *
      (tensorHarmonic H ⟨.odd,l.val,j,fun _ =>
        B.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩ (direction p) ij.1 ij.2 : ℂ))
      (fun _ : Unit => 0))) =
      (fun p : Space3 => Sum.elim (fun ij : Axis × Axis =>
      ∑ l ∈ A.band.attach, ∑ j : Fin (2*l.val+1), coeff l.val j ‖p‖ *
      (tensorHarmonic H ⟨.odd,l.val,j,fun _ =>
        A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩ (direction p) ij.1 ij.2 : ℂ))
      (fun _ : Unit => 0)) := by
    funext p i
    cases i with
    | inl ij =>
      exact (oddDegreeRead_attach H B new p ij).trans
        ((hSum p ij).trans (oddDegreeRead_attach H A coeff p ij).symm)
    | inr _ => rfl
  dsimp only
  rw [hEq]
  exact h

/-- The registry may use any fixed wider ratios, with margin for rounding
at both endpoints. -/
theorem pilotRim_oddBand_subset {N : ℕ} {C d D separation M lo hi : ℝ}
    {K : Fin 6 → ℝ} (B : PilotChosenBands N C d D separation K M) (i : Fin 6)
    (hiRim : i.val < 2) (hlo : 0 < lo) (hhi : lo ≤ hi) (hLarge : 2 ≤ K i*lo/2)
    (hD : 2*hi < D)
    (hLower : 1 ≤ (lo/2-d)*K i) (hUpper : 1 ≤ (D-2*hi)*K i) :
    (grazingOddAnnulus (K i) lo hi).band ⊆ (B.bands i).band := by
  intro l hl
  have hK := B.carrierPositive i
  have hHi := hlo.trans_le hhi
  obtain ⟨hLow,hHigh⟩ := Finset.mem_Icc.mp hl
  have hmin : 0 ≤ K i*lo/2 := by positivity
  have hloFloor : (⌊K i*lo/2⌋₊ : ℝ) ≤ l := by
    exact_mod_cast (le_max_right 2 ⌊K i*lo/2⌋₊).trans hLow
  have hloL : d*K i ≤ l := by
    linarith only [Nat.lt_floor_add_one (K i*lo/2),hloFloor,hLower]
  have ht : 2*K i*hi ≤ D*K i := by
    nlinarith only [hD,hK,mul_le_mul_of_nonneg_right hD.le hK.le]
  have hiCeil : (⌈2*K i*hi⌉₊ : ℝ) ≤ D*K i := by
    have hNonneg : 0 ≤ 2*K i*hi := by positivity
    linarith only [Nat.ceil_lt_add_one hNonneg,hUpper]
  have hBottom : K i*lo/2 ≤ D*K i := by
    nlinarith only [ht,mul_le_mul_of_nonneg_right hhi hK.le,mul_nonneg hlo.le hK.le]
  have hTwo : (2 : ℝ) ≤ D*K i := hLarge.trans hBottom
  have hloCeil : (⌊K i*lo/2⌋₊ : ℝ) ≤ D*K i := by
    exact (Nat.floor_le hmin).trans hBottom
  have hiL : (l : ℝ) ≤ D * K i := by
    apply (Nat.cast_le.mpr hHigh).trans
    change (↑(max (max 2 ⌊K i*lo/2⌋₊) ⌈2*K i*hi⌉₊) : ℝ) ≤ D*K i
    push_cast
    exact max_le (max_le hTwo hloCeil) hiCeil
  exact B.bandContains i l
    (by simpa only [pilotChosenScale,hiRim,ite_true] using hloL)
    (by simpa only [pilotChosenScale,hiRim,ite_true] using hiL)

end QG.Scalar.Measurements.Stations
