import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularOutsideForm

/-! The exact installed row, with its original sharp exterior count prices. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

/-- Free energy compression keeps every sharp occupation of the same shell. -/
theorem responseCalibration_rowCut_preserves_count {H : Hilbert} (S : Sectors H)
    (c : Constants) (r D : ℝ) {B : Set Space3} (hB : MeasurableSet B) (s : ℕ) (x : H.E) :
    let N := ((relativeEntry_countBandNumber B hB).spectral S).P {(s : ℝ)}
    let P := responseCalibrationRowCut S c r D
    N x = x → N (P x) = P x := by
  intro N P hx
  apply S.ext
  intro n
  let F := S.fock (c.hbar/r)
  let A := relativeEntry_countBandNumber B hB
  have hp := F.particles (Prod.fst ⁻¹' Icc (0 : ℝ) D) (measurable_fst measurableSet_Icc) n x
  rw [← F.totalEnergy (Icc (0 : ℝ) D) measurableSet_Icc] at hp
  have hn := A.spectral_event S {(s : ℝ)} (measurableSet_singleton _) n x
  change S.wave n (N x) =ᵐ[volume] _ at hn
  rw [hx] at hn
  filter_upwards [A.spectral_event S {(s : ℝ)} (measurableSet_singleton _) n (P x), hn, hp]
    with k h₁ h₂ h₃
  rw [h₁]
  by_cases hs : A.value n k ∈ ({(s : ℝ)} : Set ℝ)
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs] at h₂ ⊢
    change S.wave n (P x) k = _ at h₃
    change F.wave n x k = 0 at h₂
    rw [h₃, h₂]
    split <;> simp

end QG.Scalar.Fields

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => installedPolarizedKernel c B L r ε

/-- The five-leg form on the two physical, marked outside states, after
both full endpoint spectral cuts have been taken. -/
abbrev installedPositionOutsideForm (hr : 0 ≤ r) (place : Option ResponseCalibrationSevenSlots)
    (x y : H.E) (d : Spins 1) (b : Space3) : ℂ :=
  let P := responseCalibrationRowCut S c r D
  let mark := responseCalibrationPositionMark ω place
  installedPositionMiddleForm c B L r ε S m (fun t => mark (.inr t)) b
    (installedPositionOutside c B r S m (i+1) hr (mark (.inl 1)) (P x) d b)
    (installedPositionOutside c B r S m (o+1) hr (mark (.inl 0)) (P y) d b)

set_option maxHeartbeats 450000 in
/-- All eight original position rows are exactly the integrated five-leg
forms of the two physical outside states. -/
theorem installedPositionRow_eq_outsideForm (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) (x y : H.E) :
    let F := installedPositionOutsideForm c B L r D ε S m hr.le place x y
    (∀ d, Integrable (F d)) ∧
    responseCalibrationPositionRow (m := m) S c r D ω K place x y =
      ∑ d : Spins 1, ∫ b, F d b := by
  intro F
  let P := responseCalibrationRowCut S c r D
  let mark := responseCalibrationPositionMark ω place
  let Z := ResponseCalibrationMiddleModes (i+1) (o+1) m
  let ν := responseCalibrationMiddleMeasure (i+1) (o+1) m
  let U := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
    (o+1) m (mark (.inl 0)) (P y)
  let V := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
    (i+1) m (mark (.inl 1)) (P x)
  let T (d : Spins 1) (b : Space3) (z : Z) :=
    installedPositionMiddleKernel c B L r ε (fun t => mark (.inr t)) b z.1.1 z.1.2 *
      conj (U d ((z.1.1,z.2),b)) * V d ((z.1.2,z.2),b)
  have h := fun d => installedPositionMiddleForm_outside_integrable c B L r ε S m hL hr mark (P x) (P y) d
  refine ⟨fun d => (h d).2, ?_⟩
  have hSlice (d : Spins 1) : ∀ᵐ b ∂volume, Integrable (T d b) ν := (h d).1
  have hForm (d : Spins 1) (b : Space3) : F d b = ∫ z, T d b z ∂ν :=
    installedPositionMiddleForm_profiles c B L r ε S m hr.le mark (P x) (P y) d b
  unfold responseCalibrationPositionRow
  rw [← integral_finsetSum _ (fun d _ => (h d).2)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hSlice] with b hb
  rw [installedPolarizedKernel_anchor_eq c B L r D ε (m := m) S hL place x y b]
  change (∫ z, ∑ d, T d b z ∂ν) = ∑ d, F d b
  rw [integral_finsetSum _ (fun d _ => hb d)]
  exact Finset.sum_congr rfl (fun d _ => (hForm d b).symm)

/-- The outside squared-mass factor has only the incident annular occupation
and the mass of the original total sector after the full energy cut. -/
def installedPositionAnnularMass (n aCount : ℕ) (v : H.E) : ℝ :=
  let a := radius B.1
  let w := S.wave (1+(n+m)) (responseCalibrationRowCut S c r D v)
  (2 * c.hbar * (min 1 a⁻¹ * a) / r^2) * aCount * (sectorInner w w).re

/-- Factor the price of the installed row into the literal five-leg
form price and the two independent actual exterior annular prices. -/
theorem installedPositionRow_annular_le (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) (s t : ℕ) (x y : H.E)
    (hx : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {(s : ℝ)} x = x)
    (hy : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {(t : ℝ)} y = y)
    {C : ℝ} (hC : 0 ≤ C)
    (hMiddle :
      let P := responseCalibrationRowCut S c r D
      let mark := responseCalibrationPositionMark ω place
      ∀ d, ∀ᵐ b ∂volume, ‖installedPositionOutsideForm c B L r D ε S m hr.le place x y d b‖ ≤ C *
        (‖installedPositionOutside c B r S m (i+1) hr.le (mark (.inl 1)) (P x) d b‖ *
         ‖installedPositionOutside c B r S m (o+1) hr.le (mark (.inl 0)) (P y) d b‖)) :
    let mark := responseCalibrationPositionMark ω place
    ‖responseCalibrationPositionRow (m := m) S c r D ω K place x y‖ ≤
      (responseCalibrationMarkCost c (radius B.1) (mark (.inl 1)) *
        responseCalibrationMarkCost c (radius B.1) (mark (.inl 0))) *
      (C * Real.sqrt (installedPositionAnnularMass c B r D S m (i+1) s x) *
        Real.sqrt (installedPositionAnnularMass c B r D S m (o+1) t y)) := by
  intro mark
  let P := responseCalibrationRowCut S c r D
  let F := installedPositionOutsideForm c B L r D ε S m hr.le place x y
  obtain ⟨hI, hEq⟩ := installedPositionRow_eq_outsideForm c B L r D ε S m hL hr place x y
  rw [hEq]
  exact (responseCalibration_integrateMarkedOutsidePair S (i+1+m) (o+1+m) s t c
    (radius_pos B.1) hr (unitBand_measurable j) (P x) (P y) (mark (.inl 1)) (mark (.inl 0))
    (responseCalibration_rowCut_preserves_count S c r D (responseCalibration_outsideAnnulus_measurable _) s x hx)
    (responseCalibration_rowCut_preserves_count S c r D (responseCalibration_outsideAnnulus_measurable _) t y hy)
    hC (fun d => (hI d).aestronglyMeasurable) hMiddle).2

end QG.Scalar.Scattering.ParticleCalibration
