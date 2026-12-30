import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickExpansion
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularOutsideForm

/-! Identify the literal installed matrix once its coefficient is expanded in L². -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry
open private rawActiveCut rawActiveCut_finite from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds
open private wickMiddleFunctional from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickExpansion

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

private theorem bounded_memLp_of_support {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {W : Set Z} (hW : MeasurableSet W) (hFinite : μ W < ⊤)
    {K : Z → ℂ} {C : ℝ} (hK : Measurable K) (hNorm : ∀ z, ‖K z‖ ≤ C)
    (hSupport : ∀ z, K z ≠ 0 → z ∈ W) : MemLp K 2 μ := by
  let _ : IsFiniteMeasure (μ.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hFinite⟩
  have hInd : W.indicator K = K := by
    funext z
    by_cases hz : z ∈ W
    · exact indicator_of_mem hz _
    · exact (indicator_of_notMem hz _).trans (not_ne_iff.mp
        (fun h => hz (hSupport z h))).symm
  rw [← hInd, memLp_indicator_iff_restrict hW.nullMeasurableSet]
  exact MemLp.of_bound hK.aestronglyMeasurable C (ae_of_all _ hNorm)

private theorem bounded_section_memLp {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure Z} {W : Set Z} (hW : MeasurableSet W) (hFinite : μ W < ⊤)
    (F : X × Z → ℂ) {C : ℝ} (hF : Measurable F)
    (hNorm : ∀ z, ‖F z‖ ≤ C) (hSupport : ∀ z, F z ≠ 0 → z.2 ∈ W)
    (b : X) : MemLp (fun z => F (b,z)) 2 μ :=
  bounded_memLp_of_support hW hFinite (hF.comp (measurable_const.prodMk measurable_id))
    (fun z => hNorm (b,z)) (fun z hz => hSupport (b,z) hz)

private def installedMiddleCoefficient (mark : Fin 5 → Option Bool) (b : Space3) :
    Modes (o+1) × Modes (i+1) → ℂ :=
  fun z => installedPositionMiddleKernel c B L r ε mark b z.1 z.2

/-- The exact marked installed coefficient is square integrable on the two
original active mode lists, before attaching any spectator measure. -/
theorem installedPositionMiddleKernel_memLp (hL : 0 < L) (hr : r ≠ 0)
    (mark : Fin 5 → Option Bool) (b : Space3) :
    MemLp (installedMiddleCoefficient c B L r ε mark b) 2 ((dm (o+1)).prod (dm (i+1))) := by
  let U := rawActiveCut j (o+1)
  let V := rawActiveCut j (i+1)
  have hU : MeasurableSet U := measurable_fst (trialLegSet_measurable (unitBand_measurable j) (o+1))
  have hV : MeasurableSet V := measurable_fst (trialLegSet_measurable (unitBand_measurable j) (i+1))
  have hFinite : ((dm (o+1)).prod (dm (i+1))) (U ×ˢ V) < ⊤ := (prod_prod U V).trans_lt
    (ENNReal.mul_lt_top (rawActiveCut_finite j (o+1)) (rawActiveCut_finite j (i+1)))
  rcases installedPositionMiddleKernel_bounds c B L r ε hL hr with ⟨C, _, hMeas, hNorm, hSupport⟩
  exact bounded_section_memLp (hU.prod hV) hFinite
    (fun z : Space3 × (Modes (o+1) × Modes (i+1)) =>
      installedPositionMiddleKernel c B L r ε mark z.1 z.2.1 z.2.2)
    (hMeas mark) (fun z => hNorm mark z.1 z.2.1 z.2.2)
    (fun z hz => hSupport mark z.1 z.2.1 z.2.2 hz) b

def installedPositionMiddleLp (hL : 0 < L) (hr : r ≠ 0)
    (mark : Fin 5 → Option Bool) (b : Space3) : Lp ℂ 2 ((dm (o+1)).prod (dm (i+1))) :=
  (installedPositionMiddleKernel_memLp c B L r ε hL hr mark b).toLp
    (installedMiddleCoefficient c B L r ε mark b)

/-- Transfer an L² expansion of the installed middle coefficient to the
original divided Wick words. The endpoints may already carry the original
energy and count cuts and the exterior removals. -/
theorem installedPositionMiddleForm_hasSum_wick {J : Type*} {I : J → Type*}
    {H : Hilbert} (S : Sectors H) (m : ℕ)
    (e : ∀ a, I a → Amp) (he : ∀ a z, Amplitude (e a z))
    (P : Fin (i+1) → J) (Q : Fin (o+1) → J)
    (coef : (∀ t, I (Q t)) × (∀ t, I (P t)) → ℂ)
    (hL : 0 < L) (hr : r ≠ 0) (mark : Fin 5 → Option Bool) (b : Space3)
    (x y : H.E)
    (h : HasSum (fun w => coef w • responseCalibrationWickKernel e he r
      (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩))
      (installedPositionMiddleLp c B L r ε hL hr mark b)) :
    HasSum (responseCalibrationIndexedWickTerm S e he P Q m r coef x y)
      (installedPositionMiddleForm c B L r ε S m mark b x y) := by
  have hSum := responseCalibration_wickMiddleFunctional_hasSum e he S m x y r P Q coef h
  have hEq : wickMiddleFunctional S m x y (installedPositionMiddleLp c B L r ε hL hr mark b) =
      installedPositionMiddleForm c B L r ε S m mark b x y :=
    responseCalibration_wickMiddleFunctional_apply S m x y
      (installedPositionMiddleKernel_memLp c B L r ε hL hr mark b)
  exact hEq ▸ hSum

end QG.Scalar.Scattering.ParticleCalibration
