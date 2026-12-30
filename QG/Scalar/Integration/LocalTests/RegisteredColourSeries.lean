import QG.Scalar.Integration.Splitting.RegisteredColourCompression
import Mathlib.Data.Nat.Log

/-! The literal outer colour series truncate exactly on every finite
energy core column. The common kernel is read at the input count bound. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open RegisteredConversionWindow (narrow wide narrow_borel wide_borel floor_of_le)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private reached_prefix_energy_eq from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private outerVisibleCarrierObservable outerVisibleCarrier_mem outerVisible_le_total
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outer_observable_zero_below from QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalFloor

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

private def dyadEnd (c : Constants) (d : ℝ) : ℕ :=
  (Nat.log 2 ⌈d / c.mass⌉₊).succ

/-- The common carrier needs a visible dyad no higher than the energy ceiling. -/
def commonIndices (c : Constants) (visible : ℕ) (d : ℝ) : Finset ℕ :=
  Finset.Ico visible (dyadEnd c d)

/-- The wide window has the lower edge at one quarter of its dyadic scale. -/
def subtractedIndices (c : Constants) (first : ℕ) (d : ℝ) : Finset ℕ :=
  Finset.Ico first (dyadEnd c (4 * d))

private theorem lt_mass_mul_r_of_dyadEnd (c : Constants) {d : ℝ} {j : ℕ}
    (hj : dyadEnd c d ≤ j) : d < c.mass * r j := by
  have hNat := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) ⌈d / c.mass⌉₊
  have hCast : (⌈d / c.mass⌉₊ : ℝ) < r (dyadEnd c d) := by
    unfold r dyadEnd
    exact_mod_cast hNat
  have hDyad : r (dyadEnd c d) ≤ r j := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have h := (div_lt_iff₀ (mass_pos c)).mp (((Nat.le_ceil _).trans_lt hCast).trans_le hDyad)
  simpa only [mul_comm] using h

/-- A common carrier term at the actual input count bound. -/
def commonTerm (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (K : ℕ → ℕ → Op completedHilbert)
    (n j : ℕ) (w : completedHilbert.E) : completedHilbert.E :=
  let D := outerVisibleCarrierProjection completedSectors c visible j stage
  D (K n j (D w))

/-- The two polarized orientations, with the original subtraction guard
and the same near, middle and difference operators. -/
def subtractedTerm (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (near middle T : ℕ → Op completedHilbert) (j : ℕ) (w : completedHilbert.E) : completedHilbert.E :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  let R (v : completedHilbert.E) := P (near j (middle j (T j (middle j (near j (P v))))))
  (1/2 : ℂ) •
    (E.bounded (fun e => narrow c s j e * narrow c s j e) (R (E.bounded (wide c j) w)) +
      E.bounded (wide c j) (R (E.bounded (fun e => narrow c s j e * narrow c s j e) w)))

private theorem energyProjection_bounded {c : Constants} {A : Set ℝ} (hA : MeasurableSet A)
    {d : ℝ} {u : completedHilbert.E} (hu : boundedEnergy (base c) d u) :
    boundedEnergy (base c) d ((base c).F.energy.P A u) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  change (E.P (Iic d) * E.P A) u = E.P A u
  rw [← E.inter _ _ measurableSet_Iic hA, inter_comm, E.inter _ _ hA measurableSet_Iic]
  exact congrArg (E.P A) hu

set_option backward.isDefEq.respectTransparency false in
private theorem commonTerm_zero {c : Constants} (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (n j : ℕ) {d : ℝ} (hd : d < c.mass * r j)
    {w : completedHilbert.E} (hw : boundedEnergy (base c) d w) :
    commonTerm c visible stage K n j w = 0 := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hw' : E.P (Iio (c.mass * r j)) w = w := by
    have hSub : Iic d ⊆ Iio (c.mass * r j) := fun e he => (mem_Iic.mp he).trans_lt hd
    calc
      E.P (Iio (c.mass * r j)) w = (E.P (Iio (c.mass * r j)) * E.P (Iic d)) w :=
        congrArg (E.P (Iio (c.mass * r j))) hw.symm
      _ = w := by
        rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hSub]
        exact hw
  have hD : outerVisibleCarrierProjection completedSectors c visible j stage w = 0 := by
    apply outer_observable_zero_below (x := base c) completedSectors rfl
      (outerVisibleCarrierObservable c visible j stage) _ hw'
    intro m k hk
    have hChosen := ((outerVisibleCarrier_mem c visible j stage k).mp hk).1
    rw [reached_prefix_energy_eq]
    exact mul_le_mul_of_nonneg_left (hChosen.1.2.trans (outerVisible_le_total c j k))
      (mass_pos c).le
  simp only [commonTerm, hD, map_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem subtractedTerm_zero {c : Constants} (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (near middle T : ℕ → Op completedHilbert) (j : ℕ) {d : ℝ} (hd : d < c.mass * r j / 4)
    {w : completedHilbert.E} (hw : boundedEnergy (base c) d w) :
    subtractedTerm c s visible stage near middle T j w = 0 := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  let R := P * near j * middle j * T j * middle j * near j * P
  have hFloor := floor_of_le (c := c) (j := j) le_rfl s
  have hZero := rareReturn_outer_conversion_kernel E (narrow_borel c s j) (wide_borel c j) R
    hd (fun e he => (hFloor e he).1) (fun e he => (hFloor e he).2) hw
  change (1/2 : ℂ) •
    (E.bounded (fun e => narrow c s j e * narrow c s j e) (R (E.bounded (wide c j) w)) +
      E.bounded (wide c j) (R (E.bounded (fun e => narrow c s j e * narrow c s j e) w))) = 0
  rw [hZero, smul_zero]

private theorem hasSum_Ico_of_tail_zero {H : Hilbert} (f : ℕ → H.E) (first last : ℕ)
    (hTail : ∀ j ≥ last, f j = 0) :
    HasSum (fun j => if first ≤ j then f j else 0) (∑ j ∈ Finset.Ico first last, f j) := by
  let g (j : ℕ) := if first ≤ j then f j else 0
  have hOff (j : ℕ) (hj : j ∉ Finset.Ico first last) : g j = 0 := by
    by_cases hFirst : first ≤ j
    · have hLate : last ≤ j := le_of_not_gt fun h => hj (Finset.mem_Ico.mpr ⟨hFirst, h⟩)
      exact (ite_eq_left hFirst).trans (hTail j hLate)
    · exact ite_eq_right hFirst
  have hSum : (∑ j ∈ Finset.Ico first last, g j) = ∑ j ∈ Finset.Ico first last, f j :=
    Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_Ico.mp hj).1
  exact hSum ▸ hasSum_sum_of_ne_finset_zero hOff

/-- Exact common series at any bounded energy, after the input compression. -/
theorem common_hasSum {c : Constants} (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {d : ℝ} {u : completedHilbert.E}
    (hu : boundedEnergy (base c) d u) :
    let w := (base c).F.energy.P A u
    HasSum (fun j => if visible ≤ j then commonTerm c visible stage K n j w else 0)
      (∑ j ∈ commonIndices c visible d, commonTerm c visible stage K n j w) :=
  hasSum_Ico_of_tail_zero _ visible (dyadEnd c d) fun j hj =>
    commonTerm_zero visible stage K n j (lt_mass_mul_r_of_dyadEnd c hj) (energyProjection_bounded hA hu)

/-- Exact subtracted series at any bounded energy, after the input compression. -/
theorem subtracted_hasSum {c : Constants} (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (near middle T : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) {d : ℝ} {u : completedHilbert.E}
    (hu : boundedEnergy (base c) d u) :
    let w := (base c).F.energy.P A u
    HasSum (fun j => if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0)
      (∑ j ∈ subtractedIndices c first d, subtractedTerm c s visible stage near middle T j w) := by
  refine hasSum_Ico_of_tail_zero _ first (dyadEnd c (4 * d)) fun j hj => ?_
  have hLate := lt_mass_mul_r_of_dyadEnd c hj
  exact subtractedTerm_zero s visible stage near middle T j (by linarith only [hLate])
    (energyProjection_bounded hA hu)

/-- The graph of the literal two series on the jointly finite core.
The same energy projection surrounds both series. -/
def GraphReadback (c : Constants) (s : Schedule) (G : Spectrum completedHilbert)
    (A : Set ℝ) (visible first : ℕ) (stage : ℕ → ℕ) (K : ℕ → ℕ → Op completedHilbert)
    (near middle T : ℕ → Op completedHilbert) : Prop :=
  ∀ (d n : ℕ) (u : completedHilbert.E), boundedEnergy (base c) d u → finiteCount (base c) n u →
    let E : Spectrum completedHilbert := (base c).F.energy
    let w := E.P A u
    Graph G.operator u (E.P A
      ((∑' j, if visible ≤ j then commonTerm c visible stage K n j w else 0) +
        ∑' j, if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0))

set_option backward.isDefEq.respectTransparency false in
/-- The literal core graph provides the finite compression readback,
with cutoffs determined just by the input energy ceiling. -/
theorem GraphReadback.readback {c : Constants} {s : Schedule} {G : Spectrum completedHilbert}
    {A : Set ℝ} {visible first : ℕ} {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert}
    {near middle T : ℕ → Op completedHilbert}
    (hRead : GraphReadback c s G A visible first stage K near middle T) (hA : MeasurableSet A) :
    ColourCompressionReadback c G A visible stage
      (fun d => commonIndices c visible d) (fun d => subtractedIndices c first d)
      r (fun j => (stage j : ℝ)^(-(3/4) : ℝ)) K near middle T (narrow c s) (wide c) := by
  intro d n u hu hn
  let E : Spectrum completedHilbert := (base c).F.energy
  let w := E.P A u
  have hGraph := hRead d n u hu hn
  change Graph G.operator u (E.P A
    ((∑' j, if visible ≤ j then commonTerm c visible stage K n j w else 0) +
      ∑' j, if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0)) at hGraph
  have hCommon : (∑' j, if visible ≤ j then commonTerm c visible stage K n j w else 0) =
      ∑ j ∈ commonIndices c visible d, commonTerm c visible stage K n j w :=
    (common_hasSum visible stage K n hA hu).tsum_eq
  have hSubtracted :
      (∑' j, if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0) =
        ∑ j ∈ subtractedIndices c first d, subtractedTerm c s visible stage near middle T j w :=
    (subtracted_hasSum s visible first stage near middle T hA hu).tsum_eq
  rw [hCommon, hSubtracted] at hGraph
  exact hGraph

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
