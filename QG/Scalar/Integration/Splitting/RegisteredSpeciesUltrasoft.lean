import QG.Scalar.Integration.Splitting.RegisteredSpeciesInstallation
import QG.Scalar.Fields.Occupation.ScalarConversionOuter

/-! Exact fixation on occupied ultrasoft columns for the installed
two-species conversion. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Recognition (bbMul)
open RegisteredSplitting RegisteredSpeciesCompression
open RegisteredConversionGate RegisteredConversionRow RegisteredConversionWindow
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private occupied_soft_body_cap occupied_soft_square_le occupied_soft_multiplier
  from QG.Scalar.Fields.Occupation.OccupiedSoft
open private row_zero_of_rightGate from QG.Scalar.Integration.Splitting.RegisteredConversionRow

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {t : ℝ} {v : completedHilbert.E}

private theorem gate_zero_ultrasoft (j : ℕ) {price : ℝ}
    (hPrice : t * (t ^ 4)⁻¹ ≤ price)
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    gate c (r j) price v = 0 := by
  apply completedSectors.ext
  intro n
  filter_upwards [gate_wave c (r j) price n v, wave_zero completedSectors n, hv n]
    with k hGate hZero hSoft
  change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hZero
  rw [hGate, hZero]
  split
  · rename_i hEligible
    by_contra hNonzero
    obtain ⟨hCap, hLeg⟩ := hSoft hNonzero
    exact hEligible.2.2.2.1.not_ge
      ((occupied_soft_square_le (occupied_soft_body_cap hCap) hLeg).trans hPrice)
  · rfl

private theorem row_zero_ultrasoft (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert)
    (hPrice : r j ≤ 4 * t → t * (t ^ 4)⁻¹ ≤ (stage j : ℝ) ^ (-(3 / 4) : ℝ))
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    row c s stage j L K v = 0 := by
  by_cases hWindow : r j ≤ 4 * t
  · have hGate {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
        gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ)) ((base c).F.energy.bounded f v) = 0 :=
      gate_zero_ultrasoft j (hPrice hWindow)
        (occupied_soft_multiplier (x := base c) completedSectors rfl hf hv)
    exact row_zero_of_rightGate c s stage j L K v (hGate (wide_borel c j))
      (hGate (bbMul (narrow_borel c s j) (narrow_borel c s j)))
  · have hBelow : c.mass * t < c.mass * r j / 4 := by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left (by linarith only [lt_of_not_ge hWindow]) (mass_pos c)
    exact row_zero_of_boundedEnergy s stage j L K hBelow (hv.boundedEnergy completedSectors rfl)

private theorem compression_zero_ultrasoft (D : PairDyads) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) (first stop : ℕ)
    (hPrice : ∀ j ≥ first, r j ≤ 4 * t →
      t * (t ^ 4)⁻¹ ≤ (stage j : ℝ) ^ (-(3 / 4) : ℝ))
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    compression D c s stage ha L A first stop v = 0 := by
  rw [compression_apply, Finset.sum_eq_zero, map_zero]
  intro j hj
  exact row_zero_ultrasoft s stage j (L j) _
    (hPrice j (Finset.mem_Ico.mp hj).1)
    (OccupiedSoftColumn.energyProjection (x := base c) completedSectors rfl hA hv)

/-- The installed forward and inverse maps fix an ultrasoft column if
the stage price dominates its small square at every retained window it can meet. -/
theorem Installed.ultrasoft (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) {B : ℝ} (first : ℕ)
    {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    {t : ℝ} {v : completedHilbert.E}
    (hPrice : ∀ j ≥ first, r j ≤ 4 * t →
      t * (t ^ 4)⁻¹ ≤ (stage j : ℝ) ^ (-(3 / 4) : ℝ))
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    V v = v ∧ V.symm v = v := by
  obtain ⟨G, U, C, hU, rfl, hGraph, hOff, hOn⟩ := h
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hProjected {A : Set ℝ} (hA : MeasurableSet A) :
      OccupiedSoftColumn (x := base c) c completedSectors t ((base c).F.energy.P A v) :=
    OccupiedSoftColumn.energyProjection (x := base c) completedSectors rfl hA hv
  refine outerDyadic_fixed_of_bounded hB (Kslab D c s stage ha L B first)
    (Kfull D c s stage ha L B first) (Kdiag D c s stage ha L B first)
    hU (-1 / c.hbar) hGraph hOff hOn v ?_ ?_ ?_
  · exact fun j => compression_zero_ultrasoft D s stage ha L (hI j) first
      (last c B first j) hPrice (hProjected (hI j))
  · exact fun j => compression_zero_ultrasoft D s stage ha L (hJ j) first
      (last c B first j) hPrice (hProjected (hJ j))
  · intro j
    have hPiece i := compression_zero_ultrasoft D s stage ha L ((hJ j).inter (hI i)) first
      (last c B first j) hPrice (hProjected (hJ j))
    exact (add_apply ..).trans
      ((congrArg₂ (· + ·) (hPiece j) (hPiece (j + 1))).trans (zero_add _))

/-- One sufficiently late first index for the given windows works uniformly
for all occupied ultrasoft columns and all the installed conversion data. -/
theorem eventually_ultrasoft (c : Constants) (W : Canonical.RadialDelay.Windows) :
    ∀ᶠ first : ℕ in atTop, ∀ (D : PairDyads) (s : Schedule) {a : ℝ} (ha : 0 < a)
      (L : ℕ → Op completedHilbert) {B : ℝ}, 0 < B →
      ∀ {V : Unitary completedHilbert completedHilbert},
        Installed D c s (fun j => W.stage (r j)) ha L B first V →
        ∀ {t : ℝ} {v : completedHilbert.E}, 1 ≤ t →
          OccupiedSoftColumn (x := base c) c completedSectors t v → V v = v ∧ V.symm v = v := by
  obtain ⟨A, _, hPrice⟩ := ScalarConversion.exists_outerStart W
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hStage : Tendsto (fun j : ℕ => W.stage (r j)) atTop atTop := W.unbounded.comp hr
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((hr.eventually_ge_atTop (4 * A)).and (hStage.eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop n] with first hFirst
  intro D s a ha L B hB V h t v _ hv
  refine Installed.ultrasoft D c s _ ha L first h hB ?_ hv
  intro j hj hWindow
  obtain ⟨hStart, hPositive⟩ := hn j (hFirst.trans hj)
  exact hPrice t (by linarith only [hStart, hWindow]) (r j) (by unfold r; positivity)
    hWindow hPositive

end QG.Scalar.Integration.RegisteredSpeciesBlocks
