import QG.Scalar.Integration.Splitting.RegisteredConversionRow
import QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion
import QG.Scalar.Integration.Splitting.RegisteredConversionWindow
import QG.Scalar.Fields.Operators.PlateauFit

/-! The exact bounded-interval compression of the two-species outer conversion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace QG.Scalar.Integration.RegisteredSpeciesCompression

open ScalarModel ScalarModel.BH Boson Boson.Removal Fields Recognition Scattering
open RegisteredConversionRow RegisteredSplitting
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private boundedEnergy_energyProjection from QG.Scalar.Integration.Splitting.RegisteredConversionRow

set_option autoImplicit false

abbrev PairDyads := ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2)

variable (D : PairDyads)

private abbrev energy (c : Constants) : Spectrum completedHilbert := (base c).F.energy

/-- The row with both physical conversions and all its spectator sectors. -/
def speciesRow (c : Constants) (s : Schedule) (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (L : ℕ → Op completedHilbert) (j : ℕ) : Op completedHilbert :=
  row c s stage j (L j)
    (RegisteredSpeciesConversion.stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))

/-- Both energy projections surround the sum from the registered first dyad
to the exclusive upper index. -/
def compression (c : Constants) (s : Schedule) (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (L : ℕ → Op completedHilbert) (A : Set ℝ) (first last : ℕ) : Op completedHilbert :=
  let P := (energy c).P A
  P * (∑ j ∈ Finset.Ico first last, speciesRow D c s stage ha L j) * P

theorem compression_apply (c : Constants) (s : Schedule) (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (L : ℕ → Op completedHilbert) (A : Set ℝ) (first last : ℕ) (v : completedHilbert.E) :
    let P := (energy c).P A
    compression D c s stage ha L A first last v =
      P (∑ j ∈ Finset.Ico first last, speciesRow D c s stage ha L j (P v)) := by
  simp only [compression, mul_apply_eq_comp, _root_.sum_apply]

/-- One strict upper index works for all later dyads, independently of the
position operation, the conversion scale and the spectators. -/
theorem exists_last (c : Constants) (d : ℝ) (first : ℕ) :
    ∃ last > first, ∀ j ≥ last, d < c.mass * r j / 4 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨last, hLast⟩ := eventually_atTop.1 (hr.eventually_ge_atTop (4 * (d + 1) / c.mass))
  refine ⟨max (first + 1) last, (Nat.lt_succ_self first).trans_le (le_max_left ..), ?_⟩
  intro j hj
  have h := (div_le_iff₀ (mass_pos c)).1 (hLast j ((le_max_right ..).trans hj))
  linarith only [h, mul_comm (r j) c.mass]

private theorem speciesRow_zero_after_projection {c : Constants} (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) {d : ℝ} (hAd : A ⊆ Iic d)
    {j : ℕ} (hd : d < c.mass * r j / 4) (v : completedHilbert.E) :
    speciesRow D c s stage ha L j ((energy c).P A v) = 0 :=
  row_zero_of_boundedEnergy s stage j (L j) _ hd
    (outer_projection_of_subset (energy c) hA measurableSet_Iic hAd v)

theorem compressedRow_zero_of_late {c : Constants} (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) {d : ℝ} (hAd : A ⊆ Iic d)
    {j : ℕ} (hd : d < c.mass * r j / 4) :
    (energy c).P A * speciesRow D c s stage ha L j * (energy c).P A = 0 := by
  ext v : 1
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    speciesRow_zero_after_projection D s stage ha L hA hAd hd v, map_zero,
    zero_apply]

/-- The compressed two-species series from the first dyad is exactly the displayed finite sum. -/
theorem compression_hasSum {c : Constants} (s : Schedule) (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (L : ℕ → Op completedHilbert) {A : Set ℝ} (hA : MeasurableSet A)
    {d : ℝ} (hAd : A ⊆ Iic d) (first last : ℕ) (hLast : ∀ j ≥ last, d < c.mass * r j / 4) :
    HasSum (fun j => if first ≤ j then (energy c).P A * speciesRow D c s stage ha L j * (energy c).P A
      else 0) (compression D c s stage ha L A first last) := by
  let term (j : ℕ) : Op completedHilbert :=
    if first ≤ j then (energy c).P A * speciesRow D c s stage ha L j * (energy c).P A else 0
  have hOff (j : ℕ) (hj : j ∉ Finset.Ico first last) : term j = 0 := by
    by_cases hFirst : first ≤ j
    · have hLate : last ≤ j := le_of_not_gt (fun h => hj (Finset.mem_Ico.mpr ⟨hFirst, h⟩))
      exact (ite_eq_left hFirst).trans (compressedRow_zero_of_late D s stage ha L hA hAd (hLast j hLate))
    · exact ite_eq_right hFirst
  have hSum : (∑ j ∈ Finset.Ico first last, term j) = compression D c s stage ha L A first last := by
    rw [compression, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_Ico.mp hj).1
  exact hSum ▸ hasSum_sum_of_ne_finset_zero hOff

theorem signedCompression_selfAdjoint (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) (hL : ∀ j, IsSelfAdjoint (L j))
    {A : Set ℝ} (hA : MeasurableSet A) (first last : ℕ) (σ : ℝ) :
    IsSelfAdjoint ((σ : ℂ) • compression D c s stage ha L A first last) := by
  have hP : IsSelfAdjoint ((energy c).P A) := (energy c).symm A hA
  have hRow (j : ℕ) : IsSelfAdjoint (speciesRow D c s stage ha L j) := by
    unfold speciesRow
    rw [IsSelfAdjoint, row_star, (hL j).star_eq,
      (RegisteredSpeciesConversion.stageFockHamiltonian_selfAdjoint D c
        (completedSectors.fock c.hbar) ha (r j)).star_eq]
  have hSum : IsSelfAdjoint (∑ j ∈ Finset.Ico first last, speciesRow D c s stage ha L j) := by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun j _ => (hRow j).star_eq
  simp only [IsSelfAdjoint, compression, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_mul, hP.star_eq, hSum.star_eq, mul_assoc]

/-- The signed bounded compression has its own spectrum with the full operator graph. -/
theorem exists_compressionSpectrum (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) (hL : ∀ j, IsSelfAdjoint (L j))
    {A : Set ℝ} (hA : MeasurableSet A) (first last : ℕ) (σ : ℝ) :
    ∃ G : Spectrum completedHilbert,
      G.operator = everywhere ((σ : ℂ) • compression D c s stage ha L A first last) := by
  obtain ⟨G, hG, _⟩ := boundedSelfAdjointSpectrum _
    (signedCompression_selfAdjoint D c s stage ha L hL hA first last σ)
  exact ⟨G, hG⟩

/-- The full finite-compression readback gives all three zero graph tests on
the same spectrum. No limit of finite-core graphs is needed here. -/
theorem compression_kernels (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) (first last : ℕ) (σ : ℝ)
    (G : Spectrum completedHilbert)
    (hG : G.operator = everywhere ((σ : ℂ) • compression D c s stage ha L A first last))
    {B₀ : ℝ} (hB₀ : B₀ ∈ Ioo 0 (c.mass * r first / 4)) :
    (∀ v, finiteCount (base c) 4 v → Graph G.operator v 0) ∧
    (∀ (d : ℕ) v, HighLegs c v → boundedEnergy (base c) (d : ℝ) v → finiteCount (base c) d v →
      Graph G.operator v 0) ∧
    (∀ v, (energy c).P (Iio B₀) v = v → Graph G.operator v 0) := by
  have hGraph (v : completedHilbert.E)
      (hRow : ∀ j ∈ Finset.Ico first last,
        speciesRow D c s stage ha L j ((energy c).P A v) = 0) : Graph G.operator v 0 := by
    rw [hG, everywhereGraph, _root_.smul_apply, compression_apply, Finset.sum_eq_zero hRow,
      map_zero, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact hGraph v fun j _ =>
      row_zero_of_finiteCount s stage j (L j) _
        (outer_energy_project_finiteCount (x := base c) hA hv)
  · intro _ v hv _ _
    exact hGraph v fun j _ =>
      row_zero_of_highLegs s stage j (L j) _ (hv.energyProjection hA)
  · intro v hv
    have hSmall : boundedEnergy (base c) B₀ v := by
      change (energy c).P (Iic B₀) v = v
      rw [← hv]
      exact outer_projection_of_subset (energy c) measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self v
    have hCut := boundedEnergy_energyProjection (c := c) hA hSmall
    apply hGraph v
    intro j hj
    have hScale : r first ≤ r j :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Ico.mp hj).1
    have hFloor : c.mass * r first / 4 ≤ c.mass * r j / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (mass_pos c).le) (by norm_num)
    exact row_zero_of_boundedEnergy s stage j (L j) _ (hB₀.2.trans_le hFloor) hCut

section TTPlateau

open RegisteredSpeciesConversion
open Fields.ScalarConversion (annulus lowBand stageWeight)

/-- The fixed-label plateau has the full incident band and both daughter annuli. -/
theorem tt_plateau_on_window {c : Constants} {a B : ℝ} {j : ℕ} (ha : 0 < a)
    (h : RegisteredConversionWindow.Window c a B j) :
    stageWeight B j = 1 ∧
    pairSourceRegion c a B j = {p | p.2 0 ≠ sc ∧ p.1 0 ∈ lowBand a j} ∧
    pairTargetRegion c a B j = {p | ∀ i, p.2 i ≠ sc ∧ p.1 i ∈ annulus a j} ∧
    (∀ u, stagePairTransfer D c a B (pairSourceCut c a B j u) = pairDyad D c a B j u) := by
  refine ⟨h.weight, ?_, ?_, ?_⟩
  · unfold pairSourceRegion
    rw [h.band]
  · ext p
    constructor
    · intro hp i
      exact ⟨(hp i).1, (hp i).2.1⟩
    · intro hp i
      exact ⟨(hp i).1, (hp i).2, h.outgoing (hp i).2⟩
  · intro u
    simpa only [h.weight, one_smul] using
      stagePairTransfer_onDyad D c ha (zero_le_one.trans h.stage_one_le) j u

theorem eventually_tt_plateau (c : Constants) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∀ᶠ B : ℝ in atTop, stageWeight B j = 1 ∧
      pairSourceRegion c a B j = {p | p.2 0 ≠ sc ∧ p.1 0 ∈ lowBand a j} ∧
      pairTargetRegion c a B j = {p | ∀ i, p.2 i ≠ sc ∧ p.1 i ∈ annulus a j} ∧
      (∀ u, stagePairTransfer D c a B (pairSourceCut c a B j u) = pairDyad D c a B j u) := by
  obtain ⟨B₀, _, hTail⟩ := RegisteredConversionWindow.commonStage c ha {j}
  filter_upwards [eventually_ge_atTop B₀] with B hB
  exact tt_plateau_on_window D ha (hTail B hB j (Finset.mem_singleton_self j))

end TTPlateau

end QG.Scalar.Integration.RegisteredSpeciesCompression
