import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Spectral.Calculus

/-! The pointwise enclosure of the full row price and the bounded graph of
its ambient spectral multiplication on the canonical rows. -/

noncomputable section
open MeasureTheory
open scoped Classical BigOperators
open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding.MarkerRows (sectionWave_witness)
open QG.Scalar.Binding.RowTablePrice (tablePrice tablePrice_eq_residual sectionWave_eq_cut)
open QG.Scalar.Binding.RowTableSpectrum (sectors CutsRow rowSubmodule rowSubmodule_coe cut_fixes_row_of_cut)
open QG.Scalar.Binding.RowProjections (row rowRange rowBeforeStart)

namespace QG.Scalar.Binding.RowTableBlocks

variable {c : Constants} {radius : Radius} (p : Body.Calibration radius) (x : Realized c)

/-- The canonical spectral window of a table block at fourth-power scale. -/
def window (m : ℕ) : Set ℝ :=
  Set.Icc (scale m - 8 * (scale m) ^ (3 / 4 : ℝ)) (4 * scale m)

theorem measurableSet_window (m : ℕ) : MeasurableSet (window m) := measurableSet_Icc

private theorem margin_le_scale {m : ℕ} (hm : 1024 ≤ m) :
    8 * (scale m) ^ (3 / 4 : ℝ) ≤ scale m := by
  have hp : (scale m) ^ (3 / 4 : ℝ) = (m : ℝ) ^ 3 := by
    rw [scale, ← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg m),
      show (↑(4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  have h8 : (8 : ℝ) ≤ m := by exact_mod_cast (show 8 ≤ m by omega)
  rw [hp, scale, show (m : ℝ) ^ 4 = (m : ℝ) ^ 3 * m from pow_succ _ 3, mul_comm (8 : ℝ)]
  exact mul_le_mul_of_nonneg_left h8 (by positivity)

private theorem residual_price_mem_window {m n : ℕ} (hm : 1024 ≤ m) {copy hard : Bool}
    {q : Space3} {k : Shell n} {σ : Spins n}
    (hr : Body.row p c (scale m) copy hard q k σ) : Body.price p c (scale m) hard k ∈ window m := by
  let a := scale m
  let l := Body.bandSum c k (Body.low a)
  have ha : 0 ≤ a := by unfold a scale; positivity
  have hlow : 0 ≤ l := by
    unfold l Body.bandSum
    apply Finset.sum_nonneg
    intro i _
    split_ifs with hi
    · exact hi.1.le
    · exact le_rfl
  have hl : 0 ≤ (if hard then l else 0) := by
    split
    · exact hlow
    · exact le_rfl
  have hu : (if hard then l else 0) ≤ 2 * a := by
    cases hard with
    | false => exact mul_nonneg (by norm_num) ha
    | true =>
        have hcap : l ≤ (if copy then 2 * a else a / 3) := hr.2.2.2.2.2.2.2.1
        cases copy with
        | false => exact hcap.trans (show a / 3 ≤ 2 * a by linarith)
        | true => exact hcap
  have hrow : |Body.price p c a hard k - (if hard then l else 0) - a| ≤ 8 * a ^ (3 / 4 : ℝ) :=
    hr.2.2.2.1
  have ⟨hlo, hhi⟩ := abs_le.mp hrow
  have hmargin : 8 * a ^ (3 / 4 : ℝ) ≤ a := margin_le_scale hm
  change a - 8 * a ^ (3 / 4 : ℝ) ≤ Body.price p c a hard k ∧ Body.price p c a hard k ≤ 4 * a
  constructor <;> linarith

/-- A nonzero section, for any price set and spin label, has full-tuple
price in the prescribed block window. -/
theorem tablePrice_mem_window {m n : ℕ} (hm : 1024 ≤ m) {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (h : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) : tablePrice p c m w ∈ window m := by
  obtain ⟨τ, hmarker, hrow, _⟩ := sectionWave_witness p h
  rw [tablePrice_eq_residual p c hm τ (fun i => (hmarker i).2) hrow]
  exact residual_price_mem_window p hm hrow

private theorem sectionWave_window {m : ℕ} (hm : 1024 ≤ m) (copy hard : Bool)
    {n : ℕ} (g : Space3 → Sector n) :
    Body.sectionWave p x (scale m) copy hard (window m) g =
      Body.sectionWave p x (scale m) copy hard Set.univ g := by
  funext w σ
  rw [sectionWave_eq_cut p c hm copy hard (window m) g w σ]
  by_cases h : Body.sectionWave p x (scale m) copy hard Set.univ g w σ = 0
  · simp only [h, ite_self]
  · rw [ite_eq_left (tablePrice_mem_window p x hm h)]

/-- Filtering the generators by the block window leaves the entire row. -/
theorem rowSpan_window {m : ℕ} (hm : 1024 ≤ m) (copy : Bool) :
    rowSpan x p m copy (window m) = rowSpan x p m copy Set.univ := by
  simp only [rowSpan, sectionWave_window p x hm copy]

/-- The table spectral window fixes the full row projection for any
observable whose section cuts agree there. -/
theorem cut_window_row (A : QG.Boson.ShellObservable ℝ) {first m : ℕ} (hm : 1024 ≤ m)
    (hf : first ≤ m) (copy : Bool) (hcut : CutsRow p x A m copy) :
    (A.spectral (sectors x)).P (window m) * row x p first m copy = row x p first m copy := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : row x p first m copy v ∈ rowSubmodule p x m copy (window m) := by
    change row x p first m copy v ∈ (rowSubmodule p x m copy (window m) : Set x.H.E)
    rw [rowSubmodule_coe, rowSpan_window p x hm copy, ← rowRange x p first m hf copy]
    exact ⟨v, rfl⟩
  exact cut_fixes_row_of_cut p x hcut (measurableSet_window m) hv

/-- The table price restricted to the block window and extended by zero. -/
def blockSymbol (m : ℕ) : ℝ → ℂ := (window m).indicator freq

private theorem blockSymbol_bound {m : ℕ} (hm : 1024 ≤ m) (e : ℝ) :
    ‖blockSymbol m e‖ ≤ 4 * scale m := by
  by_cases he : e ∈ window m
  · have he0 : 0 ≤ e := (sub_nonneg.mpr (margin_le_scale hm)).trans he.1
    rw [blockSymbol, Set.indicator_of_mem he, freq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
    exact he.2
  · rw [blockSymbol, Set.indicator_of_notMem he, norm_zero]
    unfold scale
    positivity

theorem blockSymbol_bb {m : ℕ} (hm : 1024 ≤ m) : IsBoundedBorel (blockSymbol m) :=
  ⟨freqMeas.indicator (measurableSet_window m), 4 * scale m, blockSymbol_bound hm⟩

theorem bounded_blockSymbol_norm {H : Hilbert} (B : Spectrum H) {m : ℕ} (hm : 1024 ≤ m) :
    ‖B.bounded (blockSymbol m)‖ ≤ 4 * scale m :=
  boundedNorm B (blockSymbol_bb hm) (by unfold scale; positivity) (blockSymbol_bound hm)

/-- The bounded symbol gives the actual table graph on every vector cut to
the window, for any ambient spectrum. -/
theorem graph_window {H : Hilbert} (B : Spectrum H) {m : ℕ} (hm : 1024 ≤ m) (v : H.E) :
    Graph B.operator (B.P (window m) v) (B.bounded (blockSymbol m) v) := by
  have he : freq * ind (window m) = blockSymbol m := by
    ext e
    by_cases he : e ∈ window m <;> simp [ind, blockSymbol, he]
  have hbb : IsBoundedBorel (freq * ind (window m)) := he.symm ▸ blockSymbol_bb hm
  change Graph (B.mult freq) (B.P (window m) v) (B.bounded (blockSymbol m) v)
  simpa only [boundedInd B (measurableSet_window m), he] using
    multOnBounded B freqMeas (indBB (measurableSet_window m)) hbb v

/-- The bounded block on the field space, applied after selecting both
copy rows at this scale. -/
def tableBlock (B : Spectrum x.H) (first m : ℕ) : Op x.H :=
  B.bounded (blockSymbol m) * (row x p first m false + row x p first m true)

/-- On a single canonical copy row the actual ambient table operator is
its bounded block multiplier. -/
theorem graph_row (A : QG.Boson.ShellObservable ℝ) {first m : ℕ} (hm : 1024 ≤ m)
    (hf : first ≤ m) (copy : Bool) (hcut : CutsRow p x A m copy) (v : x.H.E) :
    Graph (Spectrum.operator (A.spectral (sectors x))) (row x p first m copy v)
      ((A.spectral (sectors x)).bounded (blockSymbol m) (row x p first m copy v)) := by
  have h := graph_window (A.spectral (sectors x)) hm (row x p first m copy v)
  rw [show (A.spectral (sectors x)).P (window m) (row x p first m copy v) = row x p first m copy v from
    congrArg (fun T : Op x.H => T v) (cut_window_row p x A hm hf copy hcut)] at h
  exact h

/-- The graph equation of `BindingRanges.Compression.tableGraph`, including
scales below the floor where both row projections vanish. -/
theorem tableGraph (A : QG.Boson.ShellObservable ℝ) {first : ℕ} (hfirst : 1024 ≤ first)
    (hcut : ∀ m ≥ first, ∀ copy, CutsRow p x A m copy) (m : ℕ) (v : x.H.E) :
    Graph (Spectrum.operator (A.spectral (sectors x))) ((row x p first m false + row x p first m true) v)
      (tableBlock p x (A.spectral (sectors x)) first m v) := by
  let B := A.spectral (sectors x)
  by_cases hf : first ≤ m
  · have hm := hfirst.trans hf
    let u := (row x p first m false + row x p first m true) v
    have hfix (copy : Bool) : B.P (window m) (row x p first m copy v) = row x p first m copy v :=
      congrArg (fun T : Op x.H => T v) (cut_window_row p x A hm hf copy (hcut m hf copy))
    have hu : B.P (window m) u = u := by
      change B.P (window m) (row x p first m false v + row x p first m true v) =
        row x p first m false v + row x p first m true v
      rw [map_add, hfix false, hfix true]
    have h := graph_window B hm u
    rw [hu] at h
    exact h
  · simp only [tableBlock, rowBeforeStart x p first m (Nat.lt_of_not_ge hf), add_zero, mul_zero, zero_apply]
    exact ⟨Submodule.zero_mem _, LinearPMap.map_zero _⟩

end QG.Scalar.Binding.RowTableBlocks
