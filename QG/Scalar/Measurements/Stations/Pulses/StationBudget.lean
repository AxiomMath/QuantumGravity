import QG.Scalar.Measurements.Stations.Pulses.StationPulsePrices
import QG.Scalar.Measurements.Stations.Pulses.StationIncoming
import QG.Scalar.Measurements.Survey.Estimation.OccupiedPilotAllowance

/-! Single-cap station prices from geometric widths, level spacings and actual arm profiles. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Canonical.StationSources
  Recognition Witness Spectral
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

private theorem drive_le_of_width {σ M a d g : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hσ : 0 < σ) (hg : 0 ≤ g)
    (ha : 0 < a) (hd : 0 < d) (width : a / d ≤ 2 * σ) :
    2 * g * c.hbar * M / (L * σ) ≤ 4 * M * (c.hbar / L * (g * (d / a))) := by
  have h : 1 / σ ≤ 2 * (d / a) := by
    rw [div_le_iff₀ hd] at width
    field_simp
    linarith only [width]
  calc
    _ = (2 * g * c.hbar * M / L) * (1 / σ) := by ring
    _ ≤ (2 * g * c.hbar * M / L) * (2 * (d / a)) :=
      mul_le_mul_of_nonneg_left h (by positivity [c.quantum])
    _ = _ := by ring

/-- The terms in order are the two initial stocks, the simultaneous write,
all receiving groups and the six pilot arms. The design bound R is fixed
before the installation cap C. -/
def stationPriceCap (R M : ℝ) : ℝ :=
  10 * R ^ 3 + 20 * M * R ^ 3 + 20 * M * R ^ 2 + R

private theorem station_reserve (W : Writer w S P A E β L C) (D : Reader w S A T)
    (hL : 0 < L) (hb : 0 < b) (hN : 0 < N) {R M p : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (rows : (A.layout.rows : ℝ) ≤ R * N) (columns : (k.cols : ℝ) * k.s ≤ R * (N : ℝ) ^ 2)
    (writeWidth : (k.s : ℝ) * b / (R * N * k.m) ≤ 2 * W.σ)
    (readWidth : (k.s : ℝ) * b / (R * (N : ℝ) ^ 3) ≤ 2 * D.σ)
    (writerLevels : ∀ j, (W.battery j).incomingEnergy ≤ R * N * k.m / (k.s * b))
    (readerLevels : ∀ i, (D.battery i).incomingEnergy ≤ R * N * k.cols / b)
    (cap : stationPriceCap R M - R + b * p ≤ C) :
    c.hbar / L * (∑ j, (W.battery j).incomingEnergy) +
      2 * (k.s : ℝ) * c.hbar * M / (L * W.σ) + c.hbar / L * (N : ℝ) ^ 4 * p +
      c.hbar / L * (∑ i, (D.battery i).incomingEnergy) +
      2 * ((k.s : ℝ) * 5 * A.layout.rows) * c.hbar * M / (L * D.σ) ≤
        C * c.hbar * (N : ℝ) ^ 4 / (L * b) := by
  let unit := c.hbar * (N : ℝ) ^ 4 / (L * b)
  let groups := (k.s : ℝ) * 5 * A.layout.rows
  have hH := c.quantum
  have hUnit : 0 ≤ unit := by dsimp [unit]; positivity
  have hGroups : 0 ≤ groups := by dsimp [groups]; positivity
  have hs : 0 < (k.s : ℝ) := by exact_mod_cast k.usable.1
  have hm : 0 < (k.m : ℝ) := by
    have hr := k.usable.2.2.1
    have hc := k.usable.2.2.2
    have h := k.usable.1
    unfold Scale.m
    positivity
  have hWidth := mul_pos hs hb
  have count (r : ℕ) (hr : (r : ℝ) ≤ R * N) :
      c.hbar / L * (5 * r * (k.cols * (k.s : ℝ)) * (R * N / b)) ≤ 5 * R ^ 3 * unit := by
    calc
      _ ≤ c.hbar / L * (5 * (R * N) * (R * (N : ℝ) ^ 2) * (R * N / b)) := by gcongr
      _ = _ := by dsimp [unit]; ring
  have writeScale :
      c.hbar / L * (k.s * (R * N * k.m / (k.s * b))) ≤ 5 * R ^ 3 * unit := by
    have hr : (k.rows : ℝ) ≤ R * N := (Nat.cast_le.mpr A.layout.larger.le).trans rows
    refine le_trans (le_of_eq ?_) (count _ hr)
    simp only [Scale.m, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have writeStock : c.hbar / L * (∑ j, (W.battery j).incomingEnergy) ≤ 5 * R ^ 3 * unit := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => writerLevels j))
      (div_nonneg hH.le hL.le)) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using writeScale
  have readStock : c.hbar / L * (∑ i, (D.battery i).incomingEnergy) ≤ 5 * R ^ 3 * unit := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => readerLevels i))
      (div_nonneg hH.le hL.le)) ?_
    refine le_trans (le_of_eq ?_) (count _ rows)
    simp only [Finset.sum_const, Finset.card_univ, StationRows.Group, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have writeBill : 2 * (k.s : ℝ) * c.hbar * M / (L * W.σ) ≤
      4 * M * (5 * R ^ 3 * unit) :=
    (drive_le_of_width hL hM W.length.2.2.1.1 hs.le hWidth (by positivity) writeWidth).trans
      (mul_le_mul_of_nonneg_left writeScale (by positivity))
  have readScaleBound : c.hbar / L * (groups * (R * (N : ℝ) ^ 3 / (k.s * b))) ≤
      5 * R ^ 2 * unit := by
    calc
      _ ≤ c.hbar / L * ((k.s * 5 * (R * (N : ℝ))) * (R * (N : ℝ) ^ 3 / (k.s * b))) := by
        unfold groups
        gcongr
      _ = _ := by dsimp [unit]; field_simp
  have readBill : 2 * groups * c.hbar * M / (L * D.σ) ≤ 4 * M * (5 * R ^ 2 * unit) :=
    (drive_le_of_width hL hM D.pulseLaw.1 hGroups hWidth (by positivity) readWidth).trans
      (mul_le_mul_of_nonneg_left readScaleBound (by positivity))
  have pilotBill : c.hbar / L * (N : ℝ) ^ 4 * p = (b * p) * unit := by
    dsimp [unit]
    field_simp
  rw [pilotBill]
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add writeStock writeBill) le_rfl)
      readStock) readBill
    _ = (stationPriceCap R M - R + b * p) * unit := by unfold stationPriceCap; ring
    _ ≤ C * unit := mul_le_mul_of_nonneg_right cap hUnit
    _ = _ := by dsimp [unit]; ring

/-- Physical station bills with the actual normalized pilot variation
reserved separately from the geometric and pulse bounds. -/
theorem stationPrices_of_allowance
    (W : Writer w S P A E β L C) (D : Reader w S A T)
    {ι κ : Type} [Countable ι] [Countable κ]
    (writerBasis : HilbertBasis ι ℂ W.lab.equipment.E) {writerPrice : ι → ℝ}
    (writerDiagonal : Diagonal W.lab.A writerBasis writerPrice)
    (readerBasis : HilbertBasis κ ℂ D.lab.equipment.E) {readerPrice : κ → ℝ}
    (readerDiagonal : Diagonal D.lab.A readerBasis readerPrice)
    (writerIdle : ∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z)
    (readerIdle : ∀ t z, D.flagIncoming.spectrum.bounded (forward c.hbar t) z = z)
    (hL : 0 < L) (hb : 0 < b) (hN : 0 < N) (blankFinite : W.field.mean x.D.energy ≠ ⊤)
    (blankBounds : L / C ≤ stateMean W.field x.D.energy ∧ stateMean W.field x.D.energy ≤ C * L)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (rows : (A.layout.rows : ℝ) ≤ R * N) (columns : (k.cols : ℝ) * k.s ≤ R * (N : ℝ) ^ 2)
    (writeWidth : (k.s : ℝ) * b / (R * N * k.m) ≤ 2 * W.σ)
    (readWidth : (k.s : ℝ) * b / (R * (N : ℝ) ^ 3) ≤ 2 * D.σ)
    (writerLevels : ∀ j, (W.battery j).incomingEnergy ≤ R * N * k.m / (k.s * b))
    (readerLevels : ∀ i, (D.battery i).incomingEnergy ≤ R * N * k.cols / b)
    (writerBounds : StationPulseBounds W.h W.σ M) (readerBounds : StationPulseBounds D.h D.σ M)
    (profile : Fin 6 → ℝ → ℝ) {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    (offset slope carrier : Fin 6 → ℝ) (hOffset : ∀ i, 0 ≤ offset i) (hSlope : ∀ i, 0 ≤ slope i)
    (hκ₀ : ∀ i, 0 ≤ carrier i)
    (hκ : ∀ i, 2 ≤ i.val → T.K i ≤ carrier i * (N : ℝ) ^ (9/4 : ℝ))
    (pilot : stationPriceCap R M - R +
      b * ∑ i, pilotNormalizedVariation T profile B offset slope carrier i ≤ C)
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
        RimOffsetProfile (T.arms i r.val) (profile i))
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date F →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date F C (T.K i) (offset i) (slope i))) :
    T.total ∧ W.price ∧ ReceiverCost D W ∧ ∀ ρ, ∃ σ, Reduced (atPilot T W) ρ σ ∧
      PilotPrice T σ (stateMean W.field x.D.energy) := by
  obtain ⟨traces,hVar,variation⟩ :=
    pilotVariation_of_profiles hL hN profile hB offset slope carrier hOffset hSlope hκ₀ hκ rim grazing
  have reserve := station_reserve W D hL hb hN hR hM rows columns writeWidth readWidth
    writerLevels readerLevels pilot
  have hH := div_nonneg c.quantum.le hL.le
  obtain ⟨write,read,price⟩ := stationPrices_of_pulse_bounds W D traces writerBasis writerDiagonal
    readerBasis readerDiagonal hL blankFinite blankBounds writerBounds readerBounds
    (fun ρ => ⟨(writerEquipment_mean W writerIdle ρ).le,
      mul_nonneg hH (Finset.sum_nonneg fun j _ => (W.battery j).incoming.nonnegative)⟩)
    (mul_nonneg (mul_nonneg hH (by positivity)) hVar)
    ⟨(readerStock_mean D readerIdle).le,
      mul_nonneg hH (Finset.sum_nonneg fun i _ => (D.battery i).incoming.nonnegative)⟩
    (fun _ σ _ _ => variation σ) reserve
  refine ⟨pilot_total T, write, read, fun ρ => ?_⟩
  obtain ⟨σ,hσ⟩ := QG.Scalar.Laboratory.NativeReaderAdmission.exists_atPilot (T := T) W ρ
  exact ⟨σ,hσ,price ρ σ hσ⟩

/-- Physical bills in Sound and OnTrial for one pilot disk. The incoming
charge is determined by the all-true bank at both stations. The bounds on
widths, densities, levels and normalized variations use a design constant R. -/
theorem stationPrices_of_geometry
    (W : Writer w S P A E β L C) (D : Reader w S A T)
    {ι κ : Type} [Countable ι] [Countable κ]
    (writerBasis : HilbertBasis ι ℂ W.lab.equipment.E) {writerPrice : ι → ℝ}
    (writerDiagonal : Diagonal W.lab.A writerBasis writerPrice)
    (readerBasis : HilbertBasis κ ℂ D.lab.equipment.E) {readerPrice : κ → ℝ}
    (readerDiagonal : Diagonal D.lab.A readerBasis readerPrice)
    (writerIdle : ∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z)
    (readerIdle : ∀ t z, D.flagIncoming.spectrum.bounded (forward c.hbar t) z = z)
    (hL : 0 < L) (hb : 0 < b) (hN : 0 < N) (blankFinite : W.field.mean x.D.energy ≠ ⊤)
    (blankBounds : L / C ≤ stateMean W.field x.D.energy ∧ stateMean W.field x.D.energy ≤ C * L)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (cap : stationPriceCap R M ≤ C)
    (rows : (A.layout.rows : ℝ) ≤ R * N) (columns : (k.cols : ℝ) * k.s ≤ R * (N : ℝ) ^ 2)
    (writeWidth : (k.s : ℝ) * b / (R * N * k.m) ≤ 2 * W.σ)
    (readWidth : (k.s : ℝ) * b / (R * (N : ℝ) ^ 3) ≤ 2 * D.σ)
    (writerLevels : ∀ j, (W.battery j).incomingEnergy ≤ R * N * k.m / (k.s * b))
    (readerLevels : ∀ i, (D.battery i).incomingEnergy ≤ R * N * k.cols / b)
    (writerBounds : StationPulseBounds W.h W.σ M) (readerBounds : StationPulseBounds D.h D.σ M)
    (profile : Fin 6 → ℝ → ℝ) {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    (offset slope carrier : Fin 6 → ℝ) (hOffset : ∀ i, 0 ≤ offset i) (hSlope : ∀ i, 0 ≤ slope i)
    (hκ₀ : ∀ i, 0 ≤ carrier i)
    (hκ : ∀ i, 2 ≤ i.val → T.K i ≤ carrier i * (N : ℝ) ^ (9/4 : ℝ))
    (pilot : b * ∑ i, pilotNormalizedVariation T profile B offset slope carrier i ≤ R)
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
        RimOffsetProfile (T.arms i r.val) (profile i))
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date F →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date F C (T.K i) (offset i) (slope i))) :
    T.total ∧ W.price ∧ ReceiverCost D W ∧ ∀ ρ, ∃ σ, Reduced (atPilot T W) ρ σ ∧
      PilotPrice T σ (stateMean W.field x.D.energy) := by
  exact stationPrices_of_allowance W D writerBasis writerDiagonal readerBasis readerDiagonal
    writerIdle readerIdle hL hb hN blankFinite blankBounds hR hM rows columns
    writeWidth readWidth writerLevels readerLevels writerBounds readerBounds profile hB
    offset slope carrier hOffset hSlope hκ₀ hκ (by linarith only [cap, pilot]) rim grazing

/-- An affine bound in the square root of the cap fits every sufficiently large cap. -/
theorem stationPrices_eventual (R M a d : ℝ) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, stationPriceCap R M - R + (a + d * Real.sqrt C) ≤ C := by
  let C₀ := max 1 (2 * (stationPriceCap R M - R + a) + d ^ 2)
  refine ⟨C₀, le_max_left _ _, ?_⟩
  intro C hC
  have hC₀ : 0 ≤ C := (zero_le_one.trans (le_max_left _ _)).trans hC
  have hThreshold : 2 * (stationPriceCap R M - R + a) + d ^ 2 ≤ C :=
    (le_max_right _ _).trans hC
  nlinarith only [hThreshold, sq_nonneg (d - Real.sqrt C), Real.sq_sqrt hC₀]

end QG.Scalar.Measurements.Stations
