import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptSpans
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptLimits
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptGrid

/-! Positive radial packets on complete angular multiplets. The same finite
menu exhausts the certified frequency windows and the required date ranges. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Binding

local instance : Fintype Species where
  elems := {.scalar, .odd, .polar}
  complete := by intro s; cases s <;> simp

local instance (n : ℕ) : Nonempty (Fin (receiptGridCount n)) :=
  ⟨⟨0, receiptGridCount_pos n⟩⟩

private abbrev SpinsThrough (n : ℕ) :=
  {p : Species × Fin (n+3) // validMode p.1 p.2}

local instance (n : ℕ) : Fintype (SpinsThrough n) := by
  classical
  unfold SpinsThrough
  exact Subtype.fintype _

private def scalarSpin (n : ℕ) : SpinsThrough n :=
  ⟨(.scalar, ⟨0, by omega⟩), by simp [validMode]⟩

private def oddSpin (n : ℕ) : SpinsThrough n :=
  ⟨(.odd, ⟨2, by omega⟩), by simp [validMode]⟩

local instance (n : ℕ) : Nonempty (SpinsThrough n) := ⟨scalarSpin n⟩

private def gridTiles {ι : Type*} (n : ℕ) (spin : ι → Multiplet)
    (valid : ∀ i, validMode (spin i).1 (spin i).2) (inj : Function.Injective spin) :
    ReceiptTiles (ι × Fin (receiptGridCount n)) where
  spin i := spin i.1
  valid i := valid i.1
  packet i := receiptGridPackets n i.2
  band i := receiptGridBand n i.2
  support i := ⟨(receiptGridPackets_tsupport_eq_closure n i.2).subset,
    (receiptGridPackets_support_endpoints n i.2).1, receiptGrid_width_lt_charge n i.2⟩
  apart := by
    intro i j hij hs
    have hrad : i.2 ≠ j.2 := fun h => hij (Prod.ext (inj hs) h)
    exact receiptGrid_supports_disjoint n hrad

private def menuTiles (n : ℕ) :=
  gridTiles n (ι := SpinsThrough n) (fun p => (p.1.1, p.1.2)) (fun p => p.2) (by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun a : Multiplet => a.1) h)
      (Fin.ext (congrArg (fun a : Multiplet => a.2) h)))

/-- A non-TT witness on the same physical transmission law. -/
def scalarReceiptSpan (F : Barrier) : Body.Span F :=
  (gridTiles 0 (ι := Unit) (fun _ => (.scalar, 0))
    (fun _ => by simp [validMode]) (fun _ _ _ => Subsingleton.elim _ _)).span F

theorem scalarReceiptSpan_noTensor (F : Barrier) : ¬ Body.hasTensor (scalarReceiptSpan F) := by
  unfold scalarReceiptSpan
  rw [ReceiptTiles.span_hasTensor_iff]
  simp [gridTiles]

/-- At each stage all valid angular degrees below the stage bound occur,
with identical radial geometry on all components of a multiplet. -/
def receiptMenu (F : Barrier) (n : ℕ) : Body.Span F :=
  (menuTiles n).span F

theorem receiptMenu_hasTensor (F : Barrier) (n : ℕ) : Body.hasTensor (receiptMenu F n) := by
  unfold receiptMenu
  exact ((menuTiles n).span_hasTensor_iff F).mpr
    ⟨(oddSpin n, ⟨0, receiptGridCount_pos n⟩), by
      change Species.odd ≠ Species.scalar
      decide⟩

theorem receiptMenu_tile (F : Barrier) (n : ℕ) (m : ModeIndex) (hm : m.degree < n+3)
    (i : Fin (receiptGridCount n)) :
    ∃ j : Fin (receiptMenu F n).n, (receiptMenu F n).tags j = m ∧
      (receiptMenu F n).g j = receiptGridPackets n i ∧
      (receiptMenu F n).edges j = receiptGridBand n i := by
  let p : SpinsThrough n := ⟨(m.type, ⟨m.degree, hm⟩), m.high⟩
  exact (menuTiles n).span_tile F (p, i) m rfl

theorem receiptMenu_entry (F : Barrier) (n : ℕ) (j : Fin (receiptMenu F n).n) :
    ∃ i : Fin (receiptGridCount n), (receiptMenu F n).g j = receiptGridPackets n i ∧
      (receiptMenu F n).edges j = receiptGridBand n i := by
  obtain ⟨i, hp, hb⟩ := (menuTiles n).span_entry F j
  exact ⟨i.2,hp,hb⟩

/-- Every lower edge has the same positive stage floor. -/
theorem receiptMenu_edge_lower (F : Barrier) (n : ℕ) (j : Fin (receiptMenu F n).n) :
    ((n : ℝ) + 100)⁻¹ ≤ ((receiptMenu F n).edges j).A := by
  obtain ⟨i, _, hi⟩ := receiptMenu_entry F n j
  rw [hi, receiptGridBand_A]
  simpa only [receiptGridPoint, Nat.cast_zero, zero_mul, add_zero, receiptGridStart,
    receiptGridScale, Nat.cast_add, Nat.cast_ofNat] using
    receiptGridPoint_mono n (Nat.zero_le i.val)

/-- The last edge bounds every angular component of the radial grid. -/
theorem receiptMenu_edge_le (F : Barrier) (n : ℕ) (j : Fin (receiptMenu F n).n) :
    ((receiptMenu F n).edges j).B ≤ (n : ℝ) + 101 := by
  obtain ⟨i, _, hi⟩ := receiptMenu_entry F n j
  rw [hi, receiptGridBand_B]
  have hcell : receiptGridPoint n i + receiptGridPeriod n + receiptGridTransition n ≤
      receiptGridPoint n (i.val + 1) := by
    rw [receiptGridPoint_succ, receiptGridPeriod]
    linarith [receiptGridTransition_pos n]
  have hlast := receiptGridPoint_mono n (Nat.succ_le_of_lt i.isLt)
  refine hcell.trans (hlast.trans ?_)
  rw [receiptGridPoint_last]
  have hscale : (100 : ℝ) ≤ (receiptGridScale n : ℝ) := by simp [receiptGridScale]
  have hstart : receiptGridStart n ≤ 1 := by
    unfold receiptGridStart
    exact inv_le_one_of_one_le₀ (by linarith)
  have hs : (receiptGridScale n : ℝ) = (n : ℝ) + 100 := by simp [receiptGridScale]
  linarith

/-- The exhausting list obeys the physical Wick separation at both marks. -/
theorem receiptDesign_edge_eventually (F : Barrier) :
    ∀ᶠ R : ℝ in atTop, ∀ j : Fin (receiptDesign (receiptMenu F) R).n,
      ((receiptDesign (receiptMenu F) R).edges j).B ≤ R ^ (1 / 8 : ℝ) :=
  receiptStage_edge_eventually.mono fun R hR j =>
    (receiptMenu_edge_le F (receiptStage R) j).trans hR

private theorem gridPlateaux_measurable (n : ℕ) : MeasurableSet (receiptGridPlateaux n) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem receiptMenu_density_le (F : Barrier) (n : ℕ) (j : Fin (receiptMenu F n).n) (z : ℝ) :
    receiptDensity (receiptMenu F n) j z ≤ 1 := by
  obtain ⟨i, hp, _⟩ := receiptMenu_entry F n j
  unfold receiptDensity
  rw [hp]
  exact receiptGridPackets_density_le n i z

private theorem receiptMenu_plateaux (F : Barrier) (n : ℕ) (m : ModeIndex)
    (hm : m.degree < n+3) :
    receiptGridPlateaux n ⊆ ⋃ j, ⋃ (_ : (receiptMenu F n).tags j = m),
      ((receiptMenu F n).edges j).range := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨j, hj, _, hb⟩ := receiptMenu_tile F n m hm i
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hb ▸ receiptGridPlateau_subset_band n i hi⟩⟩

private theorem receiptMenu_plateau_density (F : Barrier) (n : ℕ) (m : ModeIndex)
    (hm : m.degree < n+3) (z : ℝ) (hz : z ∈ receiptGridPlateaux n) :
    receiptModeDensity (receiptMenu F n) m z = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨j, hj, hp, _⟩ := receiptMenu_tile F n m hm i
  have hsup : z ∈ tsupport ((receiptMenu F n).g j).g := by
    rw [hp, receiptGridPackets_tsupport_eq_closure]
    exact subset_closure (receiptGridPlateau_subset_band n i hi)
  rw [receiptModeDensity_at _ hj hsup, receiptDensity, hp]
  exact receiptGridPackets_density_plateau n i hi

/-- Transmission-weighted mode tests on the same compact frequency window
are controlled by the missed radial plateaux. -/
theorem receiptMenu_coverage (F : Barrier) (n : ℕ) (m : ModeIndex) (hm : m.degree < n+3)
    {a b : ℝ} (hab : a ≤ b) :
    volume.real (Icc a b \ ⋃ j, ⋃ (_ : (receiptMenu F n).tags j = m),
      ((receiptMenu F n).edges j).range) ≤ volume.real (Icc a b \ receiptGridPlateaux n) ∧
    0 ≤ (b-a) - ∫ z in Icc a b, receiptModeDensity (receiptMenu F n) m z ∧
    (b-a) - ∫ z in Icc a b, receiptModeDensity (receiptMenu F n) m z ≤
      volume.real (Icc a b \ receiptGridPlateaux n) :=
  receiptCoverage_errors _ m (receiptMenu_density_le F n) hab
    (gridPlateaux_measurable n) (receiptMenu_plateaux F n m hm)
    (receiptMenu_plateau_density F n m hm)

set_option maxHeartbeats 1000000 in
/-- Both compact-window tests and the absolute width test of the certified
exhaustion hold on this one sequence of finite spans. -/
theorem receiptMenu_exhausts (F : Barrier) : Body.exhausts (receiptDesign (receiptMenu F)) := by
  classical
  intro m b hb
  have hab : 1 / b ≤ b := by
    apply (div_le_iff₀ (by linarith : 0 < b)).mpr
    nlinarith
  have hmode : ∀ᶠ n : ℕ in atTop, m.degree < n+3 :=
    (eventually_ge_atTop m.degree).mono fun n hn => by omega
  have hmiss : Tendsto (fun n => volume.real (Icc (1 / b) b \ receiptGridPlateaux n))
      atTop (𝓝 0) := receiptGrid_missed_window_tendsto_zero hb
  refine ⟨?_, ?_, ?_⟩
  · have h : Tendsto (fun n => volume.real (Icc (1/b) b \
        ⋃ j, ⋃ (_ : (receiptMenu F n).tags j = m), ((receiptMenu F n).edges j).range))
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
        (hmode.mono fun n hn => (receiptMenu_coverage F n m hn hab).1) hmiss
    exact h.comp receiptStage_top
  · have h : Tendsto (fun n => (b - 1/b) -
        ∫ z in Icc (1/b) b, receiptModeDensity (receiptMenu F n) m z) atTop (𝓝 0) :=
      squeeze_zero'
        (hmode.mono fun n hn => (receiptMenu_coverage F n m hn hab).2.1)
        (hmode.mono fun n hn => (receiptMenu_coverage F n m hn hab).2.2) hmiss
    have hint : Tendsto (fun n => ∫ z in Icc (1/b) b, receiptModeDensity (receiptMenu F n) m z)
        atTop (𝓝 (b - 1/b)) := by
      simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := b - 1/b)).sub h
    have hsum : Tendsto (fun n => ∑ i, if (receiptMenu F n).tags i = m then
        ∫ z in Icc (1/b) b, receiptDensity (receiptMenu F n) i z else 0)
        atTop (𝓝 (b - 1/b)) := by
      simpa only [receiptModeDensity_integral] using hint
    exact hsum.comp receiptStage_top
  · let hwidth (n : ℕ) : ℝ := Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (receiptMenu F n).present))
        (fun j => ((receiptMenu F n).edges j).width)
    have h : Tendsto hwidth atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro q hq
        apply Eventually.of_forall
        intro n
        let j : Fin (receiptMenu F n).n := ⟨0, (receiptMenu F n).present⟩
        change q < hwidth n
        dsimp only [hwidth]
        exact (hq.trans ((receiptMenu F n).edges j).inside.1).trans_le
          (Finset.le_sup' (fun k => ((receiptMenu F n).edges k).width) (Finset.mem_univ j))
      · intro q hq
        filter_upwards [receiptGrid_width_eventually hq] with n hn
        change hwidth n < q
        dsimp only [hwidth]
        rw [Finset.sup'_lt_iff]
        intro j _
        obtain ⟨i, _, hi⟩ := receiptMenu_entry F n j
        rw [hi]
        exact hn i
    exact h.comp receiptStage_top

private theorem receiptGrid_sep_le (n : ℕ) (i : Fin (receiptGridCount n)) :
    (receiptGridPackets n i).sep ≤ (4 * Real.pi) * ((n : ℝ) + 100)^2 := by
  have hm : (100 : ℝ) ≤ (receiptGridScale n : ℝ) := by simp [receiptGridScale]
  have hm₂ : 4 ≤ (receiptGridScale n : ℝ)^2 := by nlinarith
  have hpitch : 0 < receiptGridPitch n := receiptGridPitch_pos n
  have hmargin : 4 * receiptGridTransition n ≤ receiptGridPitch n := by
    rw [receiptGridTransition, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hm₂ hpitch.le
  have hhalf : receiptGridPitch n / 2 ≤ receiptGridPeriod n := by
    unfold receiptGridPeriod
    linarith
  have hscale : (receiptGridScale n : ℝ) = (n : ℝ) + 100 := by simp [receiptGridScale]
  rw [← hscale, receiptGridPackets_sep]
  calc
    _ ≤ 2 * Real.pi / (receiptGridPitch n / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = _ := by
      unfold receiptGridPitch
      field_simp
      norm_num

/-- The spectral design works on every strict subinterval of the observed
window, with its stage fixed before any choice of the interval. -/
theorem receiptMenu_datedExhaustion (F : Barrier) {T a b : ℝ} (hb : b ≤ T) :
    QG.Canonical.BH.Body.datedExhaustion T a b (receiptDesign (receiptMenu F)) := by
  apply datedExhaustion_of_uniformMesh hb (receiptDesign (receiptMenu F)) (receiptMenu_exhausts F)
  · exact ⟨receiptMenu F, receiptStage, receiptStage_monotone, receiptStage_top,
      Eventually.of_forall fun _ => rfl⟩
  · refine receiptDesign_mesh _ (C := 4 * Real.pi) (by positivity) ?_ ?_
    · intro n j
      obtain ⟨i, _, hi⟩ := receiptMenu_entry F n j
      rw [hi]
      have ha : 0 < (receiptGridBand n i).A := sub_pos.mpr (receiptGridBand n i).inside.2
      have hr := (div_le_iff₀ ha).mp (receiptGrid_relative_width n i)
      simpa [receiptGridStart, receiptGridScale, div_eq_mul_inv, mul_comm] using hr
    · intro n j
      obtain ⟨i, hi, _⟩ := receiptMenu_entry F n j
      rw [hi]
      exact receiptGrid_sep_le n i

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {r₀ : Radius}

/-- The receipt uses the same menu for both pulses and marks. The remaining
premises are the fixed-span and paid powered collections on the actual
collapse, with all physical quadratures and pressure properties retained. -/
theorem receipt_of_collections (B : QG.Canonical.BH.System w f J F) (p : Body.Calibration r₀)
    (D : QG.Canonical.Admission.Rule x)
    (hFixed : ∀ i late a b, 0 < a → a < b → b < Body.mark late →
      ∀ s : Body.Span F, QG.Canonical.BH.Body.collections B p D i late a b (fun _ => s) false)
    (hMoving : ∀ i late a b, 0 < a → a < b → b < Body.mark late →
      QG.Canonical.BH.Body.collections B p D i late a b
        (receiptDesign (receiptMenu F)) true) :
    QG.Canonical.BH.Body.Receipt B p D := by
  intro i late a b ha hab hb
  exact ⟨⟨scalarReceiptSpan F, scalarReceiptSpan_noTensor F⟩,
    hFixed i late a b ha hab hb, receiptDesign (receiptMenu F),
    receiptMenu_datedExhaustion F hb.le,
    Eventually.of_forall fun R => receiptMenu_hasTensor F (receiptStage R),
    hMoving i late a b ha hab hb⟩

end QG.Scalar.Binding
