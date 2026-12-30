import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedDyadEvent

/-! The signed event as an input to the existing original ready-stage
selection on every literal live key. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open PhysicalShapeDemand (LiveKey liveKey_card_le)
open MainMassReference MainMassFlight

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

section Budget

variable {j : ℕ} [Fintype (LiveKey B j)]
  {levels : LiveKey B j → Finset ℕ}
  {κ : LiveKey B j → Type*} [∀ l, Fintype (κ l)]
  {dim : ∀ l, levels l → ℕ}
  {frame : LiveKey B j → Measure Mat3} {fibre : LiveKey B j → QG.Scalar.Evaporation.ClockTest → Hilbert}

/-- The scalar and clock part of the one-copy original budget is at
most `16 / r^3` on the actual live-key count. The separate supplemental
budget uses the original per-test charges. -/
theorem liveDyad_signedRejection_le (hR : 8 ≤ r j) (hζ : 0 < B.clock.s.ζ j)
    (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j)
    (menu : ∀ l : LiveKey B j, OriginalMenu (dim l) (r l.val.val.1) (frame l) (fibre l) (κ l))
    (haccuracy : ∀ l, 3 ≤ (menu l).accuracy) :
    (∑ l, (menu l).signedRejection) ≤
      ENNReal.ofReal (16 / r j ^ 3) + ∑ l, ∑ a, (menu l).budget a := by
  have hR₀ : 0 < r j := by linarith
  have hbase : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r j) := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (show 1 ≤ r j by linarith)
  have hlocal (l : LiveKey B j) :
      ((ENNReal.ofReal (r l.val.val.1)) ^ ((menu l).accuracy + 2))⁻¹ ≤
        ENNReal.ofReal ((r j ^ 5)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hR₀ _), ENNReal.ofReal_pow hR₀.le]
    calc
      _ = ((ENNReal.ofReal (r j)) ^ ((menu l).accuracy + 2))⁻¹ :=
        congrArg (fun j' => ((ENNReal.ofReal (r j')) ^ ((menu l).accuracy + 2))⁻¹) l.property
      _ ≤ _ := ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ hbase (by have := haccuracy l; omega))
  simp only [OriginalMenu.signedRejection, Finset.sum_add_distrib]
  apply add_le_add _ le_rfl
  calc
    _ ≤ ∑ _ : LiveKey B j, ENNReal.ofReal ((r j ^ 5)⁻¹) :=
      Finset.sum_le_sum fun l _ => hlocal l
    _ = ENNReal.ofReal ((Fintype.card (LiveKey B j) : ℝ) * (r j ^ 5)⁻¹) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ 16 * r j ^ 2 * (r j ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right (liveKey_card_le hζ hstep) (by positivity)
        _ = 16 / r j ^ 3 := by field_simp)

/-- A sufficient numerical split of the explicit one-eighth budget:
for `r ≥ 8` the scalar and clock part is at most one thirty-second,
leaving three thirty-seconds for supplemental tests. -/
theorem liveDyad_signedRejection_le_eighth (hR : 8 ≤ r j) (hζ : 0 < B.clock.s.ζ j)
    (hstep : 1 / 2 ≤ B.clock.s.ζ j * r j)
    (menu : ∀ l : LiveKey B j, OriginalMenu (dim l) (r l.val.val.1) (frame l) (fibre l) (κ l))
    (haccuracy : ∀ l, 3 ≤ (menu l).accuracy)
    (hsupplement : (∑ l, ∑ a, (menu l).budget a) ≤ ENNReal.ofReal (3 / 32)) :
    (∑ l, (menu l).signedRejection) ≤ 1 / 8 := by
  have hR₀ : 0 < r j := by linarith
  have hpow : (8 : ℝ) ^ 3 ≤ r j ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
  have hbase : (16 : ℝ) / r j ^ 3 ≤ 1 / 32 := by
    apply (div_le_iff₀ (pow_pos hR₀ _)).mpr
    norm_num at hpow ⊢
    linarith
  refine (liveDyad_signedRejection_le hR hζ hstep menu haccuracy).trans
    ((add_le_add (ENNReal.ofReal_le_ofReal hbase) hsupplement).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 32 + 3 / 32 : ℝ) = 1 / 8 by norm_num]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end Budget

set_option maxHeartbeats 1000000 in
/-- The explicit signed and conjugate event supplies the ready-stage
joint test. The original local entrance, selected terminal, physical
date bound and exit bands still concern the same selected contacts. -/
theorem eventually_prepareAndSelectSignedLiveDyad (k : ℕ) (A δ gap q : ℝ)
    (hA : 8 * Real.pi + 2 < A) (hδ : 0 < δ) (hgap : 0 < gap) (hq : 5 ≤ q)
    (hmesh : mesh B.clock.s) :
    ∃ D : StageDesign, D.A = A ∧ ∃ debit : ℝ, 0 < debit ∧
      ∀ᶠ j : ℕ in atTop, ∃ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
        letI := liveDyadFintype (hmesh.2.2 j).1 hstep
        ∀ (L : ∀ l : LiveKey B j, LivePartnerLayout B.clock.s l.val.val),
          let d (l : LiveKey B j) := D.mesh (L l) k
          ∃ (hp : ∀ l, (L l).price = (d l).partner)
            (R : ∀ l, ReadyContact B (d l) (L l) (hp l)),
          ∀ (M : ∀ l, OrderedStageMenu B (d l) gap),
          (∑ l, (M l).menu.signedRejection) ≤ 1 / 8 →
          ∃ E : ∀ l, RoundedContact B l.val (L l) k D,
            (fun l => (E l).menuMixer (M l).levels) ∈ signedDyadEvent (fun l => (M l).menu) ∧
            ∀ l, (E l).entrance = (M l).entrance ∧ HEq (E l).ready (R l) ∧
              ∃ T : EarlyEntrance (R l) (M l).entrance (M l).enter (M l).levels q,
              (E l).terminal.cutoff = T.cutoff + 1 ∧
              (E l).terminal.cutoff ≤ entry (d l) B ∧
              ((E l).terminal.cutoff : ℝ) * period (d l) ≤
                (1 + (d l).ε) * l.val.val.2.1^3 *
                  (travelTime (mainMassRate (d l) F) (mass l.val.val (entry (d l) B) /
                    l.val.val.2.1) (d l).x₀ + (d l).x₀^2 / debit + δ) ∧
              (E l).menuMixer (M l).levels ∈
                (M l).menu.accepts T.cost (EarlyEntrance.outer l.val.val) ∧
              Nonempty (ExitBands.Data
                (stationaryGatesWithExterior (F := F) (E l).contact (R l).allocation (R l).exterior)
                (openingPorts B (L l) (hp l))) := by
  obtain ⟨D, hDA, debit, hdebit, hready⟩ :=
    eventually_prepareAndSelectOriginalLiveDyad (B := B) k A δ gap q hA hδ hgap hq hmesh
  refine ⟨D, hDA, debit, hdebit, ?_⟩
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hready, hr.eventually_ge_atTop 8] with j hj hR
  obtain ⟨hstep, hj⟩ := hj
  refine ⟨hstep, ?_⟩
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  intro L d
  obtain ⟨hp, R, hchoose⟩ := hj L
  refine ⟨hp, R, ?_⟩
  intro M hbudget
  have hlocal (l : LiveKey B j) : 2 ≤ ENNReal.ofReal (r l.val.val.1) := by
    rw [show l.val.val.1 = j from l.property]
    exact_mod_cast ENNReal.ofReal_le_ofReal ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
  have hsup : (∑ l, ∑ a, (M l).menu.budget a) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ l, (M l).menu.signedRejection :=
        Finset.sum_le_sum fun l _ => le_add_of_nonneg_left (by positivity)
      _ ≤ 1 / 8 := hbudget
      _ ≤ _ := by
        rw [one_div, one_div]
        exact ENNReal.inv_le_inv.mpr (by norm_num)
  let menu := fun l : LiveKey B j => (M l).menu
  exact hchoose M hsup (signedDyadEvent menu) (isOpen_signedDyadEvent menu)
    (measure_signedDyadEvent_compl_le_quarter menu hlocal hbudget)

end QG.Scalar.Microscopic.PhysicalStationaryOpening
