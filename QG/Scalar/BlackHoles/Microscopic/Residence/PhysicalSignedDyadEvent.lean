import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalOriginalDyadMenu

/-! The original scalar, clock and supplemental menus on both copies
of one live-dyad Haar draw. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open PhysicalShapeDemand (LiveKey)
open MainMassReference MainMassFlight

section SingleKey

variable {L κ : Type*} [Fintype L] [Fintype κ]
  {dim : L → ℕ} {R : ℝ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}

/-- The signed menu at one key contains the literal scalar and seven
clock tests at every original grid point, including its sign and pulse
indices, and all supplied supplemental tests. -/
def OriginalMenu.signedAccepts (menu : OriginalMenu dim R frame fibre κ) :
    Set (MixerTuple dim) :=
  menu.accepts (fun a : Fin 0 => Fin.elim0 a) (fun a : Fin 0 => Fin.elim0 a)

theorem OriginalMenu.mem_signedAccepts (menu : OriginalMenu dim R frame fibre κ)
    (U : MixerTuple dim) :
    U ∈ menu.signedAccepts ↔
      (∀ j p, menu.error j p U < menu.scalarOuter j p) ∧
      (∀ j p, (menu.clock p).loss j U < (menu.clockOuter j p) ^ 2) ∧
      (∀ a, menu.extra a U < menu.extraOuter a) := by
  constructor
  · intro h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  · rintro ⟨hs, hc, he⟩
    exact ⟨⟨⟨hs, hc⟩, he⟩, fun a => Fin.elim0 a⟩

theorem OriginalMenu.isOpen_signedAccepts (menu : OriginalMenu dim R frame fibre κ) :
    IsOpen menu.signedAccepts :=
  menu.isOpen_accepts _ _ (fun a => Fin.elim0 a)

/-- The exact original scalar and clock allowance plus the supplied
supplemental budgets. Two early entrance costs are paid separately
by the ready-stage selector. -/
def OriginalMenu.signedRejection (menu : OriginalMenu dim R frame fibre κ) : ℝ≥0∞ :=
  ((ENNReal.ofReal R) ^ (menu.accuracy + 2))⁻¹ + ∑ a, menu.budget a

theorem OriginalMenu.measure_signed_reject_le (menu : OriginalMenu dim R frame fibre κ)
    (hR : 2 ≤ ENNReal.ofReal R) :
    mixerTupleHaar dim menu.signedAcceptsᶜ ≤ menu.signedRejection := by
  simpa only [OriginalMenu.signedAccepts, OriginalMenu.signedRejection,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] using
    menu.measure_reject_le hR (fun a : Fin 0 => Fin.elim0 a)
      (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
      (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
      (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)

/-- Entrywise conjugation gives the reverse copy of the same mixer
tuple. -/
def conjugateMixerTuple (U : MixerTuple dim) : MixerTuple dim :=
  fun m => Matrix.UnitaryGroup.map_star (U m)

omit [Fintype L] in
private theorem continuous_conjugateMixerTuple :
    Continuous (conjugateMixerTuple : MixerTuple dim → MixerTuple dim) := by
  apply continuous_pi
  intro m
  apply Continuous.subtype_mk
  exact ((continuous_apply m).subtype_val).matrix_map continuous_star

end SingleKey

section Dyad

variable {K : Type*} [Fintype K] {Level : K → Type*} [∀ a, Fintype (Level a)]
  {κ : K → Type*} [∀ a, Fintype (κ a)]
  {dim : ∀ a, Level a → ℕ} {radius : K → ℝ}
  {frame : K → Measure Mat3} {fibre : K → QG.Scalar.Evaporation.ClockTest → Hilbert}
  (menu : ∀ a, OriginalMenu (dim a) (radius a) (frame a) (fibre a) (κ a))

/-- Both copies pass every original signed test at each live key. The
two copies are evaluated on the same product-Haar draw. -/
def signedDyadEvent : Set (∀ a, MixerTuple (dim a)) :=
  {U | ∀ a, U a ∈ (menu a).signedAccepts ∧
    conjugateMixerTuple (U a) ∈ (menu a).signedAccepts}

theorem isOpen_signedDyadEvent : IsOpen (signedDyadEvent menu) := by
  have hEq : signedDyadEvent menu =
      ⋂ a, ((fun U : ∀ a, MixerTuple (dim a) => U a) ⁻¹' (menu a).signedAccepts) ∩
        ((fun U : ∀ a, MixerTuple (dim a) => conjugateMixerTuple (U a)) ⁻¹'
          (menu a).signedAccepts) := by
    ext U
    simp [signedDyadEvent]
  rw [hEq]
  exact isOpen_iInter_of_finite fun a =>
    ((menu a).isOpen_signedAccepts.preimage (continuous_apply a)).inter
      ((menu a).isOpen_signedAccepts.preimage (continuous_conjugateMixerTuple.comp (continuous_apply a)))

/-- The union bound charges the original budget once for the signed
tuple and once for its prescribed conjugate. No independence between
these tests is needed. -/
theorem measure_signedDyadEvent_compl_le (hR : ∀ a, 2 ≤ ENNReal.ofReal (radius a)) :
    Measure.pi (fun a => mixerTupleHaar (dim a)) (signedDyadEvent menu)ᶜ ≤
      (∑ a, (menu a).signedRejection) + ∑ a, (menu a).signedRejection := by
  let μ := Measure.pi (fun a => mixerTupleHaar (dim a))
  let pos (a : K) :=
    (fun U : ∀ a, MixerTuple (dim a) => U a) ⁻¹' (menu a).signedAcceptsᶜ
  let rev (a : K) :=
    (fun U : ∀ a, MixerTuple (dim a) => conjugateMixerTuple (U a)) ⁻¹' (menu a).signedAcceptsᶜ
  have heq : (signedDyadEvent menu)ᶜ = (⋃ a, pos a) ∪ (⋃ a, rev a) := by
    ext U
    simp only [mem_compl_iff, signedDyadEvent, mem_ofPred_eq, not_forall, not_and_or, mem_union,
      mem_iUnion, pos, rev, mem_preimage]
    exact exists_or
  have hpos (a : K) : μ (pos a) = mixerTupleHaar (dim a) (menu a).signedAcceptsᶜ :=
    (measurePreserving_eval (fun a => mixerTupleHaar (dim a)) a).measure_preimage
      (menu a).isOpen_signedAccepts.measurableSet.compl.nullMeasurableSet
  have hrev (a : K) : μ (rev a) = mixerTupleHaar (dim a) (menu a).signedAcceptsᶜ :=
    ((mixerTupleHaar_measurePreserving_conj (dim a)).comp
      (measurePreserving_eval (fun a => mixerTupleHaar (dim a)) a)).measure_preimage
      (menu a).isOpen_signedAccepts.measurableSet.compl.nullMeasurableSet
  have hUnion (p : K → Set (∀ a, MixerTuple (dim a)))
      (hp : ∀ a, μ (p a) = mixerTupleHaar (dim a) (menu a).signedAcceptsᶜ) :
      μ (⋃ a, p a) ≤ ∑ a, (menu a).signedRejection := by
    refine (measure_iUnion_le p).trans ?_
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun a _ => (hp a).trans_le ((menu a).measure_signed_reject_le (hR a))
  rw [heq]
  exact (measure_union_le _ _).trans (add_le_add (hUnion pos hpos) (hUnion rev hrev))

private theorem ofReal_fraction (n m : ℕ) (hm : 0 < m) :
    ENNReal.ofReal ((n : ℝ) / m) = (n : ℝ≥0∞) / m := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hm), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem measure_signedDyadEvent_compl_le_quarter (hR : ∀ a, 2 ≤ ENNReal.ofReal (radius a))
    (hbudget : (∑ a, (menu a).signedRejection) ≤ 1 / 8) :
    Measure.pi (fun a => mixerTupleHaar (dim a)) (signedDyadEvent menu)ᶜ ≤ 1 / 4 := by
  refine (measure_signedDyadEvent_compl_le menu hR).trans ((add_le_add hbudget hbudget).trans_eq ?_)
  have he : ENNReal.ofReal (1 / 8 : ℝ) = (1 / 8 : ℝ≥0∞) := by
    exact_mod_cast ofReal_fraction 1 8 (by decide)
  have hq : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
    exact_mod_cast ofReal_fraction 1 4 (by decide)
  rw [← he, ← hq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Dyad

end QG.Scalar.Microscopic.PhysicalStationaryOpening
