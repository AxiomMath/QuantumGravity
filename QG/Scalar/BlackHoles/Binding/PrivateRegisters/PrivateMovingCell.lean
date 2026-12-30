import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSchedule
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateCellHard
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivatePhysicalFill
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldBridge

/-! Actual moving fibre on the retained quotient and the localized high
code, before integration over the independent hard totals. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingCell

open MovingFillingFamilies (RowCell ActiveCell rowCell mate)
open MovingFieldGenerators (Base Ordered measurable_phase measurable_domain)
open PrivateSchedule (Schedule digits positive)
open PrivatePhysicalCode (chart digit digit_localized)

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

abbrev product := MovingCellSections.product (a := a.val) (first := S.first) x (positive S m)

include hm in
theorem large : S.first ≤ a.val.scaleIndex :=
  hm.trans_eq a.property.1.symm

abbrev axis := digit (S.family m hm) a

abbrev layout := chart (S.family m hm) a

theorem marked (v) : PrivateDoubleMarker.Marked x p a.val S.C τ
    (layout S hm a).n (layout S hm a).l (axis S hm a v) :=
  (digit_localized (S.family m hm) a v).1

def fill := PrivatePhysicalFill.fill x p a.val (axis S hm a) (marked S hm a)

theorem fill_ae (i : Fin (digits S m)) (j : ℕ) :
    fill S hm a j i =ᵐ[volume] x.F.wave j (axis S hm a (ket i)) :=
  PrivatePhysicalFill.fill_ae x p a.val _ (marked S hm a) i j

theorem valid (j i : ℕ) : SymmetricSector (fill S hm a j i) :=
  PrivatePhysicalFill.fill_valid x p a.val _ (marked S hm a) j i

theorem support {j i : ℕ} {k : Shell j} {σ : Spins j}
    (h : fill S hm a j i k σ ≠ 0) :
    j = (layout S hm a).n + (layout S hm a).l + 3 ∧
      PrivateMarkedShell.conclusions p c a.val S.C τ k σ :=
  PrivatePhysicalFill.fill_support x p a.val _ (marked S hm a) h

theorem measurable (i : ℕ) :
    Measurable (MovingComplement.fillingWave (fill S hm a) i) :=
  PrivatePhysicalFill.fillingWave_measurable x p a.val _ (marked S hm a) i

theorem filling : MovingComplement.Filling (digits S m) (fill S hm a) :=
  PrivatePhysicalFill.filling x p a.val _ (marked S hm a)

theorem supported {d : ℝ} {P : Space3} (hz : a.val.fibreDomain S.first d P) :
    MovingComplement.FillingSupported c d P (digits S m) (fill S hm a) :=
  PrivatePhysicalFill.fillingSupported x p a.val _ (marked S hm a) hz
    (S.margin a.val (large S hm a))

def fibre {d : ℝ} {P : Space3} (hz : a.val.fibreDomain S.first d P) :
    FibreEmbedding (product S a) (MovingHardGeometry.hardMeasure c a.val) d P :=
  PrivateCellHard.fibre (product S a) d P (filling S hm a) (supported S hm a hz)

def localRead (z : Base) : (product S a).internal.E →L[ℂ]
    Lp ℂ 2 (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)) :=
  if hz : a.val.fibreDomain S.first z.1 z.2 then
    let K := fibre S hm a hz
    a.val.phase b.b z.1 • (K.read.comp K.transfer).toContinuousLinearMap
  else 0

theorem localRead_bound (z : Base) : ‖localRead S hm a z‖ ≤ 1 := by
  by_cases hz : a.val.fibreDomain S.first z.1 z.2
  · let K := fibre S hm a hz
    rw [localRead, dite_eq_left hz, norm_smul, show ‖a.val.phase b.b z.1‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact (K.read.comp K.transfer).norm_toContinuousLinearMap_le
  · simp [localRead, hz]

theorem localRead_norm (z : Base) (hz : a.val.fibreDomain S.first z.1 z.2)
    (u : (product S a).internal.E) :
    ‖localRead S hm a z u‖ = ‖u‖ := by
  let K := fibre S hm a hz
  rw [localRead, dite_eq_left hz]
  change ‖a.val.phase b.b z.1 • K.read (K.transfer u)‖ = ‖u‖
  rw [norm_smul, show ‖a.val.phase b.b z.1‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
    one_mul, K.read.norm_map, K.transfer.norm_map]

/-- The literal filling, signed hard profile, Jacobian and travelling read. -/
def generatorRead (t : x.H.E) (i : MovingComplement.Index (digits S m))
    (ze : Base × Ordered a.val) : ℂ :=
  if a.val.fibreDomain S.first ze.1.1 ze.1.2 then
    a.val.phase b.b ze.1.1 * (OccupationRead.read x t ze.2.1 *
      (((MovingHardGeometry.hardMeasure c a.val).halfDensity ze.2.2.1 : ℂ) *
        MovingComplement.fillingWave (fill S hm a) i.1.1 ze.2.2.2 *
          PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape ze.2.2.1)))
  else 0

theorem measurable_generatorRead (t : x.H.E) (i : MovingComplement.Index (digits S m)) :
    Measurable (generatorRead S hm a t i) := by
  have hphase : Measurable (fun ze : Base × Ordered a.val => a.val.phase b.b ze.1.1) :=
    (measurable_phase a.val b.b).comp measurable_fst.fst
  have ht : Measurable (fun ze : Base × Ordered a.val => OccupationRead.read x t ze.2.1) :=
    (Lp.stronglyMeasurable (OccupationRead.read x t)).measurable.comp measurable_snd.fst
  have hd : Measurable (fun ze : Base × Ordered a.val =>
      ((MovingHardGeometry.hardMeasure c a.val).halfDensity ze.2.2.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((MovingHardGeometry.hardMeasure c a.val).measurableDensity).comp measurable_snd.snd.fst)
  have hf : Measurable (fun ze : Base × Ordered a.val =>
      MovingComplement.fillingWave (fill S hm a) i.1.1 ze.2.2.2) :=
    (measurable S hm a i.1.1).comp measurable_snd.snd.snd
  have hh : Measurable (fun ze : Base × Ordered a.val =>
      PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape ze.2.2.1)) :=
    (PrivateCellHard.hard_measurable c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2).comp
      ((vacancyShape_measurable _).comp measurable_snd.snd.fst)
  exact ((hphase.mul (ht.mul ((hd.mul hf).mul hh))).ite
    ((measurable_domain a.val S.first).preimage measurable_fst) measurable_const)

theorem generatorRead_ae (t : x.H.E) (i : MovingComplement.Index (digits S m)) (z : Base) :
    (fun e => generatorRead S hm a t i (z,e))
      =ᵐ[occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
      localRead S hm a z
        ((product S a).split.pair t ((product S a).basis i)) := by
  by_cases hz : a.val.fibreDomain S.first z.1 z.2
  · let X := product S a
    let K := fibre S hm a hz
    have hr := PrivateCellHard.complementRead_raw X z.1 z.2
      (filling S hm a) (supported S hm a hz) i
    have he := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer (X.split.pair t (X.basis i))))
    filter_upwards [K.readPair t (K.complement (X.basis i)),
      Measure.quasiMeasurePreserving_fst.ae (OccupationRead.read_ae x t),
      Measure.quasiMeasurePreserving_snd.ae hr, he] with e hp ht hc hs
    rw [generatorRead, ite_eq_left hz, localRead, dite_eq_left hz]
    change _ = (a.val.phase b.b z.1 • K.read (K.transfer (X.split.pair t (X.basis i)))) e
    rw [hs, Pi.smul_apply, smul_eq_mul, K.onPair, hp, ← ht]
    exact congrArg (fun w => a.val.phase b.b z.1 * (OccupationRead.read x t e.1 * w)) hc.symm
  · simpa only [generatorRead, ite_eq_right hz, localRead, dite_eq_right hz, zero_apply, Pi.zero_def]
      using (Lp.coeFn_zero ℂ 2 (occupationMeasure.prod
        ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))).symm

abbrev pairGenerators := MovingFieldGenerators.pairGenerators (N := fun _ => digits S m)
  (first := S.first) x a (positive S m)

theorem dense_pairGenerators :
    Dense (Submodule.span ℂ (pairGenerators S a) : Set (product S a).internal.E) :=
  MovingFieldGenerators.dense_pairGenerators (N := fun _ => digits S m) (first := S.first)
    x a (positive S m)

/-- Choose a measurable coefficient for each member of the dense set of
physical pairs. The field read is independent of the witness for membership. -/
def pairRead (v : pairGenerators S a) : Base × Ordered a.val → ℂ :=
  generatorRead S hm a v.property.choose.1 v.property.choose.2

theorem measurable_pairRead (v : pairGenerators S a) :
    Measurable (pairRead S hm a v) :=
  measurable_generatorRead S hm a _ _

theorem pairRead_ae (v : pairGenerators S a) (z : Base) :
    (fun e => pairRead S hm a v (z,e))
      =ᵐ[occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
      localRead S hm a z v := by
  have hv := v.property.choose_spec
  change (product S a).split.pair v.property.choose.1
    ((product S a).basis v.property.choose.2) = v at hv
  have hr := generatorRead_ae S hm a
    v.property.choose.1 v.property.choose.2 z
  rw [hv] at hr
  exact hr


end QG.Scalar.Binding.PrivateMovingCell
