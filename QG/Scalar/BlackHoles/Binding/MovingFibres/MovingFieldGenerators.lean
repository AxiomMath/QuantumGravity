import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalFibre
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphRead

/-! Measurable generators for the exact recoiling fibre field. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open QG.Recognition (totalSpan)
open scoped InnerProductSpace

set_option maxHeartbeats 1200000
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingFieldGenerators

open MovingFillingFamilies

abbrev Base := ℝ × Space3
abbrev Ordered (a : Cell) := Occupation × (Shell a.hardCount × Occupation)

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

abbrev product := MovingCellSections.product (a := a.val) (first := first) x hN

theorem measurable_domain (a : Cell) (first : ℕ) :
    MeasurableSet {z : Base | a.fibreDomain first z.1 z.2} := by
  classical
  by_cases hfirst : first ≤ a.scaleIndex
  · by_cases hband : a.band.Nonempty
    · have hS₁ : MeasurableSet {z : Base | z.1 ∈ Set.Ioo (r a.dyad / 4) (3 * r a.dyad)} :=
        measurable_fst measurableSet_Ioo
      have hS₂ : MeasurableSet {z : Base | |z.1 - a.mid| ≤
          (r a.dyad) ^ (-1/4:ℝ) + (r a.dyad) ^ (-2:ℝ)} :=
        measurableSet_le (measurable_fst.sub_const a.mid).abs measurable_const
      have hS₃ : MeasurableSet {z : Base | ‖z.2‖ ≤ r a.dyad / 500} :=
        measurableSet_le measurable_snd.norm measurable_const
      convert hS₁.inter (hS₂.inter hS₃) using 1
      ext z
      simp only [Cell.fibreDomain, Set.mem_ofPred_eq, hfirst, hband, true_and, Set.mem_inter_iff]
    · simp [Cell.fibreDomain, hband]
  · simp [Cell.fibreDomain, hfirst]

theorem measurable_phase (a : Cell) (s : ℝ) : Measurable (a.phase s) := by
  unfold Cell.phase cis
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_id.pow_const (2 : ℕ))).div_const 2)))

def localRead (z : Base) : (product (first := first) x a hN).internal.E →L[ℂ]
    Lp ℂ 2 (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)) :=
  if hz : a.val.fibreDomain first z.1 z.2 then
    let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
    a.val.phase b.b z.1 • (K.read.comp K.transfer).toContinuousLinearMap
  else 0

theorem localRead_bound (z : Base) : ‖localRead (first := first) x F a hN hmargin z‖ ≤ 1 := by
  by_cases hz : a.val.fibreDomain first z.1 z.2
  · let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
    rw [localRead, dite_eq_left hz, norm_smul, show ‖a.val.phase b.b z.1‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact (K.read.comp K.transfer).norm_toContinuousLinearMap_le
  · simp [localRead, hz]

theorem localRead_norm (z : Base) (hz : a.val.fibreDomain first z.1 z.2)
    (u : (product (first := first) x a hN).internal.E) :
    ‖localRead x F a hN hmargin z u‖ = ‖u‖ := by
  let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
  rw [localRead, dite_eq_left hz]
  change ‖a.val.phase b.b z.1 • K.read (K.transfer u)‖ = ‖u‖
  rw [norm_smul, show ‖a.val.phase b.b z.1‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
    one_mul, K.read.norm_map, K.transfer.norm_map]

/-- The literal filling, signed hard profile, Jacobian and travelling read. -/
def generatorRead (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    (ze : Base × Ordered a.val) : ℂ :=
  if a.val.fibreDomain first ze.1.1 ze.1.2 then
    a.val.phase b.b ze.1.1 * (OccupationRead.read x t ze.2.1 *
      (((MovingHardGeometry.hardMeasure c a.val).halfDensity ze.2.2.1 : ℂ) *
        MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i.1.1 ze.2.2.2 *
          MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape ze.2.2.1)))
  else 0

local instance : MeasurableSingletonClass Component where
  measurableSet_singleton
    | .inl j => by
      simpa only [Set.image_singleton] using (measurableSet_singleton j).inl_image
    | .inr j => by
      simpa only [Set.image_singleton] using (measurableSet_singleton j).inr_image

private theorem measurable_fillingWave (i : ℕ) :
    Measurable (MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i) := by
  change Measurable (fun q : Occupation => MovingMarkerFilling.fill F c a q.1 i q.2.1 q.2.2)
  rw [measurable_iff_comap_le]
  change _ ≤ ⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance
  refine le_iInf fun n => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_from_prod_countable_left fun σ =>
    MovingMarkerFilling.fill_measurable F c a n i σ)

theorem measurable_generatorRead (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    Measurable (generatorRead (first := first) x F a t i) := by
  have hphase : Measurable (fun ze : Base × Ordered a.val => a.val.phase b.b ze.1.1) :=
    (measurable_phase a.val b.b).comp measurable_fst.fst
  have ht : Measurable (fun ze : Base × Ordered a.val => OccupationRead.read x t ze.2.1) :=
    (Lp.stronglyMeasurable (OccupationRead.read x t)).measurable.comp measurable_snd.fst
  have hd : Measurable (fun ze : Base × Ordered a.val =>
      ((MovingHardGeometry.hardMeasure c a.val).halfDensity ze.2.2.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((MovingHardGeometry.hardMeasure c a.val).measurableDensity).comp measurable_snd.snd.fst)
  have hf : Measurable (fun ze : Base × Ordered a.val =>
      MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i.1.1 ze.2.2.2) :=
    (measurable_fillingWave F a i.1.1).comp measurable_snd.snd.snd
  have hh : Measurable (fun ze : Base × Ordered a.val =>
      MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape ze.2.2.1)) :=
    (MovingComplement.hard_measurable c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2).comp
      ((vacancyShape_measurable _).comp measurable_snd.snd.fst)
  exact ((hphase.mul (ht.mul ((hd.mul hf).mul hh))).ite
    ((measurable_domain a.val first).preimage measurable_fst) measurable_const)

theorem generatorRead_ae (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) (z : Base) :
    (fun e => generatorRead (first := first) x F a t i (z,e))
      =ᵐ[occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
      localRead (first := first) x F a hN hmargin z
        ((product (first := first) x a hN).split.pair t ((product (first := first) x a hN).basis i)) := by
  by_cases hz : a.val.fibreDomain first z.1 z.2
  · let X := product (first := first) x a hN
    let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
    have hr := MovingComplement.complementRead_raw X z.1 z.2
      (MovingPhysicalFibre.filling x F a) (MovingPhysicalFibre.supported F a hz hmargin) i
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

/-- Travelling states paired with one complementary basis vector span densely. -/
def pairGenerators : Set (product (first := first) x a hN).internal.E :=
  Set.range fun ti : x.H.E × MovingComplement.Index (N (rowCell a)) =>
    (product (first := first) x a hN).split.pair ti.1 ((product (first := first) x a hN).basis ti.2)

theorem dense_pairGenerators :
    Dense (Submodule.span ℂ (pairGenerators (first := first) x a hN) :
      Set (product (first := first) x a hN).internal.E) := by
  intro v
  change (MovingCellInternal.internal x.H (N (rowCell a))).E at v
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
    (.of_forall fun s => Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_)
  refine ⟨(v i, i), lp.ext (funext fun j => ?_)⟩
  change (MovingCellInternal.split x.H (N (rowCell a))).pair (v i)
    (MovingCellInternal.basis (N (rowCell a)) i) j = (lp.single (E := fun _ : MovingCellInternal.Allowed (N (rowCell a)) => x.H.E) 2 i (v i)) j
  rw [MovingCellInternal.split_pair_apply,
    orthonormal_iff_ite.mp (MovingCellInternal.basis (N (rowCell a))).orthonormal, lp.single_apply]
  by_cases h : j = i <;> simp [h]

/-- Choose a measurable coefficient for each member of the dense set of
physical pairs. The field read is independent of the witness for membership. -/
def pairRead (v : pairGenerators (first := first) x a hN) : Base × Ordered a.val → ℂ :=
  generatorRead (first := first) x F a v.property.choose.1 v.property.choose.2

theorem measurable_pairRead (v : pairGenerators (first := first) x a hN) :
    Measurable (pairRead (first := first) x F a hN v) :=
  measurable_generatorRead x F a _ _

theorem pairRead_ae (v : pairGenerators (first := first) x a hN) (z : Base) :
    (fun e => pairRead (first := first) x F a hN v (z,e))
      =ᵐ[occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
      localRead (first := first) x F a hN hmargin z v := by
  have hv := v.property.choose_spec
  change (product (first := first) x a hN).split.pair v.property.choose.1
    ((product (first := first) x a hN).basis v.property.choose.2) = v at hv
  have hr := generatorRead_ae (first := first) x F a hN hmargin
    v.property.choose.1 v.property.choose.2 z
  rw [hv] at hr
  exact hr

end QG.Scalar.Binding.MovingFieldGenerators
