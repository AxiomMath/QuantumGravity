import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate

/-! Conjugate reflection of the two signed marked-code graph reads. -/

noncomputable section

set_option maxHeartbeats 2200000

open Filter MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open QG.Canonical.BindingRanges (shape)
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Binding.PrivateMovingMate

open PrivateSchedule (Schedule digits)
open MovingFillingFamilies (ActiveCell mate)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical shellMeasure physical_measurableEmbedding)
open MovingGraphMate (baseNeg baseNeg_preserving occupationNeg occupation_read_mate orderedNeg
  orderedNeg_preserving physical_neg activeGraphNeg internalMate sectionMate sectionMate_ae)
open PrivateMovingCell
open PrivateMovingBridge
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private vacancyShape_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
open private shellNeg_preserving domain_neg conjOp zero_of_indicators internalMate_pair
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

local notation "B" => bridge S hm a
local notation "B'" => bridge S hm (mate a)

theorem graphNeg_preserving :
    MeasurePreserving (activeGraphNeg a) (B).graphMeasure (B').graphMeasure := by
  have hmeas : Measurable (activeGraphNeg a) :=
    baseNeg_preserving.measurable.prodMap (orderedNeg_preserving a.val).measurable
  refine ⟨hmeas, ?_⟩
  rw [← (B).physicalLaw.map_eq, Measure.map_map hmeas (B).physicalLaw.measurable]
  have h : activeGraphNeg a ∘ physical c a.val = physical c (mate a).val ∘ orderedNeg a.val :=
    funext fun e => (physical_neg c a.val e).symm
  rw [h]
  exact ((B').physicalLaw.comp (orderedNeg_preserving a.val)).map_eq

/-- At the actual digit labels, filling representatives reflect almost everywhere on occupation measure. -/
theorem filling_read_mate (i : Fin (digits S m)) :
    ∀ᵐ e ∂occupationMeasure,
      MovingComplement.fillingWave (PrivateMovingCell.fill S hm (mate a)) i (occupationNeg e) =
        conj (MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i e) := by
  apply ae_occupation_iff.mpr
  rintro ⟨l, σ⟩
  have haxis : axis S hm (mate a) (ket i) =
      x.θ.boundary.symmetry.mate (axis S hm a (ket i)) :=
    PrivatePhysicalCode.digit_mate (S.family m hm) a i
  let v := axis S hm a (ket i)
  have hneg := (shellNeg_preserving l).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F x.θ.boundary.symmetry v l)
  filter_upwards [(shellNeg_preserving l).quasiMeasurePreserving.ae (fill_ae S hm (mate a) i l),
    fill_ae S hm a i l, hneg] with k h₁ h₂ h₃
  change PrivateMovingCell.fill S hm (mate a) l i (-k) =
    x.F.wave l (axis S hm (mate a) (ket i)) (-k) at h₁
  change PrivateMovingCell.fill S hm a l i k = x.F.wave l v k at h₂
  change x.F.wave l (x.θ.boundary.symmetry.mate v) (-k) =
    QG.Boson.mateSector (x.F.wave l v) (-k) at h₃
  change PrivateMovingCell.fill S hm (mate a) l i (-k) σ =
    conj (PrivateMovingCell.fill S hm a l i k σ)
  rw [h₁, h₂, haxis, h₃, QG.Boson.mateSector, neg_neg]

private theorem density_neg (k : Shell a.val.hardCount) :
    (MovingHardGeometry.hardMeasure c (mate a).val).halfDensity (-k) =
      (MovingHardGeometry.hardMeasure c a.val).halfDensity k :=
  (MovingHardGeometry.hardMeasure c a.val).rotate (LinearIsometryEquiv.neg ℝ) k

private theorem generators_ordered_mate (t : x.H.E) (i : MovingComplement.Index (digits S m)) :
    ∀ᵐ e ∂shellMeasure a.val,
      generatorRead S hm (mate a) (x.θ.boundary.symmetry.mate t) i
        (activeGraphNeg a (physical c a.val e)) =
        conj (generatorRead S hm a t i (physical c a.val e)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (occupation_read_mate x t),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (filling_read_mate S hm a ⟨i.1.1, i.2.1⟩))] with e he hf
  let z := (physical c a.val e).1
  change OccupationRead.read x (x.θ.boundary.symmetry.mate t) (occupationNeg e.1) =
    conj (OccupationRead.read x t e.1) at he
  change MovingComplement.fillingWave (PrivateMovingCell.fill S hm (mate a)) i.1.1
      (occupationNeg e.2.2) =
    conj (MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i.1.1 e.2.2) at hf
  have hdomain := domain_neg a.val S.first z
  change generatorRead S hm (mate a) (x.θ.boundary.symmetry.mate t) i
      (baseNeg z, occupationNeg e.1, -e.2.1, occupationNeg e.2.2) =
    conj (generatorRead S hm a t i (z,e))
  unfold generatorRead
  rw [show (mate a).val.fibreDomain S.first (baseNeg z).1 (baseNeg z).2 ↔ _ from hdomain]
  by_cases hz : a.val.fibreDomain S.first z.1 z.2
  · rw [ite_eq_left hz, ite_eq_left hz, he, hf, density_neg]
    have hp : (mate a).val.phase b.b (baseNeg z).1 = conj (a.val.phase b.b z.1) :=
      Cell.phase_mate a.val b.b z.1
    have hh := (congrArg
      (PrivateCellHard.hard c a.val.mate i.1.2.1 i.1.2.2.1 i.1.2.2.2)
      (vacancyShape_neg e.2.1)).trans
        (PrivateCellHard.hard_mate c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape e.2.1))
    change PrivateCellHard.hard c (mate a).val i.1.2.1 i.1.2.2.1 i.1.2.2.2
      (shape (-e.2.1)) = _ at hh
    simp only [hp, hh, map_mul, Complex.conj_ofReal]
  · simp only [ite_eq_right hz, map_zero]

theorem generator_mate (t : x.H.E) (i : MovingComplement.Index (digits S m)) :
    ∀ᵐ ze ∂(B).graphMeasure,
      generatorRead S hm (mate a) (x.θ.boundary.symmetry.mate t) i (activeGraphNeg a ze) =
        conj (generatorRead S hm a t i ze) := by
  rw [← (B).physicalLaw.map_eq]
  exact (physical_measurableEmbedding (c := c) a.val).ae_map_iff.mpr
    (generators_ordered_mate S hm a t i)

private theorem read_mask (v : (product S a).internal.E)
    (u : Lp (product S a).internal.E 2 (volume : Measure Base))
    (R : Base × Ordered a.val → ℂ) (hR : Measurable R)
    (hRK : ∀ z : Base, (fun e => R (z,e)) =ᵐ[occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)] localRead S hm a z v)
    (s : Set Base) (hs : MeasurableSet s)
    (hu : ∀ᵐ z ∂(volume : Measure Base), u z = if z ∈ s then v else 0) :
    ((B).read u : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure]
      fun ze => if ze.1 ∈ s then R ze else 0 := by
  let G (ze : Base × Ordered a.val) : ℂ := if ze.1 ∈ s then R ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst) hR measurable_const
  apply (B).ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable ((B).read u)).measurable hG)
  filter_upwards [(B).slices u, hu] with z hz hw
  by_cases hz' : z ∈ s
  · rw [hw, ite_eq_left hz'] at hz
    exact hz.trans <| (hRK z).symm.mono (fun e he => by simpa only [G, ite_eq_left hz'] using he)
  · rw [hw, ite_eq_right hz', map_zero] at hz
    exact hz.trans ((Lp.coeFn_zero ℂ 2 _).mono
      (fun e he => by simpa only [G, ite_eq_right hz', Pi.zero_apply] using he))

/-- The actual graph read intertwines coordinatewise travelling mate and
conjugate reflection of the whole ordered physical tuple. -/
theorem graph_read_mate (u : Lp ((product S a).internal.E) 2 (volume : Measure Base)) :
    ∀ᵐ ze ∂(B).graphMeasure,
      (B').read (sectionMate x (digits S m) u) (activeGraphNeg a ze) = conj ((B).read u ze) := by
  let P : Lp ℂ 2 (B').graphMeasure →L[ℂ] Lp ℂ 2 (B).graphMeasure :=
    (Lp.compMeasurePreservingₗᵢ ℂ (activeGraphNeg a) (graphNeg_preserving S hm a)
      (p := 2)).toContinuousLinearMap
  let L : Lp ((product S a).internal.E) 2 (volume : Measure Base) →SL[starRingEnd ℂ]
      Lp ℂ 2 (B).graphMeasure := P.comp ((B').read.comp (sectionMate x (digits S m)))
  let J : Lp ℂ 2 (B).graphMeasure →SL[starRingEnd ℂ] Lp ℂ 2 (B).graphMeasure := conjOp.compLpL 2 (B).graphMeasure
  let V : Lp ((product S a).internal.E) 2 (volume : Measure Base) →SL[starRingEnd ℂ]
      Lp ℂ 2 (B).graphMeasure := J.comp (B).read
  have hL (u : Lp ((product S a).internal.E) 2 (volume : Measure Base)) :
      (L u : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure]
        (fun ze => (B').read (sectionMate x (digits S m) u) (activeGraphNeg a ze)) :=
    Lp.coeFn_compMeasurePreserving ((B').read (sectionMate x (digits S m) u))
      (graphNeg_preserving S hm a)
  have hV (u : Lp ((product S a).internal.E) 2 (volume : Measure Base)) :
      (V u : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure] fun ze => conj ((B).read u ze) :=
    conjOp.coeFn_compLpL ((B).read u)
  have hEq : L u = V u := by
    apply sub_eq_zero.mp
    change (L - V) u = 0
    apply zero_of_indicators _ (pairGenerators S a)
      (dense_pairGenerators S a) ?_ u
    intro v hv s hs hν
    let I : Lp ((product S a).internal.E) 2 (volume : Measure Base) := indicatorConstLp 2 hs hν v
    rcases hv with ⟨⟨t,i⟩,rfl⟩
    have hI : ∀ᵐ z ∂(volume : Measure Base), I z = if z ∈ s then
        (product S a).split.pair t ((product S a).basis i)
        else 0 := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hν)
        (c := (product S a).split.pair t ((product S a).basis i))]
        with z hz
      exact hz.trans (Set.indicator_apply _ _ _)
    let R := generatorRead S hm a t i
    let R' := generatorRead S hm (mate a) (x.θ.boundary.symmetry.mate t) i
    have hRead := read_mask S hm a _ I R (measurable_generatorRead S hm a t i)
      (generatorRead_ae S hm a t i) s hs hI
    have hI' : ∀ᵐ z ∂(volume : Measure Base), sectionMate x (digits S m) I z =
        if z ∈ baseNeg ⁻¹' s then
          (product S (mate a)).split.pair (x.θ.boundary.symmetry.mate t)
            ((product S (mate a)).basis i)
        else 0 := by
      filter_upwards [sectionMate_ae x (digits S m) I, baseNeg_preserving.quasiMeasurePreserving.ae hI]
        with z hz hi
      refine hz.trans ((congrArg (internalMate x (digits S m)) hi).trans ?_)
      change _ = if baseNeg z ∈ s then _ else 0
      by_cases hm : baseNeg z ∈ s
      · exact (congrArg (internalMate x (digits S m)) (ite_eq_left hm)).trans
          ((internalMate_pair x (digits S m) t i).trans (ite_eq_left hm).symm)
      · exact (congrArg (internalMate x (digits S m)) (ite_eq_right hm)).trans
          ((map_zero (internalMate x (digits S m))).trans (ite_eq_right hm).symm)
    have hRead' := read_mask S hm (mate a) _ (sectionMate x (digits S m) I)
      R' (measurable_generatorRead S hm (mate a) _ i)
      (generatorRead_ae S hm (mate a) _ i)
      (baseNeg ⁻¹' s) (hs.preimage baseNeg_preserving.measurable) hI'
    have hr := (graphNeg_preserving S hm a).quasiMeasurePreserving.ae hRead'
    apply sub_eq_zero.mpr
    change L I = V I
    apply Lp.ext
    filter_upwards [hL I, hV I, hRead, hr, generator_mate S hm a t i]
      with ze hl hv hr hr' hgen
    change (B').read (sectionMate x (digits S m) I) (activeGraphNeg a ze) =
      (if baseNeg (baseNeg ze.1) ∈ s then R' (activeGraphNeg a ze) else 0) at hr'
    change R' (activeGraphNeg a ze) = conj (R ze) at hgen
    rw [hl, hv, hr, hr', hgen]
    have hbase : baseNeg (baseNeg ze.1) = ze.1 := by simp [baseNeg]
    rw [hbase]
    split_ifs <;> simp
  have hLu := hL u
  rw [hEq] at hLu
  exact hLu.symm.trans (hV u)

end QG.Scalar.Binding.PrivateMovingMate
