import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

/-! Total-momentum cut on the physical attachment of the marked filling. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base raw
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingCut

open PrivateSchedule (Schedule digits)
open MovingCellCoefficients (State)
open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical ae_shell_iff)
open HardFibreProduct (remainderMomentum)
open MovingBlockSymmetrization (orderedCoefficient occupationSector AdmissibleOccupations
  attachOccupations attachOccupations_wave movingBands movingBands_disjoint)
open MovingAttachmentMomentum (input curry_input)
open PrivateMovingCell (product localRead generatorRead generatorRead_ae dense_pairGenerators)
open PrivateMovingBridge (bridge raw raw_ae)
open private shifted occupation_cut coordinateMap coordinateMap_pair graphEvent graphEvent_measurable
  occupationSector_cut from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum
open private indicatorValue_ae indicatorCLM from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
open private momentum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

set_option maxHeartbeats 1800000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private theorem localRead_cut {E : Set Space3} (hE : MeasurableSet E) (z : Base)
    (u : (product S a).internal.E) :
    ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
      localRead S hm a z
        (coordinateMap x (digits S m) (RowMomentum.cut x (shifted z.2 E)) u) e =
        if (z,e) ∈ graphEvent c a.val E then localRead S hm a z u e else 0 := by
  let X := product S a
  let μ := occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)
  let K := localRead S hm a z
  let T := RowMomentum.cut x (shifted z.2 E)
  let A : X.internal.E →L[ℂ] X.internal.E := coordinateMap x (digits S m) T
  let D : Set (Ordered a.val) := {e | (z,e) ∈ graphEvent c a.val E}
  have hD : MeasurableSet D :=
    (graphEvent_measurable c a.val hE).preimage (measurable_const.prodMk measurable_id)
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := indicatorCLM hD
  have hKL : K.comp A = L.comp K := by
    apply ContinuousLinearMap.ext_on (dense_pairGenerators S a)
    intro v hv
    rcases hv with ⟨⟨t,i⟩,rfl⟩
    let u' := X.split.pair t (X.basis i)
    let w' := X.split.pair (T t) (X.basis i)
    have hp : A u' = w' := coordinateMap_pair x (digits S m) T t i
    change K (A u') = L (K u')
    rw [hp]
    apply Lp.ext
    filter_upwards [generatorRead_ae S hm a t i z,
      generatorRead_ae S hm a (T t) i z,
      indicatorValue_ae hD (K u'),
      Measure.quasiMeasurePreserving_fst.ae (occupation_cut x z.2 hE t)] with e ht hw hI hc
    change K w' e = L (K u') e
    change generatorRead S hm a t i (z,e) = K u' e at ht
    change generatorRead S hm a (T t) i (z,e) = K w' e at hw
    change L (K u') e = D.indicator (K u') e at hI
    rw [← hw, hI, indicator_apply]
    unfold generatorRead
    change OccupationRead.read x (T t) e.1 = if e ∈ D then _ else 0 at hc
    by_cases hz : a.val.fibreDomain S.first z.1 z.2
    · rw [ite_eq_left hz, hc]
      by_cases he : e ∈ D
      · rw [ite_eq_left he, ← ht, generatorRead, ite_eq_left hz, ite_eq_left he]
      · simp only [ite_eq_right he, zero_mul, mul_zero]
    · simp only [ite_eq_right hz, ← ht, generatorRead, ite_self]
  have he : K (A u) = L (K u) := congrArg (fun M : X.internal.E →L[ℂ] Lp ℂ 2 μ => M u) hKL
  filter_upwards [indicatorValue_ae hD (K u)] with e h
  rw [show localRead S hm a z
    (coordinateMap x (digits S m) (RowMomentum.cut x (shifted z.2 E)) u) e = (L (K u)) e from
      congrArg (fun f : Lp ℂ 2 μ => f e) he]
  exact h.trans (indicator_apply _ _ _)

/-- Cutting a moving state multiplies its actual graph read by the physical
total-momentum indicator. -/
theorem graph_read_cut {E : Set Space3} (hE : MeasurableSet E)
    (v : State a.val c S.first (digits S m)) :
    let B := bridge S hm a
    ∀ᵐ ze ∂B.graphMeasure,
      B.read (MovingCellSections.curry x (input hE v)) ze =
        if ze ∈ graphEvent c a.val E then B.read (MovingCellSections.curry x v) ze else 0 := by
  let X := product S a
  let B := bridge S hm a
  let u : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x v
  let w : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x (input hE v)
  let D := graphEvent c a.val E
  let g (ze : Base × Ordered a.val) := if ze ∈ D then B.read u ze else 0
  have hg : Measurable g :=
    Measurable.ite (graphEvent_measurable c a.val hE)
      (Lp.stronglyMeasurable (B.read u)).measurable measurable_const
  change ∀ᵐ ze ∂B.graphMeasure, B.read w ze = g ze
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read w)).measurable hg)
  filter_upwards [B.slices u, B.slices w, curry_input x hE v] with z hu hw hz
  have hz' : w z = coordinateMap x (digits S m) (RowMomentum.cut x (shifted z.2 E)) (u z) :=
    lp.ext (funext hz)
  have hc := localRead_cut S hm a hE z (u z)
  filter_upwards [hu, hw, hc] with e h₁ h₂ h₃
  exact h₂.trans ((congrArg (fun y => localRead S hm a z y e) hz').trans
    (h₃.trans (congrArg (fun y => if (z,e) ∈ D then y else 0) h₁.symm)))

open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

/-- The physical coefficient on each fixed occupation branch carries the
indicator of total momentum in the appended shell. -/
theorem raw_cut {E : Set Space3} (hE : MeasurableSet E)
    (v : State a.val c S.first (digits S m)) (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        raw S hm a (input hE v) n l q t f =
          if Body.momentum c (appendBlocks n a.val.hardCount l q) ∈ E
            then raw S hm a v n l q t f else 0 := by
  let B := bridge S hm a
  have hg := B.physicalLaw.quasiMeasurePreserving.ae (graph_read_cut S hm a hE v)
  have hbranch := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  filter_upwards [hbranch t f, raw_ae S hm a (input hE v) t f, raw_ae S hm a v t f]
    with q hq hL hR
  let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
  change B.read (MovingCellSections.curry x (input hE v)) (physical c a.val e) =
    if physical c a.val e ∈ graphEvent c a.val E
      then B.read (MovingCellSections.curry x v) (physical c a.val e) else 0 at hq
  have hmomentum : Body.momentum c (appendBlocks n a.val.hardCount l q) =
      (physical c a.val e).1.2 + remainderMomentum c e.1 := by
    change Body.momentum c (Fin.append q.1 (Fin.append q.2.1 q.2.2)) =
      (Body.momentum c q.2.1 + Body.momentum c q.2.2) + Body.momentum c q.1
    rw [momentum_append, momentum_append, add_comm]
  exact hL.trans (hq.trans (by
    change (if (physical c a.val e).1.2 + remainderMomentum c e.1 ∈ E
      then B.read (MovingCellSections.curry x v) (physical c a.val e) else 0) = _
    rw [hmomentum, hR]))

private theorem ordered_cut {E : Set Space3} (hE : MeasurableSet E)
    (v : State a.val c S.first (digits S m)) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (raw S hm a (input hE v) n l) k σ =
        if Body.momentum c k ∈ E
          then orderedCoefficient (raw S hm a v n l) k σ else 0 := by
  let A := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map A _ = volume at hmap
  rw [← hmap, A.measurableEmbedding.ae_map_iff]
  filter_upwards [raw_cut S hm a hE v n l] with q hq σ
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (raw S hm a (input hE v) n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) =
      if Body.momentum c (appendBlocks n a.val.hardCount l q) ∈ E
        then orderedCoefficient (raw S hm a v n l)
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) else 0
  simp only [orderedCoefficient, Equiv.symm_apply_apply]
  by_cases hh : s.2.1 = fun _ => sc
  · simp only [ite_eq_left hh]
    exact hq s.1 s.2.2
  · simp only [ite_eq_right hh, ite_self]

-- The same momentum cut on the assigned state and its attached Fock vector.
theorem attach_cut {E : Set Space3} (hE : MeasurableSet E)
    (v : State a.val c S.first (digits S m))
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale) (raw S hm a (input hE v))) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      RowMomentum.cut x E (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  let w := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg
  let w' := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg'
  change w' = RowMomentum.cut x E w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (RowMomentum.cut x E w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (raw S hm a v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (raw S hm a (input hE v)) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg' d
  have hp := occupationSector_cut (ordered_cut S hm a hE v) d
  filter_upwards [hL, hR, hp, RowMomentum.cut_wave x hE d w] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₂, h₃ σ, h₄, h₁]
  by_cases hmem : Body.momentum c k ∈ E <;> simp [hmem]

end QG.Scalar.Binding.PrivateMovingCut
