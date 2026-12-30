import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign

/-! Scalar sign of the private moving attachment with mixed filling spins. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base weight
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Binding.PrivateMovingSign

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (ae_shell_iff)
open MovingBlockSymmetrization (AdmissibleOccupations attachOccupations attachOccupations_wave
  movingBands movingBands_disjoint occupationSector orderedCoefficient)
open MovingAttachmentSign (input curry_input)
open PrivateMovingCell (product localRead generatorRead generatorRead_ae dense_pairGenerators)
open PrivateSchedule (Schedule digits)
open RowSign (weight)
open private coordinateMap coordinateMap_pair from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum
open private hardSign travelSign graphWeight graphWeight_measurable graphWeight_norm occupation_sign
  weightedCLM weighted_ae weight_append weight_scalar occupationSector_sign
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
  (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private theorem localRead_sign (z : Base) (u : (product S a).internal.E) :
    ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
      localRead S hm a z (coordinateMap x (digits S m) (travelSign x a.val) u) e =
        graphWeight a.val (z, e) * localRead S hm a z u e := by
  let X := product S a
  let μ := occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)
  let K := localRead S hm a z
  let T := travelSign x a.val
  let A : X.internal.E →L[ℂ] X.internal.E := coordinateMap x (digits S m) T
  have hmeas : Measurable (fun e : Ordered a.val => graphWeight a.val (z, e)) :=
    (graphWeight_measurable a.val).comp (measurable_const.prodMk measurable_id)
  have hn (e : Ordered a.val) : ‖graphWeight a.val (z, e)‖ = 1 := graphWeight_norm a.val (z, e)
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := weightedCLM hmeas hn
  have hKL : K.comp A = L.comp K := by
    apply ContinuousLinearMap.ext_on (dense_pairGenerators S a)
    rintro _ ⟨⟨t, i⟩, rfl⟩
    let u' := X.split.pair t (X.basis i)
    let w' := X.split.pair (T t) (X.basis i)
    have hp : A u' = w' := coordinateMap_pair x (digits S m) T t i
    change K (A u') = L (K u')
    rw [hp]
    apply Lp.ext
    filter_upwards [generatorRead_ae S hm a t i z, generatorRead_ae S hm a (T t) i z,
      weighted_ae hmeas hn (K u'),
      Measure.quasiMeasurePreserving_fst.ae (occupation_sign x a.val t)] with e ht hw hL hc
    change K w' e = L (K u') e
    change generatorRead S hm a t i (z, e) = K u' e at ht
    change generatorRead S hm a (T t) i (z, e) = K w' e at hw
    change L (K u') e = graphWeight a.val (z, e) * K u' e at hL
    change OccupationRead.read x (T t) e.1 = graphWeight a.val (z, e) * _ at hc
    rw [← hw, hL, ← ht]
    unfold generatorRead
    by_cases hz : a.val.fibreDomain S.first z.1 z.2
    · rw [ite_eq_left hz, ite_eq_left hz, hc]
      ring
    · simp only [ite_eq_right hz, mul_zero]
  have he : K (A u) = L (K u) := congrArg (fun M : X.internal.E →L[ℂ] Lp ℂ 2 μ => M u) hKL
  filter_upwards [weighted_ae hmeas hn (K u)] with e hw
  exact (congrArg (fun f : Lp ℂ 2 μ => f e) he).trans hw

variable (v : MovingCellCoefficients.State a.val c S.first (digits S m))

private theorem graph_read_sign :
    let B := PrivateMovingBridge.bridge S hm a
    ∀ᵐ ze ∂B.graphMeasure,
      B.read (MovingCellSections.curry x (input v)) ze =
        graphWeight a.val ze * B.read (MovingCellSections.curry x v) ze := by
  let X := product S a
  let B := PrivateMovingBridge.bridge S hm a
  let u : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x v
  let w : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x (input v)
  let g (ze : Base × Ordered a.val) := graphWeight a.val ze * B.read u ze
  have hmeas : Measurable g :=
    (graphWeight_measurable a.val).mul (Lp.stronglyMeasurable (B.read u)).measurable
  change ∀ᵐ ze ∂B.graphMeasure, B.read w ze = g ze
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read w)).measurable hmeas)
  filter_upwards [B.slices u, B.slices w, curry_input x v] with z hu hw hz
  have hz' : w z = coordinateMap x (digits S m) (travelSign x a.val) (u z) := lp.ext (funext hz)
  filter_upwards [hu, hw, localRead_sign S hm a z (u z)] with e h₁ h₂ h₃
  exact h₂.trans ((congrArg (fun y => localRead S hm a z y e) hz').trans
    (h₃.trans (congrArg (graphWeight a.val (z, e) * ·) h₁.symm)))

private theorem raw_sign (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        PrivateMovingBridge.raw S hm a (input v) n l q t f =
          (hardSign a.val * weight t) * PrivateMovingBridge.raw S hm a v n l q t f := by
  let B := PrivateMovingBridge.bridge S hm a
  have hg := B.physicalLaw.quasiMeasurePreserving.ae (graph_read_sign S hm a v)
  have hbranch := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  filter_upwards [hbranch t f, PrivateMovingBridge.raw_ae S hm a (input v) t f,
    PrivateMovingBridge.raw_ae S hm a v t f] with q hq hL hR
  exact hL.trans (hq.trans (congrArg ((hardSign a.val * weight t) * ·) hR.symm))

private theorem weight_fill {l i : ℕ} {k : Shell l} {σ : Spins l}
    (hi : PrivateMovingCell.fill S hm a l i k σ ≠ 0) : weight σ = 1 := by
  obtain ⟨_, ⟨_, _, _, _, _, _, hEven, _⟩, _, _⟩ := PrivateMovingCell.support S hm a hi
  rw [weight, ← Finset.prod_filter, Finset.prod_const, hEven.neg_one_pow]

set_option maxHeartbeats 1800000 in
private theorem ordered_sign (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (PrivateMovingBridge.raw S hm a (input v) n l) k σ =
        weight σ * orderedCoefficient (PrivateMovingBridge.raw S hm a v n l) k σ := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  have hs := (ae_shell_iff (a := a.val)).mp (PrivateMovingSupport.graph_ordered_support S hm a v) n l
  filter_upwards [raw_sign S hm a v n l,
    ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
      (PrivateMovingBridge.raw_ae S hm a v t f).and (hs t f)] with q hq hS σ
  obtain ⟨s, rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (PrivateMovingBridge.raw S hm a (input v) n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) =
      weight (appendBlocks n a.val.hardCount l s) *
        orderedCoefficient (PrivateMovingBridge.raw S hm a v n l)
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s)
  simp only [orderedCoefficient, Equiv.symm_apply_apply]
  by_cases hh : s.2.1 = fun _ => sc
  · simp only [ite_eq_left hh, hq s.1 s.2.2]
    by_cases hz : PrivateMovingBridge.raw S hm a v n l q s.1 s.2.2 = 0
    · simp only [hz, mul_zero]
    · obtain ⟨he, hsupport⟩ := hS s.1 s.2.2
      obtain ⟨i, hi⟩ := (hsupport fun hzero => hz (he.trans hzero)).digit
      have hfill : weight s.2.2 = 1 := weight_fill S hm a hi
      have hw : weight (appendBlocks n a.val.hardCount l s) = hardSign a.val * weight s.1 := by
        change weight (Fin.append s.1 (Fin.append s.2.1 s.2.2)) = _
        rw [hh, weight_append, weight_append, weight_scalar, hfill, mul_one, mul_comm]
        rfl
      exact congrArg (fun z : ℂ => z * PrivateMovingBridge.raw S hm a v n l q s.1 s.2.2) hw.symm
  · simp only [ite_eq_right hh, mul_zero]

set_option maxHeartbeats 1800000 in
/-- The private attachment intertwines the signed moving input with the physical scalar sign. -/
theorem attach_sign
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a (input v))) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      x.θ.boundary.symmetry.sign (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  let w := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg
  let w' := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg'
  let T := x.θ.boundary.symmetry
  change w' = T.sign w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (T.sign w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (PrivateMovingBridge.raw S hm a v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (PrivateMovingBridge.raw S hm a (input v)) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg' d
  have hp := occupationSector_sign (ordered_sign S hm a v) d
  filter_upwards [hL, hR, hp, RowSign.wave_sign T d w] with k h₁ h₂ h₃ h₄
  funext σ
  exact (congrFun h₂ σ).trans ((h₃ σ).trans
    ((congrArg (weight σ * ·) (congrFun h₁ σ).symm).trans (h₄ σ).symm))

end QG.Scalar.Binding.PrivateMovingSign
