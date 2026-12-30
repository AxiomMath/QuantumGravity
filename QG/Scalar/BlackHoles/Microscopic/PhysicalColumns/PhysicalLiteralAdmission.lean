import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledSlotRange
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilPrecutSupport

/-! The literal registered slot wave in the original depth-zero enclosure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open QG.Canonical.PolygonView
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalLiteralAdmission

open PhysicalStationaryOpening (Family)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPackedCoefficientSynthesis (JointContinuation jointContinuation coefficient coefficient_identity synthesis
  synthesis_memLp recoilKey keyShape)
open PhysicalOrderedSlotRealization (literalColumn)
open PhysicalOrderedSlotSpectralSupport (literalColumn_occupied)
open PhysicalInstalledSlotRange (literalColumn_ordered)
open PhysicalPolygonRead (OrderedCoordinates OrderedEq orderedWave ordered_sampling chart_pull_ae
  chart_factor_pos orderedMomentumEq_of_rows coordinatesOnly)
open PhysicalOrderedCoefficientMap (coefficientIdentity_unique)
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity
  registeredStationaryPolygon_key_memLp)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private coordinates_restrict_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open private live_arm spent_arm elementary_mem_generators from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

private theorem keyShape_offArm (z : Slot) (e : PartnerFrame.Signs) (j : Fin (O).packed.n)
    (ζ : ℝ) (y : Shape41) (h : (O).polygonChart.armAt y ≠ arm z) :
    keyShape O z e j ζ y = 0 := by
  cases z with
  | resident a m k =>
    change ∑ d, ∑ i, waveGram ((O).packed.v d i) ((O).packed.key j) *
      (O).packed.pulse d ζ * (O).polygonShapes.live a e d i y = 0
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun i _ => ?_
    have hz : (O).polygonShapes.live a e d i y = 0 :=
      not_ne_iff.mp fun hn => h (live_arm (O).polygonShapes hn)
    rw [hz, mul_zero]
  | departed a t =>
    have hz : (O).polygonShapes.spent a e t y = 0 :=
      not_ne_iff.mp fun hn => h (spent_arm (O).polygonShapes hn)
    simp [keyShape, hz]

private theorem wave_sum_smul {ι : Type} [Fintype ι] (W : ι → ℂ) (u : ι → x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (∑ i, W i • u i) k σ = ∑ i, W i * x.F.wave n (u i) k σ := by
  filter_upwards [QG.Scalar.Fields.wave_sum (sectors x) Finset.univ (fun i => W i • u i) n,
    ae_all_iff.mpr fun i => (sectors x).wave_smul n (W i) (u i)] with k h wi σ
  change (sectors x).wave n (∑ i, W i • u i) k σ =
    ∑ i, W i * (sectors x).wave n (u i) k σ
  rw [h]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (wi i) σ

private theorem ordered_sum_smul {ι : Type} [Fintype ι] (W : ι → ℂ) (u : ι → x.H.E)
    (C : OrderedCoordinates (c := c) (x := x) (O).polygonChart) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows (O).frame.μ odd, a ∈ (O).polygonChart.domain odd →
      ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        orderedWave odd n (∑ i, W i • u i) ((O).polygonChart.momenta a) k σ τ =
          ∑ i, W i * orderedWave odd n (u i) ((O).polygonChart.momenta a) k σ τ := by
  have hp := (ordered_sampling c odd n ((O).polygonChart.momenta '' (O).polygonChart.domain odd)).ae
    (wave_sum_smul W u (16 + scalarCount odd + n))
  exact chart_pull_ae (O).polygonChart (C.jacobianMeasurable odd)
    ((Measure.ae_ae_of_ae_prod hp).mono fun q hq => hq.mono fun k hk σ τ =>
      hk (insertSpins odd τ σ))

/-- Every signed radial contribution keeps its actual residual and the
original copy. The signed synthesis of all these contributions is the
literal stationary column in the zeroth admitted space. -/
theorem literalColumn_mem_span {IZ : Iso x.H x.H}
    (D : EmissionSpace.Copies p (O).initial G.bodies.τ G.bodies.C
      (O).d (O).polygonShapes IZ)
    (C : OrderedCoordinates (c := c) (x := x) (O).polygonChart)
    (v : x.H.E) (z : Slot) (hw : Windows key.val G.bodies.C)
    (U : JointContinuation G v z) (hk : ∀ j, MemLp ((O).packed.key j) 2 volume)
    (hrest : ∀ a j, EmissionSpace.Residual x p key.val (O).frame.μ (O).initial
      (O).d.partner G.bodies.τ G.bodies.C (recoilKey O (U.transform a) j)) :
    literalColumn A key G v hw z ∈ Submodule.span ℂ (D.generators 0) := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let I := PartnerFrame.Signs × Bool × Fin (O).packed.n
  let R (i : I) := recoilKey O (U.transform (i.1.1,i.2.1)) i.2.2
  let S (i : I) := keyShape O z i.1 i.2.2
  let W (i : I) := PartnerEntry.scalarFourier i.1 i.2.1
  have hShape (i : I) : EmissionSpace.signed (D.shapes 0) (O).d z i.1 i.2.2 false = S i := by
    rw [D.original]
    cases z <;> rfl
  have hExists (i : I) : ∃ u, EmissionSpace.Placed x (O).polygonChart (S i) (R i) u :=
    hShape i ▸ D.complete (R i) (hrest _ _) 0 z i.1 i.2.2 false
  choose u hu using hExists
  have hspan (i : I) : u i ∈ Submodule.span ℂ (D.generators 0) := by
    apply Submodule.subset_span
    apply elementary_mem_generators D 0
    exact ⟨R i, hrest _ _, z, (i.1,i.2.2), false, (hShape i).symm ▸ hu i⟩
  have hcoef : registeredStationaryCoefficient A key G z v = coefficient G U hk :=
    coefficientIdentity_unique G (registeredStationaryCoefficient_identity A key G z v)
      (coefficient_identity G U hk)
  have hRep : (fun q => registeredStationaryCoefficient A key G z v q) =ᵐ[polygonMeasure (O).frame.μ]
      synthesis O z U.transform := by
    rw [hcoef]
    exact (synthesis_memLp O z U.square hk).coeFn_toLp
  have hSyn (q : PhysicalPolygonRead.Base) :
      synthesis O z U.transform q = ∑ i : I, W i • (S i q.2.2.1 q.2.2.2 • R i (q.1,q.2.1)) := by
    dsimp only [synthesis, W, S, R, I]
    simp only [Fintype.sum_prod_type, Finset.smul_sum]
  have hOcc : PhysicalPolygonRead.IsOccupied (O).polygonChart (∑ i : I, W i • u i) := by
    intro n
    filter_upwards [wave_sum_smul W u n, ae_all_iff.mpr fun i => (hu i).1 n] with k hw hs σ hn
    rw [hw σ] at hn
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact hs i σ (right_ne_zero_of_mul hi)
  have hOrd : OrderedEq (O).polygonChart (∑ i : I, W i • u i) (literalColumn A key G v hw z) := by
    intro odd
    have hr := (coordinates_restrict_qmp (O).polygonChart odd).ae hRep
    have hMain := literalColumn_ordered A key G v hw z odd
    have hSum := ae_all_iff.mpr (ordered_sum_smul A key W u C odd)
    have hTerm := ae_all_iff.mpr fun i => (hu i).2 odd
    filter_upwards [(ae_restrict_iff' ((O).polygonChart.measurableDomain odd)).mp hr,
      hMain, hSum, hTerm] with a ha hm hs ht hd n
    let q := coordinatesOnly a
    have hCof : registeredStationaryCoefficient A key G z v q =
        ∑ i : I, (W i * S i a.energy a.shape) • R i (a.frame, a.momentum) := by
      rw [ha hd, hSyn]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    have hW := (wave_sum_smul (fun i : I => W i * S i a.energy a.shape)
      (fun i : I => R i (a.frame, a.momentum)) n)
    rw [← hCof] at hW
    filter_upwards [hm hd n, hs n hd, hW, ae_all_iff.mpr fun i => ht i hd n] with k hm hs hW ht σ τ
    apply (smul_right_injective (M := ℂ) (chart_factor_pos (c := c) (O).polygonChart hd n).ne')
    dsimp only
    rw [hs σ τ, Finset.smul_sum, (hm σ τ).2]
    have he : (∑ i : I, (O).polygonChart.factor c odd n a •
        (W i * orderedWave odd n (u i) ((O).polygonChart.momenta a) k σ τ)) =
        (O).polygonChart.profile odd a τ •
          ∑ i : I, (W i * S i a.energy a.shape) * x.F.wave n (R i (a.frame,a.momentum)) k σ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (O).polygonChart.factor c odd n a •
        (W i • orderedWave odd n (u i) ((O).polygonChart.momenta a) k σ τ) = _
      rw [smul_comm, show (O).polygonChart.factor c odd n a •
        orderedWave odd n (u i) ((O).polygonChart.momenta a) k σ τ = _ from ht i σ τ]
      simp only [smul_eq_mul, Complex.real_smul]
      ring
    rw [he]
    by_cases hArm : (O).polygonChart.armAt a.shape = arm z
    · rw [ite_eq_left hArm, hW σ]
    · rw [ite_eq_right hArm]
      simp [S, keyShape_offArm A key _ _ _ _ _ hArm]
  have he := C.determines _ _ hOcc (literalColumn_occupied A key G v hw z)
    (orderedMomentumEq_of_rows (O).polygonChart hOrd)
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hspan i)

/-- The low and empty slots of the original stationary feed already
lie in the original admitted copy on dyads where the precut recovers
the full residual momentum bound. -/
theorem literalColumn_mem_span_of_low {IZ : Iso x.H x.H}
    (D : EmissionSpace.Copies p (O).initial G.bodies.τ G.bodies.C
      (O).d (O).polygonShapes IZ)
    (C : OrderedCoordinates (c := c) (x := x) (O).polygonChart)
    (v : x.H.E) (z : Slot) (hw : Windows key.val G.bodies.C)
    (hDyad : 8 ≤ key.val.1) (hLow : mass key.val z.amount ≤ threshold key.val) :
    literalColumn A key G v hw z ∈ Submodule.span ℂ (D.generators 0) := by
  let U := jointContinuation G v z (fun a =>
    PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
      A.charts A.copy (late A.charts A.floor key) (A.atKey key) G v a z)
  have hk := registeredStationaryPolygon_key_memLp A key
  apply literalColumn_mem_span A key G D C v z hw U hk
  intro a j
  exact PhysicalRecoilPrecutSupport.recoilKey_residual_of_precut G
    (fun u => (PhysicalOpeningContinuation.join_continuous x B.H key.val u).stronglyMeasurable)
    hLow (PhysicalRecoilPrecutSupport.precut_radius_le key.val.1 hDyad) U a j (hk j)

end QG.Scalar.Microscopic.PhysicalLiteralAdmission
