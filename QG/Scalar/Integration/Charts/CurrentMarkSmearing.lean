import QG.Scalar.Integration.Charts.CurrentOriginalMark
import QG.Scalar.Integration.Charts.ProperTransverseGauge

/-! The relative coordinate-time vector in ADM normal and tangential components. -/

noncomputable section

open Filter Matrix Set MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Fields ProperGauge
open QG.Scalar.Geometry.Gauge
open private lapseOf_flat_continuous from QG.Scalar.Integration.Charts.ProperMotionRegularity
open private spatialBlock_flat matrixInv_smoothAt from QG.Scalar.Integration.Charts.ProperTransverseGauge
open private admLapse_smoothAt from QG.Scalar.Integration.Charts.ProperFrozenTransverse

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four}

/-- The relative coordinate-time displacement with the original mark speed. -/
def markedTimeVector (F : ConstrainedFamily c Z u old new p) (q : Four) : Four :=
  deriv (fun a => (F.marks a).1) 0 • markTimeCorrection u q

private theorem markedTime_end (F : ConstrainedFamily c Z u old new p) :
    SmoothEnd u (movedMark u p).1 := by
  simpa only [F.base.2.1, F.base.2.2] using (F.overlap 0 F.zero_mem).1

theorem markedTimeVector_smooth (F : ConstrainedFamily c Z u old new p) :
    ContDiffOn ℝ ∞ (markedTimeVector F) new := by
  unfold markedTimeVector
  exact ((contDiffOn_const (c := deriv (fun a => (F.marks a).1) 0)).smul (markTimeCorrection_smooth (markedTime_end F).toSmoothChange)).mono
    (ProperGauge.baseOverlap F).newSubset

theorem markedTimeVector_tendsto (F : ConstrainedFamily c Z u old new p) :
    Tendsto (fun r => markedTimeVector F ((movedMark u p).1,r)) (cocompact Space3) (𝓝 0) := by
  simpa only [markedTimeVector, smul_zero] using
    (tendsto_const_nhds (x := deriv (fun a => (F.marks a).1) 0)).smul
      (markTimeCorrection_tendsto (markedTime_end F) (ProperGauge.baseOverlap F))

theorem markedTimeLieDirection_eq_lie (F : ConstrainedFamily c Z u old new p)
    {q : Four} (hq : q ∈ new) :
    let K := pullback u Z
    (markedTimeLieDirection F).1 q = Null.lie K.1 (markedTimeVector F) q ∧
      (markedTimeLieDirection F).2 q = fderiv ℝ K.2 q (markedTimeVector F q) := by
  intro K
  let m := deriv (fun a => (F.marks a).1) 0
  let X := markTimeCorrection u
  have hD : DifferentiableAt ℝ X q :=
    ((markTimeCorrection_smooth (markedTime_end F).toSmoothChange).contDiffAt
      (u.open_source.mem_nhds ((ProperGauge.baseOverlap F).newSubset hq))).differentiableAt (by simp)
  have hX (k : Index) : (fun y => at4 (markedTimeVector F y) k) = fun y => m • at4 (X y) k :=
    funext fun y => by
      rw [← coordinate_apply, ← coordinate_apply]
      exact map_smul (coordinate k) m (X y)
  have hD' (k : Index) : DifferentiableAt ℝ (fun y => at4 (X y) k) q :=
    by
      have he : (⇑(coordinate k) ∘ X) = fun y => at4 (X y) k :=
        funext fun y => coordinate_apply k (X y)
      rw [← he]
      exact (coordinate k).differentiableAt.comp q hD
  constructor
  · ext i j
    change m * Null.lie K.1 X q i j = _
    have hd (k l : Index) : d4 (fun y => at4 (markedTimeVector F y) k) l q =
        m * d4 (fun y => at4 (X y) k) l q := by
      rw [hX k]
      change (fderiv ℝ (m • (fun y => at4 (X y) k)) q) (unit4 l) = _
      rw [fderiv_const_smul (hD' k)]
      rfl
    simp only [Null.lie, Matrix.of_apply, hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [congrFun (hX k) q]
      ring
  · change m • fderiv ℝ K.2 q (X q) = fderiv ℝ K.2 q (m • X q)
    exact (map_smul _ _ _).symm

/-- ADM multipliers of the marking displacement on the central moved slice. -/
def markedTimeSmearing (F : ConstrainedFamily c Z u old new p) : Potentials :=
  let g := (pullback u Z).1
  let X := markedTimeVector F
  let t := (movedMark u p).1
  ⟨fun r => (X (t,r)).1 * lapseOf (g (t,r)),
    fun i r => (X (t,r)).2 i + (X (t,r)).1 * shiftOf (g (t,r)) i⟩

theorem markedTimeSmearing_tendsto (F : ConstrainedFamily c Z u old new p) :
    Tendsto (markedTimeSmearing F).u (cocompact Space3) (𝓝 0) ∧
      ∀ i, Tendsto ((markedTimeSmearing F).Y i) (cocompact Space3) (𝓝 0) := by
  let g : Space3 → Tensor := fun r => (pullback u Z).1 (basePoint u p r)
  let X := fun r : Space3 => markedTimeVector F (basePoint u p r)
  have hg := movedMetric_tendsto_flat F
  have hX := markedTimeVector_tendsto F
  have h0 : Tendsto (fun r => (X r).1) (cocompact Space3) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp hX
  have hB : Continuous (spatialBlock : Tensor → Mat3) :=
    continuous_matrix fun i j => continuous_apply_apply i.succ j.succ
  have hInv : ContinuousAt (fun M : Mat3 => M⁻¹) (spatialBlock flat4) :=
    continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      apply continuousAt_inv₀
      simp [spatialBlock_flat])
  have hV (i : Axis) : ContinuousAt (fun M : Tensor => shiftOf M i) flat4 := by
    unfold shiftOf
    exact tendsto_finsetSum _ fun j _ =>
      ((continuous_apply_apply i j).continuousAt.comp (hInv.comp hB.continuousAt)).mul
        ((continuous_apply_apply 0 j.succ).continuousAt)
  constructor
  · change Tendsto (fun r => (X r).1 * lapseOf (g r)) (cocompact Space3) (𝓝 0)
    simpa only [Function.comp_def, zero_mul] using h0.mul (lapseOf_flat_continuous.tendsto.comp hg)
  · intro i
    have hi : Tendsto (fun r => (X r).2 i) (cocompact Space3) (𝓝 0) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousAt.tendsto.comp hX
    change Tendsto (fun r => (X r).2 i + (X r).1 * shiftOf (g r) i) (cocompact Space3) (𝓝 0)
    simpa only [Function.comp_def, zero_mul, add_zero] using hi.add (h0.mul ((hV i).tendsto.comp hg))

theorem chartADMCoefficients_smoothAt {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {q : Four} (hq : q ∈ S) (n : ℕ) :
    ContDiffAt ℝ n (fun y => lapseOf (B.1 y)) q ∧
      ∀ i, ContDiffAt ℝ n (fun y => shiftOf (B.1 y) i) q := by
  have hg (i j : Index) : ContDiffAt ℝ n (fun y => B.1 y i j) q :=
    (hB.metric i j n).contDiffAt (hS.mem_nhds hq)
  have hs := hB.signature q hq
  refine ⟨(admLapse_smoothAt (g := B.1) hg hs.2.1.det_pos hs.2.2).1, fun i => ?_⟩
  let h : Four → Mat3 := fun y => spatialBlock (B.1 y)
  have hh (i j : Axis) : ContDiffAt ℝ n (fun y => h y i j) q := hg i.succ j.succ
  have hInv (i j : Axis) : ContDiffAt ℝ n (fun y => (h y)⁻¹ i j) q :=
    matrixInv_smoothAt (g := h) hh hs.2.1.det_pos.ne' i j
  change ContDiffAt ℝ n (fun y => ∑ j : Axis, (h y)⁻¹ i j * B.1 y 0 j.succ) q
  exact ContDiffAt.sum fun j _ => (hInv i j).mul (hg 0 j.succ)

theorem markedTimeSmearing_smooth (F : ConstrainedFamily c Z u old new p)
    (hF : SliceVariation F) (n : ℕ) :
    ContDiff ℝ n (markedTimeSmearing F).u ∧ ∀ i, ContDiff ℝ n ((markedTimeSmearing F).Y i) := by
  have hO := baseOverlap F
  have hCoeff (r : Space3) := chartADMCoefficients_smoothAt hO.newOpen hO.moved
    (baseSlice_mem hF r) n
  have hInsert (r : Space3) : ContDiffAt ℝ n (basePoint u p) r :=
    contDiffAt_const.prodMk contDiffAt_id
  have hX (r : Space3) : ContDiffAt ℝ n (fun s => markedTimeVector F (basePoint u p s)) r :=
    ((contDiffOn_infty.mp (markedTimeVector_smooth F) n).contDiffAt
      (hO.newOpen.mem_nhds (baseSlice_mem hF r))).comp r (hInsert r)
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun r => (hX r).fst.mul ((hCoeff r).1.comp r (hInsert r))
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro r
    let e : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : ContDiffAt ℝ n (fun s => (markedTimeVector F (basePoint u p s)).2 i) r :=
      e.contDiff.contDiffAt.comp r (hX r).snd
    exact hi.add ((hX r).fst.mul (((hCoeff r).2 i).comp r (hInsert r)))

/-- Signed spatial cutoff integrals of the ADM marking generator vanish
against an actual constrained moved tangent. -/
theorem markedTimeGenerator_pairing_cutoff_tendsto
    {old' new' : Set Four} {F : ConstrainedFamily c Z u old new p}
    {T : ConstrainedFamily c Z u old' new' p}
    (hF : SliceVariation F) (hT : SliceVariation T) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairingDensity (sliceGenerator c (F.movedSlice 0) (markedTimeSmearing F)) T.movedTangent r)
      atTop (𝓝 0) := by
  rw [F.movedSlice_zero, ← T.movedSlice_zero]
  obtain ⟨hN, hY⟩ := markedTimeSmearing_tendsto F
  exact smearing_pairing_cutoff_tendsto hT (markedTimeSmearing F)
    (markedTimeSmearing_smooth F hF 3).1 (markedTimeSmearing_smooth F hF 2).2 hN hY

end QG.Scalar.Integration
