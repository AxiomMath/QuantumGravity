import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow
import QG.Scalar.Measurements.Stations.Writing.StationCountReturn
import QG.Scalar.Measurements.Stations.Pulses.StationPortAxes
import QG.Scalar.Measurements.Stations.Pulses.StationFieldExchange

/-! First-order field and equipment coordinates through a physical sharp prefix. -/

noncomputable section
open MeasureTheory
open scoped Classical Matrix InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags QG.Boson
open QG.Scalar.Records (split_commute)
open private stationOrdinary_commute stationPull_commute from
  QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {c : Constants} {x : Realized c} {w : Field x}
    {α β ι Key : Type} [Fintype α] [Fintype β] {lab : Apparatus x} {T : OscFrame w ι}
    {R : Columns lab.equipment (StationNumberLabel ι Key)}
    {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H} {O : Op lab.H} {cap : ℕ}
    {g : ℝ → AxisIndex ↥I → Amp} {L : ℝ} {K H D Y Z : Hilbert}
    {J : Split lab.H K Y} {Q : Split x.H H Y} {B : Split lab.equipment D Y}
    {E : Submodule ℂ Z.E} {S : AxisIndex α → Module.End ℂ Z.E} {V : Unitary Z Y}

private theorem stationWaited_commutes {H : Hilbert} {W : Unitary H H}
    {A C : Op H} (hw : Commute (unitaryOp W) A) (hc : Commute C A) :
    Commute (pullOp W C) A := by
  have h : pullOp W A = A :=
    ContinuousLinearMap.ext fun v => W.symm_apply_eq.mpr (DFunLike.congr_fun hw.eq v).symm
  simpa only [h] using stationPull_commute W hc

/-- Later rows still have finite input occupations on each vector. -/
theorem StationPortAxes.waited {I' : Finset ι}
    {N : Matrix (AxisIndex α) (AxisIndex ↥I') ℝ} (h : StationPortAxes R B I' E S V N)
    (row : StationPulseRow (lab := lab) T R I key F O cap) (wait : StationPulseWait lab R L)
    (U : Return lab T I g) (J : Split lab.H K Y)
    (hB : ∀ X, B.left.pull X = J.left.pull (lab.split.right.pull X))
    (apart : Disjoint I I') (a t : ℝ) :
    StationPortAxes R B I' E S (V.trans (stationWaitedExchange J U F L a t)) N := by
  have hMove (A : Op lab.equipment)
      (hw : Commute (unitaryOp (stationCopyBattery lab L a t)) (lab.split.right.pull A))
      (hf : Commute (unitaryOp F) (lab.split.right.pull A)) :
      Commute (unitaryOp (stationWaitedExchange J U F L a t)) (B.left.pull A) := by
    rw [stationWaitedExchange_op, stationWaitedCut, hB]
    exact stationPrefixIdle_commute J
      (stationWaited_commutes hw (stationPrefixReturned_commutes_equipment U A hf))
  apply h.move
  · intro m i hi
    exact hMove _ (wait.number a t m i)
      (stationSharpColumns_commutes_select row.columns (fun h' => Finset.disjoint_left.mp apart h' hi) m)
  · intro m j hj
    exact hMove _ (wait.quadrature a t m j)
      (stationSharpColumns_commutes_quadrature row.columns m j
        (fun h' => Finset.disjoint_left.mp apart h' hj))

variable {f : AxisIndex β → Amp} {P : Matrix (AxisIndex α) (AxisIndex β) ℝ}

/-- The count on the outgoing equipment is the incoming field at the actual
offset, including when this offset differs from the central date. -/
theorem StationFieldAxes.returnedCount (h : StationFieldAxes (x := x) Q f E S V P)
    (sectors : Sectors x.H) (hs : x.F = sectors.fock c.hbar)
    (hf : ∀ i, Amplitude (f i))
    (row : StationPulseRow (lab := lab) T R I key F O cap) (wait : StationPulseWait lab R L)
    (J : Split lab.H K Y) (hQ : ∀ X, Q.left.pull X = J.left.pull (lab.split.left.pull X))
    (B : Split lab.equipment D Y)
    (hB : ∀ X, B.left.pull X = J.left.pull (lab.split.right.pull X))
    (U : Return lab T I g) (hg : ∀ i, Amplitude (g 0 i))
    (A : Matrix (AxisIndex β) (AxisIndex ↥I) ℝ)
    (hA : ∀ j, g 0 j =ᵐ[volume] ∑ i, A i j • f i) (a t : ℝ) :
    StationCountAxes R B I E S (V.trans (stationWaitedExchange J U F L a t)) (P*A) := by
  refine stationCountReturn J B hB U row.columns hg (wait.quadrature a t) (wait.number a t)
    E S V (P*A) ?_ (row.cut U J wait a t).1
  intro u hu j
  simp only [stationPrefixOrbit_op, ← hQ, Matrix.col_mul_eq_mulVec_col]
  exact h.synthesis w sectors hs hf (hg j) (A.col j) (hA j) u hu

/-- Read both sides of the central involution in the same coordinates.
The incoming port need only stabilize on each vector of the algebraic core. -/
theorem StationFieldAxes.waited (h : StationFieldAxes (x := x) Q f E S V P)
    (sectors : Sectors x.H) (hs : x.F = sectors.fock c.hbar)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (row : StationPulseRow (lab := lab) T R I key F O cap) (wait : StationPulseWait lab R L)
    (J : Split lab.H K Y) (hQ : ∀ X, Q.left.pull X = J.left.pull (lab.split.left.pull X))
    (hB : ∀ X, B.left.pull X = J.left.pull (lab.split.right.pull X))
    (U : Return lab T I g) (hg : Shift (fun i => g 0 (i,false)) (fun i => g 0 (i,true)))
    (A : Matrix (AxisIndex β) (AxisIndex ↥I) ℝ)
    (hA : ∀ j, g 0 j =ᵐ[volume] ∑ i, A i j • f i)
    {N : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ} (hp : StationPortAxes R B I E S V N)
    (a t : ℝ) :
    let V' := V.trans (stationWaitedExchange J U F L a t)
    StationFieldAxes (x := x) Q f E S V' (P + (N - P*A)*symplecticAdjoint A) ∧
      StationCountAxes R B I E S V N ∧ StationCountAxes R B I E S V' (P*A) := by
  intro V'
  have hg' := stationAxis_valid hg
  refine ⟨h.exchange w sectors hs hf (g 0) hg A hA _ N ?_ ?_, hp.weak,
    h.returnedCount sectors hs (stationAxis_valid hf) row wait J hQ B hB U hg' A hA a t⟩
  · intro r hr hOrth s
    let C := unitaryOp (x.F.D ((Real.sqrt 2*s) • r))
    have hFixed : Commute (unitaryOp (stationCopyBattery lab L a t)) (lab.split.left.pull C) := by
      rw [stationCopyBattery_op]
      exact (split_commute lab.split _ _).symm
    rw [hQ, stationWaitedExchange_op, stationWaitedCut]
    apply stationPrefixIdle_commute
    apply Commute.symm
    apply stationWaited_commutes hFixed
    apply Commute.symm
    apply row.onLines U
    · exact split_commute lab.split C
    · intro j b
      have hc := stationOrdinary_commute sectors (hg' j) hr (hOrth j) b (Real.sqrt 2*s)
      have he : x.F.D = sectors.displacement := by rw [hs]; rfl
      rw [← he] at hc
      exact stationPrefixIdle_commute lab.split hc.symm
  · intro v hv j
    obtain ⟨m,hm⟩ := hp v hv j
    obtain ⟨h₁,h₂⟩ := hm m le_rfl
    rw [hB] at h₁ h₂
    have hForward := stationCountForward J U row.columns j (hg' j) (wait.quadrature a t)
      (wait.number a t) m (V v) h₁
    dsimp only at hForward
    simp only [stationPrefixOrbit_op, ← hQ, h₂] at hForward
    exact hForward

end QG.Scalar.Measurements.Stations
