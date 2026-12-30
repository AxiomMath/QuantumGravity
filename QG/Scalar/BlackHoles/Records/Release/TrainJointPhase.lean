import QG.Scalar.BlackHoles.Records.Release.TrainPhase
import QG.Scalar.Integration.Operations.Admission

/-! Lift the literal train cylinders through the same field-memory split and exchange. -/

noncomputable section

open Filter
open scoped Topology
open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Integration QG.Witness
open QG.Canonical.TrainTransfer

namespace QG.Scalar.Records.RetainedTrain

variable {c : Constants} {x : Realized c} {m : ℕ} {packet : Fin m → Amp}
variable {H M K : Hilbert}

/-- Apply the field phase with the identity on the retained memory. -/
def fieldPhase (J : Split H M K) (U : Unitary H H) : Unitary K K :=
  splitUnitary J U (LinearIsometryEquiv.refl ℂ M.E)

theorem fieldPhase_pair (J : Split H M K) (U : Unitary H H) (u : H.E) (v : M.E) :
    fieldPhase J U (J.pair u v) = J.pair (U u) v :=
  splitUnitary_pair J U (LinearIsometryEquiv.refl ℂ M.E) u v

private theorem fieldPhase_op (J : Split H M K) (U : Unitary H H) :
    unitaryOp (fieldPhase J U) = J.left.pull (unitaryOp U) := by
  apply ContinuousLinearMap.ext_on J.full
  rintro _ ⟨u, v, rfl⟩
  exact (fieldPhase_pair J U u v).trans (J.first (unitaryOp U) u v).symm

private theorem fieldPhase_tendsto (J : Split H M K) {U : ℕ → Unitary H H}
    {V : Unitary H H} (h : ∀ u, Tendsto (fun n => U n u) atTop (𝓝 (V u))) (v : K.E) :
    Tendsto (fun n => fieldPhase J (U n) v) atTop (𝓝 (fieldPhase J V v)) := by
  apply unitary_tendsto_of_total (pairTotal J) _ _ _ v
  rintro ⟨u, y⟩
  simp only [fieldPhase_pair]
  exact ((pairWith J y).continuous.tendsto (V u)).comp (h u)

private theorem unitary_inverse_tendsto {U : ℕ → Unitary H H} {V : Unitary H H}
    (h : ∀ u, Tendsto (fun n => U n u) atTop (𝓝 (V u))) (v : H.E) :
    Tendsto (fun n => (U n).symm v) atTop (𝓝 (V.symm v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply (tendsto_iff_dist_tendsto_zero.mp (h (V.symm v))).congr
  intro n
  rw [← (U n).dist_map ((U n).symm v) (V.symm v), V.apply_symm_apply,
    (U n).apply_symm_apply, dist_comm]

/-- The original white cylinder phase transported to the installed field. -/
def trainPhaseCylinder (x : Realized c) (A : Shear c) (packet : Fin m → Amp)
    (S : Sectors x.H) (b : WhiteBasis) (n : ℕ) : Unitary x.H x.H :=
  (x.J.symm.trans (S.cylinder b
    (wickCubic_measurable (fun i j k : Fin n => trainCubicCoeff A packet b i.val j.val k.val))
    (-1 / c.hbar))).trans x.J

/-- The finite circuit uses the actual blank and exchange. -/
def resetFinish_trainPrefix (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (reset : Reset x packet) (v : x.H.E) (n : ℕ) : reset.carrier.E :=
  let U := trainPhaseCylinder x A packet S b n
  fieldPhase reset.split U
    (reset.exchange (reset.split.pair (U.symm v) (reset.basis 0)))

/-- Both phases converge in their actual order around the same installed
exchange, with the field and memory on the same joint carrier. -/
theorem resetFinish_trainPrefix_tendsto (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    (hv : ∀ i, Amplitude (packet i)) (reset : Reset x packet) (v : x.H.E) :
    Tendsto (resetFinish_trainPrefix A S b reset v) atTop (𝓝 (reset.finish true v)) := by
  let U := trainPhaseCylinder x A packet S b
  have hf : ∀ u, Tendsto (fun n => U n u) atTop (𝓝 (reset.phase u)) :=
    resetPhase_prefix_tendsto A S b hCut hBasis hJoint hv reset
  have hi := unitary_inverse_tendsto hf v
  have hPair := ((pairWith reset.split (reset.basis 0)).continuous.tendsto (reset.phase.symm v)).comp hi
  have hSwap := (reset.exchange.continuous.tendsto _).comp hPair
  have hFinal := unitary_tendsto_apply (fieldPhase_tendsto reset.split hf) hSwap
  rw [resetFinish_true_ordered]
  change Tendsto (fun n => fieldPhase reset.split (U n)
    (reset.exchange (reset.split.pair ((U n).symm v) (reset.basis 0)))) atTop
    (𝓝 (reset.split.left.pull (unitaryOp reset.phase)
      (reset.exchange (reset.split.pair (reset.phase.symm v) (reset.basis 0)))))
  rw [← fieldPhase_op reset.split reset.phase]
  exact hFinal

end QG.Scalar.Records.RetainedTrain
