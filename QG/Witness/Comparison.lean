import QG.Construction.Elementary
import QG.ScalarModel.Waves

/-! Theorem 2 · The wave maps and their inverses on the installed solution. The zero
generator belongs to the collision comparison only. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction

variable {c : Constants} (a : ElementaryInputs c)

theorem freeCollision (t : ℝ) (v : a.witness.H.E) : collision a.witness t v = v :=
  zeroCollisionPhase a.boundary.fock.energy t v

/-- The actual collision operator has the full zero graph. -/
theorem freeCollisionGraph (v w : a.witness.H.E) : Graph a.witness.K.operator v w ↔ w = 0 := by
  let U : ℝ → Unitary a.witness.H a.witness.H := fun _ => LinearIsometryEquiv.refl ℂ _
  have h : Stone a.witness.K U :=
    Recognition.stoneOfGroup _ (fun t u => (freeCollision a t u).symm)
  rw [← h.2 v w]
  have hc : HasDerivAt (fun t => U t v) 0 0 := hasDerivAt_const _ _
  constructor
  · intro hd
    exact (smul_right_injective a.witness.H.E Complex.I_ne_zero)
      (hd.unique hc |>.trans (smul_zero _).symm)
  · rintro rfl
    rw [smul_zero]
    exact hc

/-- The unitaries at the two ends in physical coordinates. -/
def freeWave (_out : Bool) : Unitary a.witness.H a.witness.H :=
  LinearIsometryEquiv.refl ℂ _

theorem freeWaveMap (out : Bool) (v : a.witness.H.E) :
    freeWave a out v = waveMap a.witness out v :=
  (freeCollision a (if out then -1/2 else 1/2) v).symm

theorem freeWaveLimit (out : Bool) (v : a.witness.H.E) :
    let x := a.witness
    Tendsto (fun t => x.wait (-t) (x.Q.comparison out
      (x.θ.comparison.phaseShift out t (x.F.free t v)))) (times out) (𝓝 (waveMap x out v)) := by
  dsimp only
  rw [← freeWaveMap a out v]
  exact (tendsto_const_nhds (x := v)).congr (fun t =>
    (freeReturn a.free a.laws a.approximation.place out t v).symm)

theorem freeInverseLimit (out : Bool) (v : a.witness.H.E) :
    let x := a.witness
    Tendsto (fun t => x.F.free (-t) ((x.θ.comparison.phaseShift out t).symm
      ((x.Q.comparison out).toContinuousLinearMap.adjoint (x.wait t v))))
      (times out) (𝓝 ((freeWave a out).symm v)) :=
  (tendsto_const_nhds (x := v)).congr (fun t =>
    (freeInverse a.free a.laws a.approximation.place out t v).symm)

/-- Outgoing adjoint times incoming, at the prescribed unit collision time. -/
theorem freeScattering (v : a.witness.H.E) :
    (freeWave a true).symm (freeWave a false v) = collision a.witness 1 v ∧
    collision a.witness 1 v = v :=
  ⟨(freeCollision a 1 v).symm, freeCollision a 1 v⟩

theorem freeEnergyGraph (out : Bool) (v w : a.witness.H.E) :
    Graph a.witness.F.energy.operator v w ↔
      Graph a.witness.D.energy.operator (freeWave a out v) (freeWave a out w) :=
  Iff.rfl

theorem freeCharge (out : Bool) :
    Transported a.witness.F.charge a.witness.C.charge (freeWave a out) :=
  fun _ _ _ => rfl

/-- The comparison, covariance and product clauses in the conventions of
`CompleteWaves`. No assumption on a later particle assignment is needed. -/
theorem freeEnds :
    let x := a.witness
    (∀ out v, freeWave a out v = waveMap x out v ∧
      Tendsto (fun t => x.wait (-t) (x.F.free t v)) (times out) (𝓝 (freeWave a out v)) ∧
      (∀ y, freeWave a out (freeTranslation x y v) = x.C.V y (freeWave a out v)) ∧
      (∀ A, freeWave a out (x.F.boost A v) = x.Q.boosts A (freeWave a out v))) ∧
    ∀ v, (freeWave a true).symm (freeWave a false v) = collision x 1 v := by
  refine ⟨fun out v => ⟨freeWaveMap a out v, ?_, fun y => (a.free.spectral y v).symm,
    fun _ => rfl⟩, fun v => (freeScattering a v).1⟩
  rw [freeWaveMap a out v]
  exact freeWaveLimit a out v

end QG.Witness
