import QG.Scalar.Integration.Charts.End
import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The pose leaves the field vacuum fixed in the actual armed entrance. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- Relative placement leaves the field vacuum on the same equipment and rotor product. -/
theorem installedVacuum_eq_pair (P : Canonical.AppliedControls.Frame E) :
    E.install x.o = E.kit.split.pair x.o (E.extras.pair E.vacuum E.frame.initial) := by
  let z := E.kit.split.pair x.o (E.extras.pair E.vacuum E.frame.initial)
  have hpose (a : Pose) (g : Lorentz) : pose x a g x.o = x.o := by
    unfold pose
    rw [← x.C.translates]
    exact QG.Scalar.Integration.endVacuum x (0, c.length • a.1) g
  let : IsProbabilityMeasure E.frame.μ := E.frame.uniform.1
  have hz : E.positions (E.placed z) =ᵐ[volume.prod E.frame.μ] E.positions z := by
    filter_upwards [E.relative x.o E.vacuum E.frame.initial, Measure.quasiMeasurePreserving_snd.ae P.rotations] with a ha hr
    simpa only [hpose] using ha (P.rotation a.2) hr
  rw [E.supply]
  change E.placed z = z
  apply ext_inner_right ℂ
  intro v
  rw [(E.positionRep (E.placed z) v).2, (E.positionRep z v).2]
  apply integral_congr_ae
  filter_upwards [hz] with a ha
  rw [ha]

private theorem pair_hasDerivAt {A B K : Hilbert} (S : Split A B K)
    {u : ℝ → A.E} {v : ℝ → B.E} {u' : A.E} {v' : B.E} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun q => S.pair (u q) (v q)) (S.pair (u t) v' + S.pair u' (v t)) t := by
  have hpair : IsBoundedBilinearMap ℝ (fun z : A.E × B.E => S.pair z.1 z.2) :=
    { add_left := fun a b w => (pairWith S w).map_add a b
      smul_left := fun c a w => ((pairWith S w).restrictScalars ℝ).map_smul c a
      add_right := fun w a b => (pairWith (swapLegs S) w).map_add a b
      smul_right := fun c w a => ((pairWith (swapLegs S) w).restrictScalars ℝ).map_smul c a
      bound := ⟨1, one_pos, fun u v => by rw [pairNorm, one_mul]⟩ }
  exact hpair.toContinuousLinearMap.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hv)

/-- The blank bare graph follows from the internal stock and rotor graphs.
The field vacuum has constant physical wait and the bare dial stays fixed. -/
theorem blank_bare_graph_of_factors (Y : Engine E) (P : Canonical.AppliedControls.Frame E)
    {u : E.internal.E} {v : E.frame.body.E}
    (hu : Graph E.charges.operator E.vacuum u)
    (hv : Graph E.frame.price.operator E.frame.initial v) :
    Graph Y.base.operator (Y.parts.pair (E.install x.o) Y.dial.state)
      (Y.parts.pair (E.kit.split.pair x.o
        (E.extras.pair E.vacuum v + E.extras.pair u E.frame.initial)) Y.dial.state) := by
  rw [installedVacuum_eq_pair P]
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  simp_rw [Canonical.BH.Driven.poweredBaseAction, show ∀ t, x.wait (c.length * t) x.o = x.o
    from fun t => x.D.S.stationary (c.length * t)]
  have hzero {K : Hilbert} (S : Spectrum K) (z : K.E) :
      S.bounded (forward 1 0) z = z := by
    rw [show forward 1 0 = 1 by ext e; simp [forward], boundedOne]
  have hd := pair_hasDerivAt E.extras (spectral_forward_hasDerivAt E.charges hu 0)
    (spectral_forward_hasDerivAt E.frame.price hv 0)
  simp only [hzero] at hd
  let L := (pairWith Y.parts Y.dial.state).comp (pairWith (swapLegs E.kit.split) x.o)
  have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt _ (L _) _ at h
  have he :
      E.extras.pair E.vacuum (-Complex.I • v) + E.extras.pair (-Complex.I • u) E.frame.initial =
        -Complex.I • (E.extras.pair E.vacuum v + E.extras.pair u E.frame.initial) := by
    rw [show E.extras.pair E.vacuum (-Complex.I • v) =
      -Complex.I • E.extras.pair E.vacuum v from
        (pairWith (swapLegs E.extras) E.vacuum).map_smul _ _,
      show E.extras.pair (-Complex.I • u) E.frame.initial =
      -Complex.I • E.extras.pair u E.frame.initial from
        (pairWith E.extras E.frame.initial).map_smul _ _, smul_add]
  rw [he, L.map_smul] at h
  exact h

end QG.Scalar.Records
