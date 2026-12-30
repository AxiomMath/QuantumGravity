import QG.Scalar.Laboratory.Resets.PathResetSandwich
import QG.Canonical.BlackHoles.AffineLaunch

/-! The finite reset sandwich in the cut energy chart of the assigned realization. -/

noncomputable section
open Filter
open scoped ENNReal InnerProductSpace Topology
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Witness Records

private theorem resetScaling_vacuum {H : Hilbert} (S : Sectors H)
    {L : ℝ} (hL : 0 < L) : S.scaling L S.vac = S.vac := by
  rw [Sectors.vac, S.scalingLaw L hL 0 zero_amplitude]
  congr 1
  ext k i
  simp [dilate]

/-- The common assigned realization starts the reset on the ordinary vacuum
in the comoving cut chart. An eventual bound on each fixed truncated test
of the exact finite circuit passes to the cut mean of its actual marginal. -/
theorem pathReset_cutMean_of_sandwich {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r L B : ℝ} (hL : 0 < L)
    (S : Sectors x.H) (hs : x.F = S.fock c.hbar) (A : Shear c)
    (b : WhiteBasis) (m : ℕ) (R : Reset l r c) {K Y : Hilbert}
    (F : Split pathMemory K x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (Approximation.oscillatorSpace (4+4)))
    (θ : Paths.Slot → ℝ) (ρ : State x.H)
    (hρ : Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull)
      (pathResetStart R J) ρ)
    (budget :
      let t := -1 / c.hbar
      let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m t).trans x.J)
      let U := pathPhysicalRotation (transportSplit F T) J D θ
      let v := J.pair S.vac (pathPacketVector R)
      ∀ d > (0 : ℝ), ∀ᶠ n in atTop,
        (ev (pathResetSandwichFinite S A hL b m t J U v n)
          (J.left.pull (x.F.energy.bounded (cost d)))).re ≤ B) :
    (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal B := by
  let t := -1 / c.hbar
  let G := pathResetComovingPhase S A hL b m t
  let T := (S.scaling L).trans ((pathSelectedGauge S A hL b m t).trans x.J)
  let E := x.J.symm.trans (x.F.scaling L).symm
  let U := pathPhysicalRotation (transportSplit F T) J D θ
  let v := J.pair S.vac (pathPacketVector R)
  have hscale : x.F.scaling L = S.scaling L := by rw [hs]; rfl
  have hground : x.J.symm x.o = S.vac := by
    rw [Canonical.BH.assignedCutGround hf, hs]
    rfl
  have hE : T.trans E = G := by
    ext u
    change (x.F.scaling L).symm (x.J.symm (x.J (pathSelectedGauge S A hL b m t
      (S.scaling L u)))) = (S.scaling L).symm (pathSelectedGauge S A hL b m t (S.scaling L u))
    rw [hscale, x.J.symm_apply_apply]
  have hv : pathResetFieldUnitary J G.symm v = J.pair (T.symm x.o) (pathPacketVector R) := by
    change pathResetFieldUnitary J G.symm (J.pair S.vac (pathPacketVector R)) = _
    rw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
    congr 1
    change (S.scaling L).symm ((pathSelectedGauge S A hL b m t).symm (S.scaling L S.vac)) =
      (S.scaling L).symm ((pathSelectedGauge S A hL b m t).symm (x.J.symm x.o))
    rw [hground, resetScaling_vacuum S hL]
  rw [pathResetTransport_fieldMean D R F J T E θ ρ hρ, hE, ← hv]
  refine iSup_le fun d => ENNReal.ofReal_le_ofReal ?_
  let Q := J.left.pull (x.F.energy.bounded (cost (d : ℝ)))
  have hl := pathReset_sandwichLimit S A hL b m t J U v
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (hl.inner ((Q.continuous.tendsto _).comp hl))) (budget d d.property)

end QG.Scalar.Laboratory
