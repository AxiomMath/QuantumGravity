import QG.Scalar.Fields.Newton.Profiles.NewtonRowUniform
import QG.Scalar.Fields.Newton.Profiles.NewtonRowSum
import QG.Scalar.Fields.Newton.Profiles.NewtonRowRate
import QG.Scalar.Fields.Newton.Profiles.NewtonInactiveTrial

/-! Applied physical spectral replacement on the first graph of the entire ordered trial. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open private registeredShellCoarseEdge_pos registeredShellCoarseEdge_succ
  from QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
open private trial_active_commute from QG.Scalar.Fields.Newton.Profiles.NewtonInactiveTrial

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S)

/-- The right-hand energy weight in `sp:I:qu:block-cost`, at zero number and output
weights. The common constant is chosen before the input, including both the active trial
and its full free complement. -/
theorem newton_flat_cost (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    (k : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ {v w t : x.H.E}, Graph S.operator v w →
      Graph (x.F.energy.mult fun e => ((((1+e)^k)⁻¹ : ℝ) : ℂ)) v t →
      ∃ y, Graph (T.joint.mult fun p => (p.1:ℂ)) v y ∧ ‖y - w‖ ≤ B * ‖t‖ := by
  let q := QG.Scalar.Integration.registeredShellCoarseEdge c V.blocks
  let hq := registeredShellCoarseEdge_pos c V.blocks
  have hA := trial_active_commute S A.projection.1 hC
  obtain ⟨g,hg,hRate,hRows⟩ := newton_row_uniform T hA hSpatial hζ hK hTransfer k
  let f (i : ℕ) := g i * (1 + 32*q i)^k
  have hf : Summable f := newton_row_rate q hq (registeredShellCoarseEdge_succ c V.blocks)
    k g hg hRate
  have hf₀ (i : ℕ) : 0 ≤ f i := by
    have := hq i
    exact mul_nonneg (hg i) (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) this.le)) k)
  refine ⟨∑' i, f i,tsum_nonneg hf₀,?_⟩
  intro v w t hw ht
  obtain ⟨u,hu,hOff⟩ := newton_inactive_trial T hC hw
  obtain ⟨z,hz,hzN⟩ := newton_row_sum T.joint T.rows T.exhausts T.rowJoint q (A.active v) u
    (fun i U hU => T.activeEvent i U hU v) f hf ‖t‖ (hRows hu ht)
  have hGraph : Graph (T.joint.mult fun p => (p.1:ℂ))
      (A.active v + (v - A.active v)) (z + (w-u)) :=
    graphMem.mpr ((T.joint.mult fun p => (p.1:ℂ)).graph.add_mem (graphMem.mp hz) (graphMem.mp hOff))
  rw [add_sub_cancel] at hGraph
  exact ⟨_,hGraph,by rwa [show z + (w-u) - w = z-u by abel]⟩

end QG.Scalar.Fields
