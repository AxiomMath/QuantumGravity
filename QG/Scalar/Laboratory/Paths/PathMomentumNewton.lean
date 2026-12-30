import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialMean
import QG.Scalar.Laboratory.NewtonRegistered
import QG.Scalar.Laboratory.Paths.PathMomentumValue

/-! The positive momentum estimate pays the path wait and the radial weighing. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness QG.Approximation
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c} {F : Factors x}

/-- The constant vacuum family is an admissible controlled input. Pair
the same fitted generator used on the paths with this unit vector. -/
theorem MomentumValue.mean {w : Field x} {S : Sectors x.H} (value : MomentumValue w S)
    (hf : Assigned x F) (A : Shear c) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    (p : Test) (hp : radialTest p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • momentumPulse p) L) / L)
        atTop (𝓝 (x.Q.cutoff.chart.energy (a • momentumPulse p))) := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hvac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hf
  filter_upwards [value p hp.1 hp.2.1] with a ha
  let z := a • momentumPulse p
  obtain ⟨E, hE, bound⟩ := ha
  have graph := bound (fun _ => S.vac) (fun _ => S.vacuum_annular c.hbar)
    (fun j => Eventually.of_forall fun _ =>
      ⟨S.vac, Fields.relativeEntry_vacuum_joint_graph S c.hbar j, S.vac_norm.le⟩)
  have hDiff : Tendsto (fun L : ℝ =>
      rawMean x.D.energy (launch w z L) / L - E L) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hRate : Tendsto (fun L : ℝ => L ^ (-(3/4) : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : 0 < (3/4 : ℝ))
    filter_upwards [graph, eventually_gt_atTop (0 : ℝ), hRate.eventually_lt_const hε]
      with L hg hL hsmall
    have hRoot : Real.sqrt (Real.sqrt L) / L = L ^ (-(3/4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      conv_lhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL]
      norm_num
    rw [dist_zero_right, Real.norm_eq_abs]
    apply Fields.newton_launch_mean_error w hL
    simp only [S.scaling_vac hL, hvac] at hg
    obtain ⟨g, hOp, hNorm⟩ := hg
    rw [← hRoot, div_lt_iff₀ hL, mul_comm ε L] at hsmall
    exact ⟨g, hOp, hNorm.trans_lt hsmall⟩
  simpa only [z, sub_add_cancel, zero_add] using hDiff.add hE

/-- A value bound on nonzero compact momentum pulses supplies both the
weighing and all perturbed path limits. The seven timing estimates need
only the low free-energy tail on a fitted comparison column. -/
theorem entanglement_of_momentum_value (hf : Assigned x F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {T : History → Tangent} (hT : Canonical.Linearizes e T) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 e.small)
    (upper : PathUpperCore x) (inverse : PathInverse x)
    (value : MomentumValue w S) (fit : NewtonTrialFits e T δ (NewtonLowEnergyFit w e S)) :
    Canonical.Entanglement w c.G := by
  have hs : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨C, hC, form⟩ := upper.form
  exact entanglement_of_gateLimits
    (newton_calibration_of_low_fit w e A S b hx hT hδ fit hf hC form (value.mean hf A b hx))
    (gateLimits_of_controlledValue hf w S A b hx hs hC form inverse value.paths)

section Registered

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (G : FactorFamily (elementaryBoundary c))
    (p : CutPlan G.finalLaws P m) (o : OperatingData completedHilbert)
    (upper : PathUpperCore (D.final G p o))
    (fit : NewtonTrialFits (D.background G p o) D.S D.δ
      (NewtonLowEnergyFit (D.field G p o) (D.background G p o) completedSectors))

include upper fit

/-- Calibration alone uses just the ordinary radial mean on the inner
pulse and the low-square identity on the five later maps. -/
theorem newton_radial_registered
    (low : Fields.NewtonLowSquare (D.factors G p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (mean : NewtonRadialMean (D.factors G p o) completedSectors) :
    MeasuredG (D.field G p o) c.G ∧ Canonical.signedTensor (D.field G p o) := by
  have hf := newton_slab_assigned D G p o
  have factors : Canonical.FactorBounds (D.factors G p o) :=
    G.controlsAt (cutPowerCore c) o p.registeredApproximation
  obtain ⟨C, hC, form⟩ := upper.form
  exact newton_calibration_of_low_fit (D.field G p o) (D.background G p o) (lateShear c)
    completedSectors whiteBasis rfl D.linearizes D.entranceSize fit hf hC form
    (newton_ray_energy_limit_of_radial_mean hf factors (D.field G p o) (D.background G p o)
      (lateShear c) completedSectors whiteBasis rfl (D.centres G p o le_rfl) low mean)

/-- On the restricted registered slab, both Newton contrasts and the path
experiment use the identical final field and the same physical prices. -/
theorem entanglement_momentum_registered (inverse : PathInverse (D.final G p o))
    (value : MomentumValue (D.field G p o) completedSectors) :
    Canonical.Entanglement (D.field G p o) c.G :=
  entanglement_of_momentum_value (newton_slab_assigned D G p o) (D.field G p o)
    (D.background G p o) (lateShear c) completedSectors whiteBasis rfl D.linearizes
    D.entranceSize upper inverse value fit

end Registered

end QG.Scalar.Laboratory
