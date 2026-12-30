import QG.Scalar.Fields.Newton.Cubic.NewtonRaysEntrance
import QG.Scalar.Laboratory.NewtonOpeningBills
import QG.Scalar.Laboratory.Newton.Shear.NewtonUnplacedMean

/-! The exact free spectral mean needed for the physical radial weighing limit. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Spectral QG.Scalar.Fields
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private newton_small_ray from QG.Scalar.Laboratory.NewtonOpeningBills

variable {c : Constants} {x : Realized c}

/-- The physical spectral law of the commuting unplaced launch is read on the
ordinary vacuum displacement after the regular and radial factors. -/
theorem newton_unplaced_mean_eq_radial {F : Factors x} (hf : Assigned x F)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hc : commutingShift z = 0)
    {L : ℝ} (hL : 0 < L) :
    rawMean x.D.energy (Fields.newtonUnplaced F A S B L z S.vac) =
      rawMean x.F.energy ((F.regular.trans F.radial)
        (S.scaling L (S.displacement (L • amplitude c.hbar z) S.vac))) := by
  let f := amplitude c.hbar z
  have hfValid := amplitude_valid c.quantum z
  have hKick := sharpReturn_firstKick_eq_ordinary A S B hx w z hc hL 1 S.vac
  rw [mul_one, field_action x A S B hx w (line_valid (dilate_valid hL hfValid) L)] at hKick
  have hCut : A.W S B (L • dilate L f) S.vac =
      S.scaling L (S.displacement (L • f) S.vac) := by
    rw [S.scaling_displacement hL (line_valid hfValid L), S.scaling_vac hL,
      show dilate L (L • f) = L • dilate L f from dilate_smul_amp L L f]
    exact x.J.injective hKick
  rw [rawMean, ← transportLaw (sharpReturn_energy_transport x), hf.1]
  simp only [Fields.newtonUnplaced, LinearIsometryEquiv.trans_apply,
    S.scaling_vac hL, LinearIsometryEquiv.symm_apply_apply, hCut, f, rawMean]

/-- The divided mean after the regular and radial factors on the fixed radial
momentum ray, for all sufficiently small positive strengths. -/
def NewtonRadialMean (F : Factors x) (S : Sectors x.H) : Prop :=
  ∀ p : Test, radialTest p → ∀ᶠ a : ℝ in 𝓝[>] 0,
    let z := a • momentumPulse p
    Tendsto (fun L : ℝ => rawMean x.F.energy ((F.regular.trans F.radial)
      (S.scaling L (S.displacement (L • amplitude c.hbar z) S.vac))) / L)
      atTop (𝓝 (x.Q.cutoff.chart.energy z))

/-- The radial free mean limit gives the physical weighing limit on the same
test and at each sufficiently small positive strength. -/
theorem newton_ray_energy_limit_of_radial_mean {F : Factors x}
    (hf : Assigned x F) (factors : Canonical.FactorBounds F)
    (w : Field x) (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : Fields.NewtonLowSquare F S J)
    (mean : NewtonRadialMean F S) (p : Test) (hrad : radialTest p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • momentumPulse p) L) / L)
        atTop (𝓝 (x.Q.cutoff.chart.energy (a • momentumPulse p))) := by
  filter_upwards [mean p hrad, newton_small_ray (e := e) (momentumPulse p)] with a hmean hsmall
  let z := a • momentumPulse p
  have hz : z = momentumPulse (a • p) := by simp [z, momentumPulse]
  have hc : commutingShift z = 0 := by
    rw [hz]
    exact Fields.NewtonTrial.commuting (p := 0) (q := a • p) (f := 0) (E := 0)
      (z := fairSign true • momentumPulse (a • p)) (Or.inr (Or.inl ⟨true, rfl, rfl⟩))
  have hUnplaced : Tendsto (fun L : ℝ =>
      rawMean x.D.energy (Fields.newtonUnplaced F A S B L z S.vac) / L)
      atTop (𝓝 (x.Q.cutoff.chart.energy z)) := by
    apply (tendsto_congr' ?_).mp hmean
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [newton_unplaced_mean_eq_radial hf w A S B hx z hc hL, z]
  have hDifference := newton_unplaced_mean_difference hf factors w e A S B hx hp hl z hsmall.2 hc
  simpa only [z, sub_add_cancel, zero_add] using hDifference.add hUnplaced

end QG.Scalar.Laboratory
