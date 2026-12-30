import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckCurve
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckPositive

/-! Apply the local margin at the actual four signed scalar trials,
two scalar references and the configuration trial. The same compact
family covers both directions of the entire short wait. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields Canonical Canonical.RadialDelay

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The first mass estimate on the original product filter of
strengths and times, including all moving centres in the comparison. -/
def TrialPlanckTrials : Prop :=
  ∀ (e : Canonical.Background x) {T : History → Tangent}, Canonical.Linearizes e T →
    ∀ {p q f : Test} {E : TT}, calibrationData p q f E →
      ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ z h, NewtonTrial p q f E z h →
        TrialPlanckPositive d P (e.flow (energyData c (y.1 • z)) '' Icc (-y.2) y.2)

set_option maxHeartbeats 1500000 in
theorem trialPlanckTrials
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) :
    TrialPlanckTrials d P := by
  intro e T hT p q f E hCal
  have hchart (z : Label) : ∀ᶠ α : ℝ in 𝓝[>] 0, smallData x.Q.cutoff.chart.radius (α • z) :=
    (QG.Geometry.smallData_plane (QG.Geometry.rayLabel z)
      x.Q.cutoff.chart.radii.1).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ z h, NewtonTrial p q f E z h →
      smallData x.Q.cutoff.chart.radius (α • z) := by
    filter_upwards [eventually_all.mpr fun i : Bool => eventually_all.mpr fun j : Bool =>
      hchart (fairSign i • momentumPulse p + fairSign j • momentumPulse q),
      eventually_all.mpr fun j : Bool => hchart (fairSign j • momentumPulse q),
      hchart (configPulse f)] with α hpair href ht z h hz
    rcases hz with ⟨i,j,rfl,_⟩ | ⟨j,rfl,_⟩ | ⟨rfl,_⟩
    · exact hpair i j
    · exact href j
    · exact ht
  have hδ : e.small/2 ∈ Ioo 0 e.small :=
    ⟨half_pos e.positive.2.1,half_lt_self e.positive.2.1⟩
  filter_upwards [hall.prod_mk (Eventually.of_forall (fun _ : ℝ => True.intro)),
    newton_rays_entrance e hT p q f E hδ] with y hc he z h hz
  obtain ⟨hQ,hK,hr⟩ := trialPlanckCurve hz (he.2.2 z h hz) hCal he.1 (hc.1 z h hz)
  refine trialPlanckPositive d P G hP hC ha hSmall hb hslow hℓ S hFree hQ hK ?_
  intro w hw
  rw [hr w hw,norm_zero]
  positivity

end QG.Scalar.Scattering
