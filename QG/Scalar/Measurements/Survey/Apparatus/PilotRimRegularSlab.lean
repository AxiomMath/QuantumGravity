import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! One regular canonical time slab for the literal small seed family. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open PilotGrazingAmbient
open private rimSignedSeedLabel rimStrengthToAmplitude rimSignedSeedLabel_eq
  from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

/-- A prescribed positive open time window is regular for all seeds
sufficiently near zero strength at the chosen shape. The estimate uses
the original weighted six norm and canonical singleton start. -/
theorem rimSeed_eventually_regularSlab {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (χ : Test) (shape : ℝ) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ p : Param in 𝓝 (0,shape), ∀ t ∈ Icc (-T) T, Regular e [(seedLabel c χ p,t)] := by
  let u (a : Param) := energyData c (rimSignedSeedLabel χ a)
  let f (a : Param) := Real.sqrt (Fintype.card Component) * ‖coordinates 6 (u a)‖
  let d := min e.small (e.time / T)
  have hd : 0 < d := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hT)
  have hC : Continuous f := continuous_const.mul
    ((continuousOn_univ.mp ((rimSignedSeed_smoothFamily c χ).2 6).continuousOn).norm)
  have h0 : f (0,shape) = 0 := by
    have hU : u (0,shape) = 0 := by simp [u,rimSignedSeedLabel]
    simp [f,hU,coordinates_zero]
  have hA : Continuous (rimStrengthToAmplitude c) := by
    unfold rimStrengthToAmplitude
    fun_prop
  have hA0 : rimStrengthToAmplitude c (0,shape) = (0,shape) := by simp [rimStrengthToAmplitude]
  have hAlmost : ∀ᶠ p : Param in 𝓝 (0,shape), f (rimStrengthToAmplitude c p) < d := by
    apply (hC.comp hA).continuousAt.eventually_lt continuousAt_const
    simpa only [Function.comp_apply,hA0,h0] using hd
  filter_upwards [hAlmost] with p hp
  intro t ht i
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst i
  have hStart : Canonical.restart e [(seedLabel c χ p,t)] 0 = u (rimStrengthToAmplitude c p) := by
    simp [u,Canonical.restart,Canonical.follow,rimSignedSeedLabel_eq]
  have hU : SmoothEnergy (u (rimStrengthToAmplitude c p)) :=
    (rimSignedSeed_smoothFamily c χ).1 _ (mem_univ _)
  refine ⟨hStart ▸ hU,d,hd,?_ ,?_,?_⟩
  · change xNorm 6 (Canonical.restart e [(seedLabel c χ p,t)] 0) ≤ d
    rw [hStart]
    exact (xNorm_le_coordinates (hU 6)).trans hp.le
  · simpa only [add_zero] using min_le_left e.small (e.time/T)
  · have ht' : |t| ≤ T := abs_le.mpr ht
    have hd' : d ≤ e.time/T := min_le_right _ _
    have hTime : |t| * d ≤ e.time := calc
      _ ≤ T*d := mul_le_mul_of_nonneg_right ht' hd.le
      _ ≤ e.time := by
        rw [mul_comm]
        exact (le_div_iff₀ hT).mp hd'
    simpa using hTime

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
