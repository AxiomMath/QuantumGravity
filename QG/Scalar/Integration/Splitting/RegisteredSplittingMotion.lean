import QG.Scalar.Integration.Splitting.RegisteredSplittingShell
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

/-! Both strong limits preserve spatial motions, the vacuum and the two
involutions. On the antiunitary branch the odd sign is cancelled
before applying the exponential, at every finite truncation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open NormedSpace
open scoped Topology
open Scattering.RadialRegistration (base)
open private exp_commute_real exp_fixed_of_apply_zero from
  QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

/-- The action criterion allows both signed strong limits. -/
def Preserves (x : Realized c) (U : x.H.E → x.H.E) : Prop :=
  U x.F.o = x.F.o ∧ ∀ M : RadialMotion, Function.Commute U (M.act x)

theorem Preserves.limit {U : ℕ → x.H.E → x.H.E} {V : x.H.E → x.H.E}
    (hU : ∀ i, Preserves x (U i))
    (h : ∀ v, Tendsto (fun i => U i v) atTop (𝓝 (V v))) : Preserves x V := by
  refine ⟨tendsto_nhds_unique (h x.F.o)
    (tendsto_const_nhds.congr fun i => (hU i).1.symm), ?_⟩
  intro M v
  exact tendsto_nhds_unique (h (M.act x v))
    ((((M.continuous_act x).tendsto _).comp (h v)).congr fun i => ((hU i).2 M v).symm)

theorem Preserves.product {U V : Unitary x.H x.H}
    (hU : Preserves x U) (hV : Preserves x V) : Preserves x (U.trans V) := by
  refine ⟨?_, fun M => (hV.2 M).comp_left (hU.2 M)⟩
  rw [LinearIsometryEquiv.trans_apply, hU.1, hV.1]

theorem Preserves.equivariant {U : Unitary x.H x.H} (h : Preserves x U) :
    x.θ.boundary.symmetry.equivariant U :=
  ⟨h.1, h.2 .sign, h.2 .mate, fun y => h.2 (.spatial y), fun A hA => h.2 (.rotate A hA)⟩

private theorem exp_preserves {T : Op x.H} (h₀ : T x.F.o = 0)
    (h : ∀ M : RadialMotion, Function.Commute (Complex.I • T : Op x.H) (M.act x)) (t : ℝ) :
    Preserves x (exp (((t : ℂ)*Complex.I) • T) : Op x.H) := by
  let A := ((t : ℂ)*Complex.I) • T
  refine ⟨exp_fixed_of_apply_zero A x.F.o (by simp only [A, smul_apply, h₀, smul_zero]), ?_⟩
  intro M
  have hm : Function.Commute A (M.realAction x) := by
    intro v
    rw [show A = t • (Complex.I • T) by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul]]
    change t • ((Complex.I • T : Op x.H) (M.realAction x v)) =
      M.realAction x (t • ((Complex.I • T : Op x.H) v))
    rw [map_smul, M.realAction_apply, M.realAction_apply, h M v]
  rw [← funext (M.realAction_apply x)]
  exact exp_commute_real A (M.realAction x) hm

theorem finite_preserves {s : Finset ℕ} {T : ℕ → Op x.H}
    (h₀ : ∀ n, T n x.F.o = 0)
    (h : ∀ n (M : RadialMotion), Function.Commute (Complex.I • T n : Op x.H) (M.act x))
    (t : ℝ) : Preserves x (exp (((t : ℂ)*Complex.I) • ∑ n ∈ s, T n) : Op x.H) := by
  apply exp_preserves
  · simp only [sum_apply, h₀, Finset.sum_const_zero]
  intro M v
  simp only [Finset.smul_sum, sum_apply, M.act_sum]
  exact Finset.sum_congr rfl fun n _ => h n M v

end QG.Scalar.Integration.RegisteredSplitting
