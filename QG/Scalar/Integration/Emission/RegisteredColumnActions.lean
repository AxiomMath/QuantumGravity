import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

/-! Covariance of the paired column and angular multipliers on the original clock. -/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open private mateConjugate from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private momentumCut momentum_mate bounded_commutes_of_events
  from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private bounded_real_commutes_mate from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The positive column together with its physical mate conjugate. -/
def paired (x : Realized c) (T : Op x.H) : Op x.H := T + mateConjugate T

theorem paired_apply (x : Realized c) (T : Op x.H) (v : x.H.E) :
    paired x T v = T v + mate x (T (mate x v)) := rfl

private theorem paired_commutes {T D D' : Op x.H}
    (hT : Function.Commute T D) (hT' : Function.Commute T D')
    (hM : Function.Semiconj (mate x) D D') (hM' : Function.Semiconj (mate x) D' D) :
    Function.Commute (paired x T) D := by
  intro v
  rw [paired_apply, paired_apply, map_add, hT v, hM v, hT' (mate x v), hM']

/-- The signed column inherits covariance from the positive column. -/
theorem paired_covariance {T : Op x.H} (act : AngularActions (x := x) T) :
    EmissionCovariance.Data (x := x) (paired x T) where
  momentum U hU := by
    let V := (fun q : Space3 => -q) ⁻¹' U
    have hV : MeasurableSet V := measurable_neg hU
    have hflip : (fun q : Space3 => -q) ⁻¹' V = U := by
      ext q
      simp [V]
    have hM : Function.Semiconj (mate x) (momentumCut (x := x) V) (momentumCut (x := x) U) := by
      simpa only [hflip] using momentum_mate (x := x) hV
    exact ContinuousLinearMap.ext
      (paired_commutes (fun v => DFunLike.congr_fun (act.momentum U hU).eq v)
        (fun v => DFunLike.congr_fun (act.momentum V hV).eq v) (momentum_mate hU) hM)
  scalar :=
    paired_commutes (D := unitaryOp x.θ.boundary.symmetry.sign)
      (D' := unitaryOp x.θ.boundary.symmetry.sign)
      act.scalar act.scalar (QG.Scalar.Binding.RowSign.mate_sign x) (QG.Scalar.Binding.RowSign.mate_sign x)
  mate v := by
    let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
    have hM (u : x.H.E) : M (M u) = u := x.θ.boundary.symmetry.involutive u
    rw [paired_apply, paired_apply]
    change T (M v) + M (T (M (M v))) = M (T v + M (T (M v)))
    simp only [map_add, hM, add_comm]
  rotation L hL :=
    paired_commutes (D := unitaryOp (x.F.boost L)) (D' := unitaryOp (x.F.boost L))
      (act.rotation L hL) (act.rotation L hL)
      (QG.Scalar.Binding.BindingSourceMate.rotation x L hL) (QG.Scalar.Binding.BindingSourceMate.rotation x L hL)

private theorem bounded_real_covariance (Q : Op x.H) (hQ : EmissionCovariance.Data (x := x) Q)
    (R : Spectral x.H QG.Scalar.Microscopic.PhysicalClockFactor.Label)
    (events : ∀ U, MeasurableSet U → EmissionCovariance.Data (x := x) (R.P U))
    {g : QG.Scalar.Microscopic.PhysicalClockFactor.Label → ℂ} (hg : IsBoundedBorel g) (hreal : ∀ t, conj (g t) = g t) :
    EmissionCovariance.Data (x := x) (R.bounded g * Q) := by
  have commute (T : Op x.H) (hT : ∀ U, MeasurableSet U → Commute (R.P U) T) :
      Commute (R.bounded g) T :=
    (bounded_commutes_of_events R T (fun U hU => (hT U hU).symm) hg).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    exact (commute _ (fun V hV => (events V hV).momentum U hU)).mul_left (hQ.momentum U hU)
  · intro v
    change R.bounded g (Q (x.θ.boundary.symmetry.sign v)) = x.θ.boundary.symmetry.sign (R.bounded g (Q v))
    rw [hQ.scalar]
    exact DFunLike.congr_fun (commute (unitaryOp x.θ.boundary.symmetry.sign)
      (fun U hU => ContinuousLinearMap.ext (events U hU).scalar)).eq (Q v)
  · intro v
    change R.bounded g (Q (x.θ.boundary.symmetry.mate v)) = x.θ.boundary.symmetry.mate (R.bounded g (Q v))
    rw [hQ.mate]
    exact bounded_real_commutes_mate R (fun U hU => (events U hU).mate) hg hreal (Q v)
  · intro L hL v
    change R.bounded g (Q (x.F.boost L v)) = x.F.boost L (R.bounded g (Q v))
    rw [hQ.rotation L hL]
    exact DFunLike.congr_fun (commute (unitaryOp (x.F.boost L))
      (fun U hU => ContinuousLinearMap.ext ((events U hU).rotation L hL))).eq (Q v)

/-- The cosine and sine of the measurable clock angle inherit the event covariance. -/
theorem angular_covariance (Q : Op x.H) (hQ : EmissionCovariance.Data (x := x) Q)
    (R : Spectral x.H QG.Scalar.Microscopic.PhysicalClockFactor.Label)
    (events : ∀ U, MeasurableSet U → EmissionCovariance.Data (x := x) (R.P U))
    (angle : QG.Scalar.Microscopic.PhysicalClockFactor.Label → ℝ) (h : Measurable angle) :
    IsBoundedBorel (fun t => (Real.cos (angle t) : ℂ)) ∧
    IsBoundedBorel (fun t => (Real.sin (angle t) : ℂ)) ∧
    EmissionCovariance.Data (x := x) (R.bounded (fun t => (Real.cos (angle t) : ℂ)) * Q) ∧
    EmissionCovariance.Data (x := x) (R.bounded (fun t => (Real.sin (angle t) : ℂ)) * Q) := by
  have hcos : IsBoundedBorel (fun t => (Real.cos (angle t) : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp h), 1, ?_⟩
    intro t
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (angle t)
  have hsin : IsBoundedBorel (fun t => (Real.sin (angle t) : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp h), 1, ?_⟩
    intro t
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (angle t)
  exact ⟨hcos, hsin, bounded_real_covariance Q hQ R events hcos (fun _ => Complex.conj_ofReal _),
    bounded_real_covariance Q hQ R events hsin (fun _ => Complex.conj_ofReal _)⟩

end QG.Scalar.Integration.RegisteredEmission
