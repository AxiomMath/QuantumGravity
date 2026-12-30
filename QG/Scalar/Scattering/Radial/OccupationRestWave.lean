import QG.Scalar.Scattering.Radial.OccupationLogMassProduct
import QG.Scalar.Scattering.Radial.OccupationPacketNorm

/-! Exact preservation of the occupation L² norm by the canonical rest wave. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem measurable_occupationRestWave (ϑ : Cutoff) {n : ℕ} {u : Sector (2+n)}
    (hu : ∀ i, Measurable (fun p => u p i)) (i : Spins (2+n)) :
    Measurable (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2 u z.2 i) := by
  let P (z : OccupationLogMassSpace n) := momentumAt ϑ z.1.1 z.2
  let p := occupationLogMassShell ϑ (n := n)
  have hP : Measurable P := by unfold P momentumAt massAt; fun_prop
  have hp : Measurable p := measurable_occupationLogMassShell ϑ n
  have hd : Measurable (fun z : OccupationLogMassSpace n =>
      (halfDensity (2+n) (massAt ϑ z.2) (P z).1 : ℂ)) := by
    unfold halfDensity massAt
    fun_prop
  change Measurable (fun z => (halfDensity (2+n) (massAt ϑ z.2) (P z).1 : ℂ) *
    transport (rest (P z)) (p z) (u (p z)) i)
  refine hd.mul ?_
  unfold transport
  apply Finset.measurable_sum
  intro j _
  refine Measurable.mul ?_ ((hu j).comp hp)
  apply Finset.measurable_prod
  intro l _
  cases hl : j l with
  | inr a => cases hi : i l <;> simp [componentTransport]
  | inl a =>
    cases hi : i l with
    | inr b => simp [componentTransport]
    | inl b =>
      rcases a with ⟨a, c⟩
      rcases b with ⟨b, d⟩
      simp only [componentTransport]
      unfold screenTransport rest boostTo nullVec invariantMass minkowski
      fun_prop

/-- The Lebesgue log-mass half density carries the screened invariant packet
norm, including the canonical boost on every spin component. -/
theorem lintegral_occupationRestWave_norm_sq (ϑ : Cutoff) (n : ℕ)
    {u : Sector (2+n)} (hu : ∀ i, Measurable (fun p => u p i))
    (hs : ∀ᵐ p ∂occupationPacketMeasure n, SpinScreened p (u p)) :
    (∫⁻ z : OccupationLogMassSpace n, ENNReal.ofReal
      (∑ i : Spins (2+n), ‖restWave ϑ z.1.1 z.1.2 u z.2 i‖ ^ 2) ∂occupationLogMassProduct n) =
      ∫⁻ p, ENNReal.ofReal (∑ i : Spins (2+n), ‖u p i‖ ^ 2) ∂occupationPacketMeasure n := by
  let p := occupationLogMassShell ϑ (n := n)
  let F := fun p : Shell (2+n) => ENNReal.ofReal (∑ i : Spins (2+n), ‖u p i‖ ^ 2)
  have hF : Measurable F := by
    unfold F
    exact (Finset.measurable_sum _ fun i _ => (hu i).norm.pow_const _).ennreal_ofReal
  have hnz : ∀ᵐ p ∂occupationPacketMeasure n, ∀ i, p i ≠ 0 :=
    (ae_shell_leg_ne_zero (2+n)).filter_mono
      (MeasureTheory.Measure.AbsolutelyContinuous.ae_le
        (withDensity_absolutelyContinuous _ _))
  have hq := quasiMeasurePreserving_occupationLogMassShell ϑ n
  rw [← lintegral_occupationLogMassProduct_shell ϑ n hF]
  apply lintegral_congr_ae
  filter_upwards [hq.ae hs, hq.ae hnz] with z hzs hznz
  let P := momentumAt ϑ z.1.1 z.2
  let D := halfDensity (2+n) (massAt ϑ z.2) P.1
  have hP : P ∈ futureCone := momentumAt_future ϑ z.1.1 z.2
  have hnorm := transport_rest_norm_sq P hP hznz hzs
  change ENNReal.ofReal (∑ i, ‖(D : ℂ) * transport (rest P) (p z) (u (p z)) i‖ ^ 2) =
    ENNReal.ofReal (D ^ 2) * F (p z)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  change ENNReal.ofReal (D ^ 2 * ∑ i, ‖transport (rest P) (p z) (u (p z)) i‖ ^ 2) = _
  rw [hnorm, ENNReal.ofReal_mul (sq_nonneg D)]

end QG.Scalar.Scattering
