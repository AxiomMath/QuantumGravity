import QG.Scalar.Scattering.Radial.OccupationLogMassInverse
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-! The reverse norm identity from the physical log-mass L² product. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def occupationRadialReturn (ϑ : Cutoff) {n : ℕ}
    (a : OccupationLogMassSpace n → Spins (2+n) → ℂ) : Sector (2+n) :=
  fun p => radialReconstruct p (a (occupationLogMassCoordinates ϑ p))

theorem measurable_occupationRadialReturn (ϑ : Cutoff) {n : ℕ}
    {a : OccupationLogMassSpace n → Spins (2+n) → ℂ}
    (ha : ∀ i, Measurable (fun z => a z i)) (i : Spins (2+n)) :
    Measurable (fun p => occupationRadialReturn ϑ a p i) := by
  let b (p : Shell (2+n)) := a (occupationLogMassCoordinates ϑ p)
  have hb (i : Spins (2+n)) : Measurable (fun p => b p i) :=
    (ha i).comp (measurable_occupationLogMassCoordinates ϑ n)
  change Measurable (fun p : Shell (2+n) => transport (boostTo (total p)) (restShape p) (b p) i /
    (halfDensity (2+n) (invariantMass (total p)) (total p).1 : ℂ))
  refine Measurable.div ?_ ?_
  · unfold transport
    apply Finset.measurable_sum
    intro j _
    refine Measurable.mul ?_ (hb j)
    apply Finset.measurable_prod
    intro l _
    cases j l with
    | inr a => cases i l <;> simp [componentTransport]
    | inl a =>
      cases i l with
      | inr b => simp [componentTransport]
      | inl b =>
        rcases a with ⟨a, c⟩
        rcases b with ⟨b, d⟩
        simp only [componentTransport]
        unfold screenTransport restShape rest boostTo total nullVec invariantMass minkowski
        fun_prop
  · unfold halfDensity total nullVec invariantMass minkowski
    fun_prop

theorem lintegral_occupationRadialReturn_norm_sq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {a : OccupationLogMassSpace n → Spins (2+n) → ℂ} (ha : ∀ i, Measurable (fun z => a z i))
    (hs : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n, SpinScreened z.1.2 (a z)) :
    (∫⁻ p, ENNReal.ofReal (∑ i, ‖occupationRadialReturn ϑ a p i‖ ^ 2) ∂occupationPacketMeasure n) =
      ∫⁻ z, ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2) ∂occupationLogMassProduct n := by
  let F := fun p => ENNReal.ofReal (∑ i, ‖occupationRadialReturn ϑ a p i‖ ^ 2)
  have hF : Measurable F :=
    (Finset.measurable_sum _ fun i _ => (measurable_occupationRadialReturn ϑ ha i).norm.pow_const _).ennreal_ofReal
  change (∫⁻ p, F p ∂occupationPacketMeasure n) = _
  rw [← lintegral_occupationLogMassProduct_shell ϑ n hF]
  have hms : ∀ᵐ p ∂occupationPacketMeasure n, massShell p :=
    (ae_shell_massShell c (n := 2+n) (by omega)).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
        (fun p => ENNReal.ofReal (onShell p))).ae_le
  have hz := (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hms
  refine lintegral_congr_ae ?_
  filter_upwards [hs, hz, ae_occupationLogMassProduct_restTotal n] with z hza hp hq
  let p := occupationLogMassShell ϑ z
  let P := momentumAt ϑ z.1.1 z.2
  let D := halfDensity (2+n) (massAt ϑ z.2) P.1
  have hP : total p = P := total_shellAt_momentumAt ϑ z.1.2 hq z.1.1 z.2
  have hm : invariantMass P = massAt ϑ z.2 := invariantMass_momentumAt ϑ z.1.1 z.2
  have hcoord : occupationLogMassCoordinates ϑ p = z := occupationLogMassCoordinates_shell ϑ z hq
  have hshape : restShape p = z.1.2 := congrArg (fun z : OccupationLogMassSpace n => z.1.2) hcoord
  have hd : halfDensity (2+n) (invariantMass (total p)) (total p).1 = D := by
    rw [hP, hm]
  have hD : 0 < D := hd ▸ halfDensity_total_pos hp
  change ENNReal.ofReal (D^2) * ENNReal.ofReal
    (∑ i, ‖radialReconstruct p (a (occupationLogMassCoordinates ϑ p)) i‖ ^ 2) = _
  rw [hcoord, radialReconstruct_norm_sq hp (hshape ▸ hza), hd,
    ← ENNReal.ofReal_mul (sq_nonneg D), mul_comm (D^2), div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')]

theorem measurable_cartesian_component (c : Constants) {n : ℕ} {u : Sector n}
    {i : Spins n} (hu : Measurable (fun p => u p i)) :
    Measurable (fun k => cartesian c u k i) := by
  have hs : Measurable (fun k : Shell n => c.hbar • k) := measurable_const_smul _
  have hj : Measurable (fun p : Shell n => (jac c p : ℂ)) := by unfold jac; fun_prop
  exact (hu.comp hs).div (hj.comp hs)

theorem lintegral_occupationPacketMeasure_cartesian_norm_sq (c : Constants) (n : ℕ)
    {u : Sector (2+n)} (hu : ∀ i, Measurable (fun p => u p i)) :
    (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c u k i‖ ^ 2)) =
      ∫⁻ p, ENNReal.ofReal (∑ i, ‖u p i‖ ^ 2) ∂occupationPacketMeasure n := by
  let F : Shell (2+n) → ℝ≥0∞ :=
    fun k => ENNReal.ofReal (∑ i : Spins (2+n), ‖cartesian c u k i‖ ^ 2)
  have hF : Measurable F :=
    (Finset.measurable_sum _ fun i _ => (measurable_cartesian_component c (hu i)).norm.pow_const _).ennreal_ofReal
  change (∫⁻ k, F k) = _
  rw [← lintegral_occupationPacketMeasure_cartesian c n hF]
  have hae := (ae_shell_leg_ne_zero (2+n)).filter_mono
    (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
      (fun p => ENNReal.ofReal (onShell p))).ae_le
  apply lintegral_congr_ae
  filter_upwards [hae] with p hp
  have hj : 0 < jac c p := by
    unfold jac
    refine Finset.prod_pos fun j _ => Real.sqrt_pos.2 ?_
    exact div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hp j))) (pow_pos c.quantum _)
  simp only [F, cartesian, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hj.le, div_pow, ← Finset.sum_div,
    ← ENNReal.ofReal_mul (sq_nonneg (jac c p)), mul_comm (jac c p ^ 2),
    div_mul_cancel₀ _ (pow_ne_zero _ hj.ne')]

theorem lintegral_occupationRadialReturn_cartesian_norm_sq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {a : OccupationLogMassSpace n → Spins (2+n) → ℂ} (ha : ∀ i, Measurable (fun z => a z i))
    (hs : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n, SpinScreened z.1.2 (a z)) :
    (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (occupationRadialReturn ϑ a) k i‖ ^ 2)) =
      ∫⁻ z, ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2) ∂occupationLogMassProduct n := by
  rw [lintegral_occupationPacketMeasure_cartesian_norm_sq c n
    (fun i => measurable_occupationRadialReturn ϑ ha i),
    lintegral_occupationRadialReturn_norm_sq c ϑ n ha hs]

end QG.Scalar.Scattering
