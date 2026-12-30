import QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryRows
import QG.Scalar.Scattering.LowerClock.LowerClockGateBudget
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

/-! The ordinary conserving kernel between two Cartesian columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c}

open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

/-- Compensated Schur on the original conserving measure holds for arbitrary
Cartesian square-integrable inputs, including either active radial image. -/
theorem lowerClock_compensatedActiveEntry {r s n : ℕ} (p : Packets x)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (K : KernelRS r s) (i : Spins r) (j : Spins s)
    (hK : Measurable (fun z : Shell r × Shell s => K z.1 z.2 i j))
    (θ : Shell r × Shell s → ℝ) (hθ : Measurable θ) (hθ₀ : ∀ z, 0 < θ z)
    {L R : ℝ≥0∞} (hL : L ≠ ⊤) (hR : R ≠ ⊤)
    (hm : ActiveWeightedMarginals p K i j θ L R)
    (u : Shell n → Sector r) (v : Shell n → Sector s)
    (hu : MemLp (fun z : Shell n × Shell r => cartesian c (u z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hv : MemLp (fun z : Shell n × Shell s => cartesian c (v z.1) z.2 j) 2
      ((volume : Measure (Shell n)).prod volume)) :
    let ρ := (volume : Measure (Shell n)).prod (p.measure r s)
    let F (z : Shell n × (Shell r × Shell s)) :=
      conj (v z.1 z.2.2 j) * K z.2.1 z.2.2 i j * u z.1 z.2.1 i
    Integrable F ρ ∧ (∫ z, ‖F z‖ ∂ρ) ≤
      Real.sqrt (L.toReal * ∫ z : Shell n × Shell r, ‖cartesian c (u z.1) z.2 i‖^2) *
      Real.sqrt (R.toReal * ∫ z : Shell n × Shell s, ‖cartesian c (v z.1) z.2 j‖^2) := by
  intro ρ F
  let Z (z : Shell r × Shell s) := ‖K z.1 z.2 i j‖
  let wL (z : Shell r × Shell s) := Real.sqrt (Z z * θ z) * |jac c z.1|
  let wR (z : Shell r × Shell s) := Real.sqrt (Z z * (θ z)⁻¹) * |jac c z.2|
  have hZ : ∀ z, 0 ≤ Z z := fun _ => norm_nonneg _
  have hJL : Measurable (fun z : Shell r × Shell s => jac c z.1) := by unfold jac; fun_prop
  have hJR : Measurable (fun z : Shell r × Shell s => jac c z.2) := by unfold jac; fun_prop
  have hwL : Measurable wL := ((hK.norm.mul hθ).sqrt).mul hJL.abs
  have hwR : Measurable wR := ((hK.norm.mul hθ.inv).sqrt).mul hJR.abs
  have hLsq (z) : wL z^2 = ‖K z.1 z.2 i j‖ * θ z * (jac c z.1)^2 := by
    dsimp only [wL]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hZ z) (hθ₀ z).le), sq_abs]
  have hRsq (z) : wR z^2 = ‖K z.1 z.2 i j‖ * (θ z)⁻¹ * (jac c z.2)^2 := by
    dsimp only [wR]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hZ z) (inv_nonneg.mpr (hθ₀ z).le)), sq_abs]
  have hsize (z) : ‖K z.1 z.2 i j‖ * |jac c z.1| * |jac c z.2| ≤ wL z * wR z := by
    have he : (Z z * θ z) * (Z z * (θ z)⁻¹) = (Z z)^2 := by
      field_simp [(hθ₀ z).ne']
    have hsqrt : Real.sqrt (Z z * θ z) * Real.sqrt (Z z * (θ z)⁻¹) = Z z := by
      rw [← Real.sqrt_mul (mul_nonneg (hZ z) (hθ₀ z).le), he, Real.sqrt_sq (hZ z)]
    dsimp only [wL, wR]
    calc
      _ = (Real.sqrt (Z z * θ z) * Real.sqrt (Z z * (θ z)⁻¹)) * |jac c z.1| * |jac c z.2| := by
        rw [hsqrt]
      _ ≤ _ := le_of_eq (by ring)
  have hi := lowerClock_cartesian_active_entry_bound (n := n) p hr hs
    (fun z => K z.1 z.2 i j) hK univ MeasurableSet.univ wL wR hwL hwR
    (fun z => by dsimp [wL]; positivity) (fun z => by dsimp [wR]; positivity)
    (ae_of_all _ hsize) hL hR
    (by simpa only [Measure.restrict_univ, hLsq] using hm.1)
    (by simpa only [Measure.restrict_univ, hRsq] using hm.2)
    (fun k => cartesian c (u k)) (fun k => cartesian c (v k)) i j hu hv
    (ae_of_all _ fun _ h => (h (mem_univ _)).elim)
  have hμ := p.coarea r s hr hs
  let : SigmaFinite (p.measure r s) := conservation_sigmaFinite hμ
  have he := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (Shell n))) (ν := p.measure r s)).ae hμ.1
  have hEq : (fun z : Shell n × (Shell r × Shell s) =>
      conj (invariant c (cartesian c (v z.1)) z.2.2 j) *
        K z.2.1 z.2.2 i j * invariant c (cartesian c (u z.1)) z.2.1 i) =ᵐ[ρ] F := by
    filter_upwards [he] with z hz
    rw [invariant_cartesian_of_massShell (v z.1) hz.2.1, invariant_cartesian_of_massShell (u z.1) hz.1]
  change Integrable _ ρ ∧ _ at hi
  refine ⟨hi.1.congr hEq, ?_⟩
  rw [← integral_congr_ae (hEq.mono fun _ h => congrArg norm h)]
  exact hi.2

end QG.Scalar.Scattering
