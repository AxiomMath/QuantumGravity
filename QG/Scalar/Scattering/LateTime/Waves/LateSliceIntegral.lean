import QG.Scalar.Scattering.LateTime.Waves.LateSliceWave
import QG.Scalar.Scattering.LateTime.Waves.LateSliceFactor

/-! A bound on the timed active slices controls their full spectator lift. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

private theorem lateSliceIntegral_density {n : ℕ} {S : Set (Shell n)} (hS : IsCompact S)
    (hleg : ∀ z ∈ S, ∀ i, z i ≠ 0) : Integrable (S.indicator onShell) volume := by
  have hc : ContinuousOn (onShell : Shell n → ℝ) S := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    unfold ContinuousAt onShell
    refine tendsto_finsetProd Finset.univ (f := fun i (k : Shell n) => legMeasure (k i))
      (a := fun i => legMeasure (z i)) fun i _ => ?_
    have hpos := norm_pos_iff.mpr (hleg z hz i)
    have hf : ContinuousAt (fun k : Shell n => (2 * Real.pi) ^ 3 * 2 * ‖k i‖) z :=
      continuousAt_const.mul (continuous_apply i).continuousAt.norm
    exact hf.inv₀ (by positivity)
  exact (hc.integrableOn_compact hS).integrable_indicator hS.measurableSet

/-- A compact spectator support gives one bound for the free trial lift,
uniform in the active kernel, valid width, date, and positive dilation. -/
theorem late_slice_integral {c : Constants} {x : Realized c} (p : Packets x) (ϑ : Cutoff)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {S : Set (Shell n)} (hS : IsCompact S)
    (hleg : ∀ z ∈ S, ∀ i, z i ≠ 0) :
    ∃ M ≥ (0 : ℝ), ∀ {a w : ℝ}, 0 < a → WidthValid (some w) →
      ∀ (t : ℝ) (K : KernelRS r s) {u : Sector (r+n)} {v : Sector (s+n)},
        Ordered (cartesian c u) → Ordered (cartesian c v) → ∀ D : ℝ,
        (∀ j : Spins n, ∀ᵐ z : Shell n ∂volume,
          let U := lateTimed c a t (lateSlice (symmetrize u) z j)
          let V := lateTimed c a t (lateSlice (symmetrize v) z j)
          Ordered (cartesian c U) ∧ Ordered (cartesian c V) ∧
            ‖RadialForms.active p ϑ (some w) K U V‖ ≤ S.indicator (fun _ => D) z) →
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
          (x.F.free t (p.trial a u)) (x.F.free t (p.trial a v))‖ ≤ M * D := by
  let W := S.indicator (onShell : Shell n → ℝ)
  let B := ∫ z, W z
  have hW : Integrable W volume := lateSliceIntegral_density hS hleg
  have hB : 0 ≤ B := integral_nonneg (indicator_nonneg fun z _ => onShell_nonneg z)
  refine ⟨‖(RadialForms.coefficient r s n : ℂ)‖ * Fintype.card (Spins n) * B, by positivity, ?_⟩
  intro a w ha hw t K u v hu hv D hSlice
  let b := c.hbar⁻¹ * a
  have hb : 0 < b := mul_pos (inv_pos.mpr c.quantum) ha
  have hbpow : (((b ^ (3*n) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hb.ne')
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) hb.ne'
  have hDim : Module.finrank ℝ (Shell n) = 3 * n := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  let X := x.F.free t (p.trial a u)
  let Y := x.F.free t (p.trial a v)
  let F (j : Spins n) (z : Shell n) :=
    RadialForms.active p ϑ (some w) K (spectator x X z j) (spectator x Y z j)
  let G (j : Spins n) (z : Shell n) := RadialForms.active p ϑ (some w) K
    (lateTimed c a t (lateSlice (symmetrize u) z j))
    (lateTimed c a t (lateSlice (symmetrize v) z j))
  have hEntry (j : Spins n) : ∀ᵐ z : Shell n ∂volume,
      (((b ^ (3*n) : ℝ) : ℂ)) * F j (b • z) = (onShell z : ℂ) * G j z := by
    filter_upwards [late_slice_wave p hu ha t j, late_slice_wave p hv ha t j,
      hScale.ae (spectator_cartesian_ordered r n X j),
      hScale.ae (spectator_cartesian_ordered s n Y j),
      hSlice j, ae_shell_leg_ne_zero n] with z heU heV hOrdU hOrdV hMaj hz
    have hEq : F j (b • z) = (lateSliceWeight c a t z * conj (lateSliceWeight c a t z)) * G j z :=
      late_active_smul p ϑ hw hr hs K hOrdU hOrdV hMaj.1 hMaj.2.1 heU heV
    rw [hEq, ← mul_assoc]
    exact congrArg (fun q : ℂ => q * G j z) (late_slice_weight c ha t hz)
  have hInt (j : Spins n) : (∫ z, F j z) = ∫ z, (onShell z : ℂ) * G j z := by
    calc
      _ = ∫ z, (((b ^ (3*n) : ℝ) : ℂ)) * F j (b • z) := by
        rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (F j) b (hR := hb.le),
          hDim, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hbpow, one_mul]
      _ = _ := integral_congr_ae (hEntry j)
  have hBound (j : Spins n) : ‖∫ z, F j z‖ ≤ B * D := by
    rw [hInt]
    have hDom : ∀ᵐ z : Shell n ∂volume, ‖(onShell z : ℂ) * G j z‖ ≤ W z * D := by
      filter_upwards [hSlice j] with z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (onShell_nonneg z)]
      have hle : ‖G j z‖ ≤ S.indicator (fun _ => D) z := hz.2.2
      refine (mul_le_mul_of_nonneg_left hle (onShell_nonneg z)).trans_eq ?_
      by_cases hzS : z ∈ S <;> simp [W, hzS]
    exact (norm_integral_le_of_norm_le (hW.mul_const D) hDom).trans_eq (by rw [integral_mul_const])
  change ‖(RadialForms.coefficient r s n : ℂ) * ∑ j, ∫ z, F j z‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖(RadialForms.coefficient r s n : ℂ)‖ * ∑ _j : Spins n, B * D :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hBound j))
        (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end QG.Scalar.Scattering
