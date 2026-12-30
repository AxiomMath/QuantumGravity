import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz

/-! Dominated convergence of the fixed-input spin contraction on the momentum plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition
open private tensor tensor_mem tensor_sq firstLeg_mem_bound spinTriple_inner_of_firstLeg component_sqrt_le
  from QG.Boson.PlaneSquare
open private shearMajorant shear_majorant_memLp shear_majorant_nonneg shear_symbol_bound
  from QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private orbitMaskedSymbol orbit_mask_symbol_measurable orbit_mask_spin_bound
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem orbit_spin_second_leg_contraction {D : ℕ → Shell 3 → ℂ} {P : Space3 → ℝ}
    (hD : ∀ n, Measurable (D n)) (hP : MemLp P 2 volume) (hBound : ∀ n k, ‖D n k‖ ≤ P (k 1))
    (hZero : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 0))
    (a b d : Component) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {w : Amp}, Amplitude w →
      ‖∫ p, spinTriple a b d (D n) f g w p‖ ≤ ε * normAmp w := by
  let T (p : Space3 × Space3) := (p.1, -p.1 - p.2)
  let B := tensor P (fun k => ‖f k a‖)
  have hT : MeasurePreserving T volume volume := plane_pair 0 2 (by decide)
  have hB : MemLp (fun p => B (T p)) 2 volume :=
    (tensor_mem hP (hf.1 a).norm).comp_measurePreserving hT
  have hFirst (n : ℕ) := (firstLeg_mem_bound a (hD n) hP (hBound n) hf).1
  have hLimit : Tendsto (fun n => ∫ p, ‖firstLeg a (D n) f p‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun n p => ‖firstLeg a (D n) f p‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun p => ‖B (T p)‖ ^ 2)
      (Eventually.of_forall fun n => (hFirst n).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun n => ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        change ‖D n (planeTriple (-p.1 - p.2, p.1)) * f (-p.1 - p.2) a‖ ≤
          ‖P p.1 * ‖f (-p.1 - p.2) a‖‖
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg (f _ _))]
        exact mul_le_mul_of_nonneg_right
          ((hBound n (planeTriple (-p.1 - p.2, p.1))).trans (le_abs_self (P p.1))) (norm_nonneg _))
      (hB.integrable_norm_pow (by decide)) (ae_of_all _ fun p => by
        have hp : Tendsto (fun n => firstLeg a (D n) f p) atTop (𝓝 0) := by
          simpa only [firstLeg, zero_mul] using
            (hZero (planeTriple (-p.1 - p.2, p.1))).mul_const (f (-p.1 - p.2) a)
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hp.norm.pow 2)
  have hSmall : Tendsto (fun n => Real.sqrt (∫ p, ‖firstLeg a (D n) f p‖ ^ 2) * normAmp g)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hLimit).mul_const (normAmp g)
  intro ε hε
  filter_upwards [hSmall.eventually (eventually_lt_nhds hε)] with n hn w hw
  have hLeft : ‖sqRep volume (star (firstLeg a (D n) f))‖ =
      Real.sqrt (∫ p, ‖firstLeg a (D n) f p‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (sqRep volume (star (firstLeg a (D n) f)))),
      sqNorm (hFirst n).star]
    simp only [Pi.star_apply, norm_star]
  have hRight : ‖sqRep volume (tensor (fun k => g k b) (fun k => w k d))‖ ≤
      normAmp g * normAmp w := by
    rw [← Real.sqrt_sq (norm_nonneg (sqRep volume _)), sqNorm (tensor_mem (hg.1 b) (hw.1 d)),
      tensor_sq, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    exact mul_le_mul (component_sqrt_le b hg) (component_sqrt_le d hw)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [spinTriple_inner_of_firstLeg a b d (hFirst n) hg hw]
  calc
    _ ≤ _ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt (∫ p, ‖firstLeg a (D n) f p‖ ^ 2) * (normAmp g * normAmp w) := by
      rw [hLeft]
      exact mul_le_mul_of_nonneg_left hRight (Real.sqrt_nonneg _)
    _ ≤ ε * normAmp w := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)

private theorem orbit_mask_spin_contraction (c : Constants) {M : ℕ → OrbitMask} {N : OrbitMask}
    (h : ∀ k, Tendsto (fun n => (M n).value k) atTop (𝓝 (N.value k)))
    (a : Spins 3) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {w : Amp}, Amplitude w →
      ‖(∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => orbitMaskedSymbol c (M n) k a) f g w p) -
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => orbitMaskedSymbol c N k a) f g w p‖ ≤ ε * normAmp w := by
  let D (n : ℕ) (k : Shell 3) := orbitMaskedSymbol c (M n) k a - orbitMaskedSymbol c N k a
  let A (n : ℕ) (k : Shell 3) := if ‖k 0‖ ≤ ‖k 1‖ then D n k else 0
  let B (n : ℕ) (k : Shell 3) := if ‖k 0‖ ≤ ‖k 1‖ then 0 else D n k
  let σ := Equiv.swap (0 : Fin 3) 1
  let A' (n : ℕ) (k : Shell 3) := A n (k ∘ σ)
  let S (p : Space3 × Space3) := (p.2, p.1)
  have hS : MeasurePreserving S volume volume := plane_pair 1 0 (by decide)
  have hPlane (p : Space3 × Space3) : planeTriple (S p) ∘ σ = planeTriple p := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change -p.2 - p.1 = -p.1 - p.2
      abel
  have hD (n : ℕ) : Measurable (D n) :=
    (orbit_mask_symbol_measurable c (M n) a).sub (orbit_mask_symbol_measurable c N a)
  have hSet : MeasurableSet {k : Shell 3 | ‖k 0‖ ≤ ‖k 1‖} :=
    measurableSet_le (measurable_pi_apply 0).norm (measurable_pi_apply 1).norm
  have hA' (n : ℕ) : Measurable (A' n) :=
    (Measurable.ite hSet (hD n) measurable_const).comp (Measurable.of_eval fun j => measurable_pi_apply (σ j))
  have hB (n : ℕ) : Measurable (B n) := Measurable.ite hSet measurable_const (hD n)
  have hDBound (n : ℕ) (k : Shell 3) : ‖D n k‖ ≤
      if ‖k 0‖ ≤ ‖k 1‖ then shearMajorant c (k 0) else shearMajorant c (k 1) := by
    have hM := (M n).bounds k
    have hN := N.bounds k
    have hAbs : |(M n).value k - N.value k| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hM.1, hN.2], by linarith [hM.2, hN.1]⟩
    dsimp only [D, orbitMaskedSymbol]
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hAbs).trans (shear_symbol_bound c k a)
  have hABound (n : ℕ) (k : Shell 3) : ‖A n k‖ ≤ shearMajorant c (k 0) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simpa only [A, ite_eq_left hk] using hDBound n k
    · simpa only [A, ite_eq_right hk, norm_zero] using shear_majorant_nonneg c (k 0)
  have hA'Bound (n : ℕ) (k : Shell 3) : ‖A' n k‖ ≤ shearMajorant c (k 1) := by
    simpa [A', σ] using hABound n (k ∘ σ)
  have hBBound (n : ℕ) (k : Shell 3) : ‖B n k‖ ≤ shearMajorant c (k 1) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simpa only [B, ite_eq_left hk, norm_zero] using shear_majorant_nonneg c (k 1)
    · simpa only [B, ite_eq_right hk] using hDBound n k
  have hDZero (k : Shell 3) : Tendsto (fun n => D n k) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => ((M n).value k : ℂ)) atTop (𝓝 (N.value k : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (h k)
    simpa only [D, orbitMaskedSymbol, sub_self] using
      (hm.mul_const (trialEinsteinStrongSymbol c k a)).sub_const (orbitMaskedSymbol c N k a)
  have hA'Zero (k : Shell 3) : Tendsto (fun n => A' n k) atTop (𝓝 0) := by
    by_cases hk : ‖(k ∘ σ) 0‖ ≤ ‖(k ∘ σ) 1‖
    · simpa only [A', A, ite_eq_left hk] using hDZero (k ∘ σ)
    · simp only [A', A, ite_eq_right hk, tendsto_const_nhds]
  have hBZero (k : Shell 3) : Tendsto (fun n => B n k) atTop (𝓝 0) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simp only [B, ite_eq_left hk, tendsto_const_nhds]
    · simpa only [B, ite_eq_right hk] using hDZero k
  intro ε hε
  filter_upwards [orbit_spin_second_leg_contraction hA' (shear_majorant_memLp c) hA'Bound hA'Zero
    (a 1) (a 0) (a 2) hg hf (ε / 2) (half_pos hε),
    orbit_spin_second_leg_contraction hB (shear_majorant_memLp c) hBBound hBZero
      (a 0) (a 1) (a 2) hf hg (ε / 2) (half_pos hε)] with n hAn hBn w hw
  have hShift (p : Space3 × Space3) : spinTriple (a 0) (a 1) (a 2) (A n) f g w p =
      spinTriple (a 1) (a 0) (a 2) (A' n) g f w (S p) := by
    have hr : -p.2 - p.1 = -p.1 - p.2 := by abel
    simp only [spinTriple, S, A', hPlane p, hr]
    ring
  have hA'int := spinTriple_integrable (a 1) (a 0) (a 2) (hA' n)
    (shear_majorant_memLp c) (hA'Bound n) hg hf hw
  have hAint : Integrable (spinTriple (a 0) (a 1) (a 2) (A n) f g w) :=
    (hS.integrable_comp_of_integrable hA'int).congr (ae_of_all _ fun p => (hShift p).symm)
  have hARead : (∫ p, spinTriple (a 0) (a 1) (a 2) (A n) f g w p) =
      ∫ p, spinTriple (a 1) (a 0) (a 2) (A' n) g f w p := by
    simp_rw [hShift]
    exact plane_integral_comp hS hA'int.aestronglyMeasurable
  have hSplit : (fun p => spinTriple (a 0) (a 1) (a 2) (fun k => orbitMaskedSymbol c (M n) k a) f g w p -
      spinTriple (a 0) (a 1) (a 2) (fun k => orbitMaskedSymbol c N k a) f g w p) =
      fun p => spinTriple (a 0) (a 1) (a 2) (A n) f g w p + spinTriple (a 0) (a 1) (a 2) (B n) f g w p := by
    funext p
    by_cases hp : ‖planeTriple p 0‖ ≤ ‖planeTriple p 1‖ <;>
      simp only [spinTriple, A, B, hp, ite_true, ite_false, D] <;> ring
  rw [← integral_sub (orbit_mask_spin_bound c (M n) a hf hg hw).1 (orbit_mask_spin_bound c N a hf hg hw).1,
    hSplit, integral_add hAint (spinTriple_integrable (a 0) (a 1) (a 2) (hB n)
      (shear_majorant_memLp c) (hBBound n) hf hg hw), hARead]
  exact (norm_add_le _ _).trans ((add_le_add (hAn hw) (hBn hw)).trans_eq (by ring))

end QG.Scalar.Dynamics.Einstein
