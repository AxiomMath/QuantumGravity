import QG.Scalar.Measurements.Survey.Apparatus.PilotPairedFrameJets
import QG.Scalar.Geometry.Flow.LinearizedAxis
import QG.Scalar.Fields.Operators.InfraredGenerator

/-! The ordinary Hamiltonian velocity loses one order on the original
Einstein background, via a spatial commute of its actual Hessian. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Canonical Canonical.BH.RegularFlow
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet DifferenceProof

open private infrared_scale_eq from QG.Scalar.Fields.Operators.InfraredGenerator

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private theorem normAmp_add_bound {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f + g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

private theorem normAmp_complex_smul {f : Amp} (hf : Amplitude f) (z : ℂ) :
    normAmp (z • f) = ‖z‖ * normAmp f := by
  rw [← ampLp_norm (amplitude_smul z hf), ampLp_smul z hf, norm_smul, ampLp_norm hf]

private theorem normAmp_nonnegative (f : Amp) : 0 ≤ normAmp f := Real.sqrt_nonneg _

private theorem norm_le_bracket (k : Space3) : ‖k‖ ≤ bracket k :=
  Real.le_sqrt_of_sq_le (by linarith)

private theorem weighted_norm_sq_le {f : Amp} {a b : Space3 → ℝ}
    (hf : Amplitude f) (ha : Amplitude (weightedAmp f a))
    (hb : Amplitude (weightedAmp f b)) (h : ∀ k, a k ^ 2 = b k) :
    normAmp (weightedAmp f a) ^ 2 ≤ normAmp f * normAmp (weightedAmp f b) := by
  have hp : pairAmp (weightedAmp f a) (weightedAmp f a) = pairAmp f (weightedAmp f b) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
    simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [← h k, Complex.ofReal_pow]
    ring
  have hbnd := (Complex.abs_re_le_norm _).trans (pair_bound hf hb)
  rw [← hp, pair_norm_sq ha, ← Complex.ofReal_pow, Complex.ofReal_re, abs_of_nonneg (sq_nonneg _)] at hbnd
  exact hbnd

/-- Interpolation for the literal Hamiltonian velocity in ordinary amplitude
coordinates. The estimate includes the zero-frequency endpoint. -/
theorem pilotHamiltonianVelocity_sq {c : Constants} {g : Amp} (hg : X 2 g) :
    normAmp (toAmp c (vectorField g)) ^ 2 ≤
      c.hbar⁻¹ * (normAmp g * xNorm 1 g) := by
  let a (k : Space3) := Real.sqrt ‖k‖
  let b (k : Space3) := ‖k‖
  have h₁ := (lower_X (show 1 ≤ 2 by decide) hg).1
  have h₀ := (amplitude_norm_of_X hg).1
  have hb : Amplitude (weightedAmp g b) ∧ normAmp (weightedAmp g b) ≤ xNorm 1 g := by
    simpa only [one_mul] using weighted_amplitude_of_X h₁ (w := b) (by dsimp [b]; fun_prop)
      (B := 1) (fun k => by simpa [b] using norm_le_bracket k)
  have ha : Amplitude (weightedAmp g a) := by
    apply (weighted_amplitude_of_X h₁ (w := a) (by dsimp [a]; fun_prop) (B := 2) ?_).1
    intro k
    rw [pow_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hK := norm_le_bracket k
    have hB : 1 ≤ bracket k := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖k‖])
    change Real.sqrt ‖k‖ ≤ _
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ bracket k from by positivity)]
  have hRep : toAmp c (vectorField g) =
      (-Complex.I * ((Real.sqrt c.hbar)⁻¹ : ℝ) : ℂ) • weightedAmp g a := by
    funext k i
    simp only [toAmp, vectorField, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, a, Complex.ofReal_inv]
    have h := congrArg Complex.ofReal (infrared_scale_eq c k)
    push_cast at h
    linear_combination (-Complex.I * g k i) * h
  rw [hRep, normAmp_complex_smul ha, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt c.quantum.le]
  exact mul_le_mul_of_nonneg_left ((weighted_norm_sq_le h₀ ha hb.1
    (fun k => Real.sq_sqrt (norm_nonneg k))).trans
    (mul_le_mul_of_nonneg_left hb.2 (normAmp_nonnegative _))) (inv_nonneg.mpr c.quantum.le)

/-- Uniform zeroth and first-order bounds for the actual physical Hessian.
The base point has an order-three energy bound. -/
theorem pilotHessian_orderOne {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ r > 0, r ≤ G.radius ∧ ∀ M ≥ 0, ∃ A > 0,
      ∀ {y v : Amp}, inBall r y → SmoothEnergy y → xNorm 3 y ≤ M → SmoothEnergy v →
        normAmp (G.linearization y v) ≤ A * normAmp v ∧
          xNorm 1 (G.linearization y v) ≤ (4 * A) * xNorm 1 v := by
  obtain ⟨r₀, hr₀, hr₀G, D₀, hD₀, hw⟩ := G.weak_bound
  obtain ⟨r₁, hr₁, _, D₁, hD₁, hj⟩ := G.jet_bounds 2
  let r := min r₀ r₁
  refine ⟨r, lt_min hr₀ hr₁, (min_le_left ..).trans hr₀G, fun M hM => ?_⟩
  let A₀ := 1 + D₀ * r₀
  let A := A₀ + D₁ * M
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hA : A₀ ≤ A := le_add_of_nonneg_right (mul_nonneg hD₁.le hM)
  refine ⟨A, hA₀.trans_le hA, ?_⟩
  intro y v hy hyS hyM hv
  let g := G.linearization y v
  have hy₀ : inBall r₀ y := ⟨hy.1, hy.2.trans_le (min_le_left ..)⟩
  have hy₁ : inBall r₁ y := ⟨hy.1, hy.2.trans_le (min_le_right ..)⟩
  have hyG : inBall G.radius y := ⟨hy.1, hy₀.2.trans_le hr₀G⟩
  have hweak (w : Amp) (hW : X 2 w) : normAmp (G.linearization y w) ≤ A₀ * normAmp w := by
    have hLin := (amplitude_norm_of_X (G.linearization_X y w)).1
    have hWa := (amplitude_norm_of_X hW).1
    calc
      _ = normAmp ((G.linearization y w - w) + w) := by rw [sub_add_cancel]
      _ ≤ normAmp (G.linearization y w - w) + normAmp w :=
        normAmp_add_bound (amplitude_sub hLin hWa) hWa
      _ ≤ D₀ * xNorm 2 y * normAmp w + normAmp w := add_le_add (hw y hy₀ w hW) le_rfl
      _ ≤ A₀ * normAmp w := by
        dsimp [A₀]
        rw [add_mul, one_mul, add_comm (normAmp w)]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy₀.2.le hD₀.le) (normAmp_nonnegative _)) le_rfl
  have hzero : X 0 g := (lower_X (show 0 ≤ 2 by decide) (G.linearization_X y v)).1
  have hv₀ : normAmp v ≤ xNorm 1 v := (amplitude_norm_of_order (hv 1)).2
  have hs (j : Axis) : X 0 (spatialAxis j g) ∧ normAmp (spatialAxis j g) ≤ A * xNorm 1 v := by
    obtain ⟨hx, he⟩ := G.linearization_spatialAxis hyG hyS hv j
    refine ⟨(lower_X (show 0 ≤ 2 by decide) hx).1, ?_⟩
    have hvj := (spatialAxis_bound 2 j (hv 3)).1
    have hjet : normAmp (G.jet y ![spatialAxis j y, v]) ≤ D₁ * M * normAmp v := by
      have h := G.jet_weak (u := ![spatialAxis j y, v]) hyG
        (fun i => by fin_cases i
                     · exact (spatialAxis_bound 2 j (hyS 3)).1
                     · exact hv 2) (1 : Fin 2) (M := M) (fun i hi => by
        fin_cases i
        · exact (coordinates_norm_le_xNorm (spatialAxis_bound 2 j (hyS 3)).1).trans
            ((spatialAxis_bound 2 j (hyS 3)).2.trans hyM)
        · exact (hi rfl).elim)
      rw [show (Nat.succ 0).succ - 1 = 1 from rfl, pow_one, Matrix.cons_val_one] at h
      change normAmp (G.jet y ![spatialAxis j y, v]) ≤
        ‖iteratedFDeriv ℝ 2 (physicalRiesz ∘ G.load) (coordinates 2 y)‖ * M * normAmp v at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hj y hy₁ 2 le_rfl) hM) (normAmp_nonnegative _))
    have hjv : normAmp (spatialAxis j v) ≤ xNorm 1 v := by
      simpa only [xNorm_zero_eq_normAmp] using (spatialAxis_bound 0 j (hv 1)).2
    calc
      _ = normAmp (G.jet y ![spatialAxis j y, v] + G.linearization y (spatialAxis j v)) :=
        normCongr he
      _ ≤ normAmp (G.jet y ![spatialAxis j y, v]) + normAmp (G.linearization y (spatialAxis j v)) :=
        normAmp_add_bound (amplitude_norm_of_X (G.jet_X _ _)).1
          (amplitude_norm_of_X (G.linearization_X _ _)).1
      _ ≤ D₁ * M * normAmp v + A₀ * normAmp (spatialAxis j v) :=
        add_le_add hjet (hweak _ hvj)
      _ ≤ A * xNorm 1 v := by
        calc
          _ ≤ D₁ * M * xNorm 1 v + A₀ * xNorm 1 v :=
            add_le_add (mul_le_mul_of_nonneg_left hv₀ (mul_nonneg hD₁.le hM))
              (mul_le_mul_of_nonneg_left hjv hA₀.le)
          _ = _ := by dsimp only [A]; ring
  have hg₀ := (hweak v (hv 2)).trans (mul_le_mul_of_nonneg_right hA (normAmp_nonnegative _))
  refine ⟨hg₀, ?_⟩
  calc
    _ ≤ xNorm 0 g + ∑ j : Axis, xNorm 0 (spatialAxis j g) :=
      (higher_X_of_spatial 0 hzero (fun j => (hs j).1)).2
    _ ≤ A * xNorm 1 v + ∑ _j : Axis, A * xNorm 1 v := by
      simp only [xNorm_zero_eq_normAmp]
      exact add_le_add (hg₀.trans (mul_le_mul_of_nonneg_left hv₀ (hA₀.le.trans hA)))
        (Finset.sum_le_sum fun j _ => (hs j).2)
    _ = _ := by simp [Axis]; ring

end QG.Scalar.Laboratory.NativePilotAdmission
