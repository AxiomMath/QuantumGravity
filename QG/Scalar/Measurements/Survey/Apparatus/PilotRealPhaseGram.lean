import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalCube
import QG.Scalar.Measurements.Survey.Apparatus.PilotGramPerturbation
import QG.Scalar.Measurements.Survey.Apparatus.PilotPlaneWaveNormalForm
import QG.Scalar.Measurements.Survey.Apparatus.PilotSeparatedSymbol

/-! Lower Gram perturbation for the literal two real phases of the
same reciprocal bank. -/

noncomputable section
open MeasureTheory Filter Set WithLp
open scoped ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
set_option autoImplicit false

def grazingSignedSite {I : Type} (n : I → Fin 3 → ℤ) (p : I × Bool) : Fin 3 → ℤ :=
  if p.2 then -n p.1 else n p.1

theorem grazingSignedSite_injective {I : Type} {n : I → Fin 3 → ℤ}
    (hn : Function.Injective n) (hopp : ∀ i j, n i ≠ -n j) :
    Function.Injective (grazingSignedSite n) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  cases s <;> cases t <;> simp only [grazingSignedSite, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact congrArg (fun u => (u, false)) (hn h)
  · exact (hopp i j h).elim
  · exact (hopp j i h.symm).elim
  · exact congrArg (fun u => (u, true)) (hn (neg_injective h))

theorem grazingReciprocalSite_signed {I : Type} (n : I → Fin 3 → ℤ) (r : ℝ) (i : I) (s : Bool) :
    grazingReciprocalSite r (grazingSignedSite n (i, s)) =
      grazingSignedCarrier (grazingReciprocalSite r (n i)) s := by
  cases s
  · rfl
  · ext j
    change r * ((-n i j : ℤ) : ℝ) = -(r * (n i j : ℝ))
    simp

def grazingSignedCoefficient {I : Type} (a : I × Bool → ℝ) (p : I × Bool) : ℂ :=
  ∑ sine : Bool, (a (p.1, sine) : ℂ) * grazingPhaseCoefficient sine p.2

theorem grazingSignedCoefficient_norm_sq {I : Type} [Fintype I] (a : I × Bool → ℝ) :
    (∑ p, ‖grazingSignedCoefficient a p‖ ^ 2) = (∑ p, (a p) ^ 2) / 2 := by
  have h (i : I) (s : Bool) : ‖grazingSignedCoefficient a (i, s)‖ ^ 2 =
      ((a (i, false)) ^ 2 + (a (i, true)) ^ 2) / 4 := by
    cases s <;>
      simp [grazingSignedCoefficient, grazingPhaseCoefficient, Complex.sq_norm,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im] <;> ring
  simp_rw [Fintype.sum_prod_type, h, Fintype.sum_bool]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

abbrev GrazingCubeL2 (a : Fin 3 → ℝ) (d : ℝ) :=
  Lp ℂ 2 ((volume : Measure Space3).restrict (grazingOriginalCube a d))

abbrev GrazingCubeTensor (a : Fin 3 → ℝ) (d : ℝ) :=
  PiLp 2 (fun _ : Axis × Axis => GrazingCubeL2 a d)

def grazingCubeFrozenSymbol (z : Space3) (K w : ℝ) (ξ : Space3) (b : Axis × Axis) : ℂ :=
  (((K ^ 3 * w)⁻¹ : ℝ) : ℂ) * grazingCubicSymbol z ξ b.1 b.2

def grazingCubeErrorSymbol (z : Space3) (K w : ℝ) (ξ : Space3) (b : Axis × Axis)
    (low : List GrazingPlaneWaveTerm) (x : Space3) : ℂ :=
  (((K ^ 3 * w)⁻¹ : ℝ) : ℂ) *
    (grazingCubicSymbol x ξ b.1 b.2 - grazingCubicSymbol z ξ b.1 b.2 +
      grazingPlaneWavePolynomial low x ξ)

private theorem cubeSynthesis_ae {I : Type} [Fintype I] (a : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d)
    (n : I → Fin 3 → ℤ) (c : I → ℂ) (s : I → Axis × Axis → ℂ) (b : Axis × Axis) :
    (frozenFourierSynthesis (fun i => grazingCubeWaveLp a hd (n i)) c s) b =ᵐ[
      (volume : Measure Space3).restrict (grazingOriginalCube a d)]
      fun x => ∑ i, (c i * s i b) * grazingCubeWave d (n i) x := by
  change (∑ i, (c i * s i b) • grazingCubeWaveLp a hd (n i)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (c i * s i b) • grazingCubeWaveLp a hd (n i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i * s i b) (grazingCubeWaveLp a hd (n i))),
    ae_all_iff.mpr (fun i => (grazingCubeWave_memLp a hd (n i)).coeFn_toLp)] with x hx hy hz
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hy i, Pi.smul_apply, smul_eq_mul]
    exact congrArg (fun v => c i * s i b * v) (hz i)

/-- The precise remaining symbol input is one separated budget per
Cartesian entry. A common normalized budget (E) loses exactly (3E)
against the frozen bank before the real-phase factor (1/sqrt{2}). -/
theorem grazingRealCubeGram_of_errorBudget {I : Type} [Fintype I]
    (n : I → Fin 3 → ℤ) (hn : Function.Injective n) (hopp : ∀ i j, n i ≠ -n j)
    (a : Fin 3 → ℝ) {d : ℝ} (hd : 0 < d) (z : Space3) (K w : ℝ)
    (c : I × Bool → ℝ) (u : GrazingCubeTensor a d) (low : Axis × Axis → List GrazingPlaneWaveTerm)
    {g E : ℝ} (hg : 0 ≤ g)
    (frozen : ∀ p : I × Bool,
      g ^ 2 ≤ ∑ b : Axis × Axis, ‖grazingCubeFrozenSymbol z K w
        (grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)) b‖ ^ 2)
    (error : ∀ b, GrazingSeparatedBound ((volume : Measure Space3).restrict (grazingOriginalCube a d))
      (fun x p => grazingCubeErrorSymbol z K w
        (grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)) b (low b) x) E)
    (profile : ∀ b, ∀ᵐ x ∂(volume : Measure Space3).restrict (grazingOriginalCube a d),
      u b x = ∑ p : I × Bool, (grazingSignedCoefficient c p *
        (grazingCubeFrozenSymbol z K w
          (grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)) b +
          grazingCubeErrorSymbol z K w
            (grazingReciprocalSite (2 * Real.pi / d) (grazingSignedSite n p)) b (low b) x)) *
        grazingCubeWave d (grazingSignedSite n p) x) :
    (g - 3 * E) * (grazingSlotNorm c / Real.sqrt 2) ≤ ‖u‖ := by
  let v := grazingSignedSite n
  let ξ := fun p => grazingReciprocalSite (2 * Real.pi / d) (v p)
  let e := fun p => grazingCubeWaveLp a hd (v p)
  let f := fun p => grazingCubeWave d (v p)
  let s := fun p => grazingCubeFrozenSymbol z K w (ξ p)
  let q := grazingSignedCoefficient c
  let F := frozenFourierSynthesis e q s
  have hOrtho : Orthonormal ℂ e :=
    (grazingCubeWave_orthonormal a hd).comp v (grazingSignedSite_injective hn hopp)
  have hE := (error (0, 0)).norm_nonneg_bound
  have hErr (b : Axis × Axis) :
      ‖u b - F b‖ ≤ E * Real.sqrt (∑ p, ‖q p‖ ^ 2) := by
    refine (error b).synthesis e hOrtho f (fun p => (grazingCubeWave_memLp a hd (v p)).coeFn_toLp)
      q (u b - F b) ?_
    filter_upwards [Lp.coeFn_sub (u b) (F b), profile b, cubeSynthesis_ae a hd v q s b]
      with x hx hy hz
    rw [hx, Pi.sub_apply, hy, hz, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      change (q p * (s p b + grazingCubeErrorSymbol z K w (ξ p) b (low b) x)) * f p x -
        (q p * s p b) * f p x = _
      ring
  have h := lowerGram_of_fourierPerturbation e hOrtho q s u hg hE frozen hErr
  have hcard : Real.sqrt (Fintype.card (Axis × Axis)) = 3 := by
    norm_num [Axis, Fintype.card_prod, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rwa [hcard, grazingSignedCoefficient_norm_sq, Real.sqrt_div (by positivity), ← grazingSlotNorm] at h


end QG.Scalar.Laboratory.NativePilotAdmission
