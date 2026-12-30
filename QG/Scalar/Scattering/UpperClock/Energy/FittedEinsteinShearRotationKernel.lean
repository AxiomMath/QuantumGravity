import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-! The passage from the diagonal cubic identity to independent screened
legs of the polarized, radially weighted strong symbol. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering.FittedEinsteinShearRotation
open ScalarModel Boson Boson.WhiteSymbol QG.Scalar.Binding BindingSourceRotation
open private trialRawEinsteinCubic trialEinsteinStrongSymbol
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private shearShell strongWeight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

variable {A : Lorentz} (hA : A.L (1, 0) = (1, 0))

/-- Pointwise curvature input, with screening required at the three
unrotated legs used to evaluate the cubic. -/
def CubicRotation (c : Constants) : Prop :=
  ∀ (k : Shell 3), k 0 + k 1 + k 2 = 0 → (∀ i, k i ≠ 0) →
    ∀ (f : Amp), (∀ i, Screen (k i) (f (k i))) →
      cubicKernel c (transformAmp A f) (fun i => (vacancyLorentzRotation A hA).val (k i)) =
        cubicKernel c f k

private def rotateFibre (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) (a : Component) : ℂ :=
  ∑ b, spinEntry R a b * v b

private theorem raw_rotation {c : Constants} (hC : CubicRotation hA c)
    (k : Shell 3) (hs : k 0 + k 1 + k 2 = 0) (hn : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (v : Fin 3 → Fibre) (hv : ∀ i, Screen (k i) (v i)) :
    let R := (vacancyLorentzRotation A hA).val
    (∑ a, trialRawEinsteinCubic c (fun i => R (k i)) a * ∏ i, rotateFibre R (v i) (a i)) =
      ∑ a, trialRawEinsteinCubic c k a * ∏ i, v i (a i) := by
  classical
  dsimp only
  let R := (vacancyLorentzRotation A hA).val
  let f : Amp := fun q => ∑ i : Fin 3, if q = k i then v i else 0
  have hf (i : Fin 3) : f (k i) = v i := by simp [f, hi.eq_iff]
  have hnR (i : Fin 3) : (R (k i)) ≠ 0 := (map_ne_zero_iff R R.injective).2 (hn i)
  have h : ∀ i a, transformAmp A f (R (k i)) a = rotateFibre R (v i) a := by
    intro i a
    have hscr : Screen (R.symm (R (k i))) (f (R.symm (R (k i)))) := by
      simpa only [R.symm_apply_apply, hf] using hv i
    rw [transformAmp_rest A hA f (hnR i) hscr a]
    change (∑ b, spinEntry R a b * f (R.symm (R (k i))) b) = _
    simp only [R.symm_apply_apply, hf, rotateFibre]
  have he := hC k hs hn f (fun i => by rw [hf]; exact hv i)
  rw [trialRawEinsteinCubic_diagonal c _ hnR, trialRawEinsteinCubic_diagonal c _ hn] at he
  simpa only [h, hf] using he

private theorem coefficient_value (c : Constants) (k : Shell 3) (v : Fin 3 → Fibre) :
    (∑ a, trialEinsteinCubicCoefficient c k a * ∏ i, v i (a i)) =
      (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3),
        ∑ a, trialRawEinsteinCubic c (k ∘ σ) a * ∏ i, v (σ i) (a i) := by
  classical
  simp only [trialEinsteinCubicCoefficient, WhiteSymbol.average, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul, rotate]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl Component))
    (fun a : Spins 3 => trialRawEinsteinCubic c (k ∘ σ) a * ∏ i, v (σ i) (a i))]
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (_ * ·) (Equiv.prod_comp σ (fun i => v i (a i))).symm

private theorem coefficient_rotation {c : Constants} (hC : CubicRotation hA c)
    (k : Shell 3) (hs : k 0 + k 1 + k 2 = 0) (hn : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (v : Fin 3 → Fibre) (hv : ∀ i, Screen (k i) (v i)) :
    let R := (vacancyLorentzRotation A hA).val
    (∑ a, trialEinsteinCubicCoefficient c (fun i => R (k i)) a * ∏ i, rotateFibre R (v i) (a i)) =
      ∑ a, trialEinsteinCubicCoefficient c k a * ∏ i, v i (a i) := by
  dsimp only
  rw [coefficient_value, coefficient_value]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hperm : (k ∘ σ) 0 + (k ∘ σ) 1 + (k ∘ σ) 2 = 0 := by
    simpa only [Fin.sum_univ_three, Function.comp_apply] using (Equiv.sum_comp σ k).trans
      (by simpa only [Fin.sum_univ_three] using hs)
  exact raw_rotation hA hC (k ∘ σ) hperm (fun i => hn (σ i))
    (hi.comp σ.injective) (v ∘ σ) (fun i => hv (σ i))

theorem strong_symbol_rotation {c : Constants} (hC : CubicRotation hA c)
    (k : Shell 3) (hs : k 0 + k 1 + k 2 = 0) (hn : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (f : Fin 3 → Amp) (hf : ∀ i, Screen (k i) (f i (k i))) :
    let R := (vacancyLorentzRotation A hA).val
    (∑ a, trialEinsteinStrongSymbol c (fun i => R (k i)) a *
      ∏ i, transformAmp A (f i) (R (k i)) (a i)) =
      ∑ a, trialEinsteinStrongSymbol c k a * ∏ i, f i (k i) (a i) := by
  dsimp only
  let R := (vacancyLorentzRotation A hA).val
  have hnR (i : Fin 3) : R (k i) ≠ 0 := (map_ne_zero_iff R R.injective).2 (hn i)
  have hk : k ∈ shearShell := ⟨hs, hn⟩
  have hkR : (fun i => R (k i)) ∈ shearShell := by
    refine ⟨?_, hnR⟩
    change R (k 0) + R (k 1) + R (k 2) = 0
    rw [← map_add, ← map_add, hs, map_zero]
  have h (i : Fin 3) (a : Component) :
      transformAmp A (f i) (R (k i)) a = rotateFibre R (f i (k i)) a := by
    have hscr : Screen (R.symm (R (k i))) (f i (R.symm (R (k i)))) := by
      simpa only [R.symm_apply_apply] using hf i
    rw [transformAmp_rest A hA _ (hnR i) hscr]
    change (∑ b, spinEntry R a b * f i (R.symm (R (k i))) b) = _
    simp only [R.symm_apply_apply, rotateFibre]
  change (∑ a, trialEinsteinStrongSymbol c (fun i => R (k i)) a *
    ∏ i, transformAmp A (f i) (R (k i)) (a i)) = _
  simp only [trialEinsteinStrongSymbol, trialStrongShearSymbol,
    Set.indicator_of_mem hk, Set.indicator_of_mem hkR, strongWeight, R.norm_map,
    h, mul_assoc, ← Finset.mul_sum]
  rw [coefficient_rotation hA hC k hs hn hi (fun i => f i (k i)) hf]

end QG.Scalar.Scattering.FittedEinsteinShearRotation
