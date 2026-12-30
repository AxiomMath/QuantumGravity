import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane

/-! Homogeneity of the symmetric white Einstein shear coefficient, with the
cutoff retained at the dilated momenta. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private cubicKernel_eq_symbol shellSymbol radiusProduct tensorSymbol matterSymbol
  matterSymbol_apply matterCoefficient symbolPrefactor from QG.Boson.Symbol
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private relabel from QG.Boson.WhiteSymbol.Symmetry
open private cutoff_weight_permute from QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear
open private normalizedLeg_scale from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane

private theorem fastShear_shell_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    (k : Shell 3) (v : Fin 3 → Fibre) :
    (s : ℂ) ^ 2 * shellSymbol c (s • k) v = shellSymbol c k v := by
  have hR : momentumRadius (s • k) = s * momentumRadius k := by
    simp only [momentumRadius, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le,
      Finset.mul_sum]
  have hP : radiusProduct (s • k) = s ^ 3 * radiusProduct k := by
    simp only [radiusProduct, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hT : tensorSymbol (s • k) v = tensorSymbol k v := by
    simp only [tensorSymbol, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      hR, Pi.smul_apply, normalizedLeg_scale hs]
  have hpos (j : Fin 3) (d : Axis) :
      (s • k) j d / momentumRadius (s • k) = k j d / momentumRadius k := by
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hR, mul_div_mul_left _ _ hs.ne']
  have hM : matterSymbol (s • k) v = matterSymbol k v := by
    simp only [matterSymbol_apply, matterCoefficient, hpos]
  have hratio : s ^ 2 * (momentumRadius (s • k) / radiusProduct (s • k)) =
      momentumRadius k / radiusProduct k := by
    rw [hR, hP]
    calc
      _ = (s ^ 3 * momentumRadius k) / (s ^ 3 * radiusProduct k) := by ring
      _ = _ := mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')
  have hratioC := congrArg (fun t : ℝ => (t : ℂ)) hratio
  push_cast at hratioC
  simp only [shellSymbol, smul_apply, _root_.add_apply, smul_eq_mul, hT, hM, Complex.ofReal_div]
  rw [← mul_assoc, mul_left_comm ((s : ℂ) ^ 2), hratioC]

private theorem fastShear_rotate_diagonal (T : Shell 3 → Spins 3 → ℂ)
    (σ : Equiv.Perm (Fin 3)) (k : Shell 3) (f : Amp) :
    (∑ a : Spins 3, WhiteSymbol.rotate T σ k a * ∏ j, f (k j) (a j)) =
      ∑ a : Spins 3, T (k ∘ σ) a * ∏ j, f ((k ∘ σ) j) (a j) := by
  rw [← Equiv.sum_comp (relabel σ) (fun a => T (k ∘ σ) a * ∏ j, f ((k ∘ σ) j) (a j))]
  exact Finset.sum_congr rfl fun a _ => congrArg (T (k ∘ σ) (a ∘ σ) * ·)
    (Equiv.prod_comp σ (fun j => f (k j) (a j))).symm

private theorem fastShear_coefficient_diagonal (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (f : Amp) :
    (∑ a : Spins 3, trialEinsteinCubicCoefficient c k a * ∏ j, f (k j) (a j)) =
      (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), cubicKernel c f (k ∘ σ) := by
  simp only [trialEinsteinCubicCoefficient, WhiteSymbol.average, mul_assoc, Finset.sum_mul,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun σ _ =>
    (fastShear_rotate_diagonal _ σ k f).trans
      (trialRawEinsteinCubic_diagonal c (k ∘ σ) (fun j => hk (σ j)) f).symm

/-- At coinciding momenta, polarization recovers a sum over the permutations
that fix the momentum tuple. An invariant coefficient is constant on this sum. -/
private theorem fastShear_diagonal_extract (k : Shell 3) (a : Spins 3) (D : Spins 3 → ℂ)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), k ∘ σ = k → D (a ∘ σ) = D a)
    (hdiag : ∀ f : Amp, (∑ b : Spins 3, D b * ∏ j, f (k j) (b j)) = 0) :
    D a = 0 := by
  let E := Fin 3 → Fibre
  let L : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ :=
    ∑ b : Spins 3, D b • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compContinuousLinearMap
      (fun j => (ContinuousLinearMap.proj (φ := fun _ : Component => ℂ) (b j)).comp
        (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => Fibre) j))
  have hL (w : Fin 3 → E) : L w = ∑ b : Spins 3, D b * ∏ j, w j j (b j) := by
    simp only [L, _root_.sum_apply, smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  let v (i : Fin 3) : E := fun j => if k i = k j then symbolUnit (a i) else 0
  have hsubsets (S : Finset (Fin 3)) : L (fun _ => ∑ i ∈ S, v i) = 0 := by
    have heval (j : Fin 3) : (∑ i ∈ S, v i) j =
        ∑ i ∈ S, if k i = k j then symbolUnit (a i) else 0 :=
      Finset.sum_apply j S v
    rw [hL]
    simp_rw [heval]
    exact hdiag (fun p => ∑ i ∈ S, if k i = p then symbolUnit (a i) else 0)
  have hsum : (∑ σ : Equiv.Perm (Fin 3), L (v ∘ σ)) = 0 := by
    rw [← symmetrizedTrilinear_apply, ← cube_alternating]
    simp only [hsubsets, mul_zero, Finset.sum_const_zero]
  have hprod (b b' : Spins 3) :
      (∏ j, symbolUnit (b' j) (b j)) = if b = b' then 1 else 0 := by
    by_cases hb : b = b'
    · subst b
      simp [symbolUnit]
    · obtain ⟨j, hj⟩ := not_forall.mp (fun h => hb (funext h))
      rw [ite_eq_right hb]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [symbolUnit, hj])
  have hrotate (σ : Equiv.Perm (Fin 3)) : L (v ∘ σ) = if k ∘ σ = k then D a else 0 := by
    by_cases hσ : k ∘ σ = k
    · have he (j : Fin 3) : k (σ j) = k j := congrFun hσ j
      rw [ite_eq_left hσ, ← hperm σ hσ, hL]
      simp only [Function.comp_apply, v, he, ite_true]
      change (∑ b : Spins 3, D b * ∏ j, symbolUnit ((a ∘ σ) j) (b j)) = D (a ∘ σ)
      simp [hprod, mul_ite, Function.comp_def]
    · obtain ⟨j, hj⟩ := not_forall.mp (fun h => hσ (funext h))
      change k (σ j) ≠ k j at hj
      rw [ite_eq_right hσ, hL]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hj' : (v ∘ σ) j j (b j) = 0 := by
        simp only [Function.comp_apply, v, ite_eq_right hj, Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj', mul_zero]
  simp_rw [hrotate] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : 0 < (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => k ∘ σ = k)).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hcard.ne')

private theorem fastShear_coefficient_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    (k : Shell 3) (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    (s : ℂ) ^ 2 * trialEinsteinCubicCoefficient c (s • k) a =
      trialEinsteinCubicCoefficient c k a := by
  let D (b : Spins 3) := (s : ℂ) ^ 2 * trialEinsteinCubicCoefficient c (s • k) b -
    trialEinsteinCubicCoefficient c k b
  apply sub_eq_zero.mp (show D a = 0 from ?_)
  apply fastShear_diagonal_extract k a D
  · intro σ hσ
    have hσ' : (s • k) ∘ σ = s • k := congrArg (s • ·) hσ
    have h₁ := WhiteSymbol.average_invariant (trialRawEinsteinCubic c) (s • k) a σ
    have h₂ := WhiteSymbol.average_invariant (trialRawEinsteinCubic c) k a σ
    rw [hσ'] at h₁
    rw [hσ] at h₂
    simp only [D, trialEinsteinCubicCoefficient, h₁, h₂]
  · intro f
    let F : Amp := fun p => f (s⁻¹ • p)
    have hF (j : Fin 3) : F ((s • k) j) = f (k j) := by
      simp only [F, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hn (j : Fin 3) : (s • k) j ≠ 0 := smul_ne_zero hs.ne' (hk j)
    have hd := fastShear_coefficient_diagonal c (s • k) hn F
    simp only [hF] at hd
    have hkernel (σ : Equiv.Perm (Fin 3)) :
        (s : ℂ) ^ 2 * cubicKernel c F ((s • k) ∘ σ) = cubicKernel c f (k ∘ σ) := by
      rw [cubicKernel_eq_symbol c ((s • k) ∘ σ) F (fun j => hn (σ j)),
        cubicKernel_eq_symbol c (k ∘ σ) f (fun j => hk (σ j))]
      simp only [Function.comp_apply, hF]
      rw [show (s • k) ∘ σ = s • (k ∘ σ) by funext j; rfl]
      exact fastShear_shell_scale c hs (k ∘ σ) (fun j => f (k (σ j)))
    simp only [D, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hd, fastShear_coefficient_diagonal c k hk f, mul_left_comm ((s : ℂ) ^ 2), Finset.mul_sum]
    simp only [hkernel, sub_self]

/-- The symmetric white Einstein coefficient with its cutoff weight removed. -/
def fastShear_uncut (c : Constants) (k : Shell 3) (a : Spins 3) : ℂ :=
  (legScale c k : ℂ) * trialEinsteinCubicCoefficient c k a

private theorem fastShear_white_average (c : Constants) (cut : ShearCut)
    (k : Shell 3) (a : Spins 3) :
    WhiteSymbol.average (WhiteSymbol.scaledSymbol c cut (trialRawEinsteinCubic c)) k a =
      (cut.weight k : ℂ) * fastShear_uncut c k a := by
  have hleg (σ : Equiv.Perm (Fin 3)) : legScale c (k ∘ σ) = legScale c k :=
    Equiv.prod_comp σ (fun j => Real.sqrt (c.hbar * ‖k j‖ / 2))
  simp only [WhiteSymbol.average, WhiteSymbol.rotate, WhiteSymbol.scaledSymbol, fastShear_uncut,
    trialEinsteinCubicCoefficient, cutoff_weight_permute, hleg, Complex.ofReal_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

private theorem fastShear_legScale (c : Constants) {s : ℝ} (hs : 0 < s) (k : Shell 3) :
    (Real.sqrt s : ℂ) * (legScale c (s • k) : ℂ) =
      (legScale c k : ℂ) * (s : ℂ) ^ 2 := by
  have hleg (j : Fin 3) :
      Real.sqrt (c.hbar * ‖(s • k) j‖ / 2) =
        Real.sqrt s * Real.sqrt (c.hbar * ‖k j‖ / 2) := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    rw [show c.hbar * (s * ‖k j‖) / 2 = s * (c.hbar * ‖k j‖ / 2) by ring, Real.sqrt_mul hs.le]
  have hP : legScale c (s • k) = Real.sqrt s ^ 3 * legScale c k := by
    simp only [legScale, hleg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hroot : Real.sqrt s * Real.sqrt s ^ 3 = s ^ 2 := by
    calc
      _ = (Real.sqrt s ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hs.le]
  rw [hP]
  exact_mod_cast (by rw [← mul_assoc, hroot, mul_comm] :
    Real.sqrt s * (Real.sqrt s ^ 3 * legScale c k) = legScale c k * s ^ 2)

/-- The homogeneous part of the white shear has degree minus one half, and the
cutoff retains its original evaluation on the positively dilated shell. -/
theorem fastShear_scale (c : Constants) (cut : ShearCut) {s : ℝ} (hs : 0 < s)
    (k : Shell 3) (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    (Real.sqrt s : ℂ) *
      WhiteSymbol.average (WhiteSymbol.scaledSymbol c cut (trialRawEinsteinCubic c)) (s • k) a =
      (cut.weight (s • k) : ℂ) * fastShear_uncut c k a := by
  rw [fastShear_white_average]
  simp only [fastShear_uncut]
  calc
    _ = (cut.weight (s • k) : ℂ) *
        ((legScale c k : ℂ) * ((s : ℂ) ^ 2 * trialEinsteinCubicCoefficient c (s • k) a)) := by
      rw [← mul_assoc (legScale c k : ℂ), ← fastShear_legScale c hs]
      ring
    _ = _ := by rw [fastShear_coefficient_scale c hs k hk]

end QG.Scalar.Scattering
