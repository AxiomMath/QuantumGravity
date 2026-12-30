import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationRemoval
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialForm

/-! Weighted Schur bounds through shared spectators and their spin labels. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private measurable_mixedFibreDensity from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing

private theorem appendSpins_injective (a n : ℕ) (i : Spins (2+a)) :
    Function.Injective (appendSpins a n i) := by
  intro k l h
  funext j
  have hj := congrFun h (Fin.cast (Nat.add_assoc 2 a n) (Fin.natAdd (2+a) j))
  simpa only [appendSpins, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right] using hj

private theorem fixedTotal_spin_slice_le (a n : ℕ) (u : Sector (2+(a+n))) (q : Shell (2+(a+n)))
    (i : Spins (2+a)) : (∑ k : Spins n, ‖u q (appendSpins a n i k)‖ₑ ^ (2 : ℕ)) ≤ mixedFibreDensity u q := by
  let e : Spins n ↪ Spins (2+(a+n)) := ⟨appendSpins a n i, appendSpins_injective a n i⟩
  let f (j : Spins (2+(a+n))) := ‖u q j‖ₑ ^ (2 : ℕ)
  change (∑ k : Spins n, f (e k)) ≤ ∑ j, f j
  rw [← Finset.sum_map Finset.univ e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le

/-- For one active spin entry, the two weighted row bounds apply before
Hölder on the shared momentum and spin variables. The spectator spin sum
costs only the two occupation norms. -/
theorem fixedTotalOccupationEntry_weighted_bound (M : BlockLaw) (a b n : ℕ)
    {P : Four} {E : ℝ} (hP : P.1 ≤ E) (u v : ∀ m, Sector (2+m))
    (i : Spins (2+a)) (j : Spins (2+b))
    {K L : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L)
    (hfactor : ∀ᵐ z ∂fixedTotalSpectatorMeasure a b n P,
      let p := spectatorActiveShell a n z.1
      let q := spectatorActiveShell b n z.2
      ‖M (2+a) (2+b) p q i j‖ₑ ≤ K (p,q) ^ (1/2 : ℝ) * L (p,q) ^ (1/2 : ℝ))
    {A : Shell (2+a) → ℝ≥0∞} (hA : Measurable A)
    {B : Shell (2+b) → ℝ≥0∞} (hB : Measurable B)
    (hin : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ q, K (p,q) ∂occupationFibreMeasure b Q) ≤ A p)
    (hout : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ q ∂occupationFibreMeasure b Q,
      (∫⁻ p, L (p,q) ∂occupationFibreMeasure a Q) ≤ B q)
    (hu : ∀ k, Measurable (fun p => u (a+n) p k))
    (hv : ∀ k, Measurable (fun q => v (b+n) q k)) :
    let U := ∫⁻ p, A (spectatorActiveShell a n p) * mixedFibreDensity (u (a+n)) p ∂occupationFibreMeasure (a+n) P
    let V := ∫⁻ q, B (spectatorActiveShell b n q) * mixedFibreDensity (v (b+n)) q ∂occupationFibreMeasure (b+n) P
    (∫⁻ z, ‖fixedTotalEntry M a b n u v i j z‖ₑ ∂fixedTotalSpectatorMeasure a b n P) ≤
      U ^ (1/2 : ℝ) * V ^ (1/2 : ℝ) := by
  intro U V
  let Z := SpectatorShells a b n
  let μ := fixedTotalSpectatorMeasure a b n P
  let ρ := μ.prod (Measure.count : Measure (Spins n))
  let p (z : Z) := spectatorActiveShell a n z.1
  let q (z : Z) := spectatorActiveShell b n z.2
  let f (z : Z × Spins n) := K (p z.1,q z.1) ^ (1/2 : ℝ) * ‖u (a+n) z.1.1 (appendSpins a n i z.2)‖ₑ
  let g (z : Z × Spins n) := L (p z.1,q z.1) ^ (1/2 : ℝ) * ‖v (b+n) z.1.2 (appendSpins b n j z.2)‖ₑ
  have hp := (measurable_spectatorActiveShell a n).comp (measurable_fst : Measurable (Prod.fst : Z → _))
  have hq := (measurable_spectatorActiveShell b n).comp (measurable_snd : Measurable (Prod.snd : Z → _))
  have hk : Measurable (fun z : Z => K (p z,q z)) := hK.comp (hp.prodMk hq)
  have hl : Measurable (fun z : Z => L (p z,q z)) := hL.comp (hp.prodMk hq)
  have hf : Measurable f := measurable_from_prod_countable_left fun k =>
    (hk.pow_const (1/2 : ℝ)).mul ((hu (appendSpins a n i k)).comp measurable_fst).enorm
  have hg : Measurable g := measurable_from_prod_countable_left fun k =>
    (hl.pow_const (1/2 : ℝ)).mul ((hv (appendSpins b n j k)).comp measurable_snd).enorm
  have hcount {l : Z × Spins n → ℝ≥0∞} (hl : Measurable l) :
      (∫⁻ x, l x ∂ρ) = ∫⁻ z, ∑ k, l (z,k) ∂μ := by
    rw [lintegral_prod l hl.aemeasurable]
    simp only [lintegral_count, tsum_fintype]
    rfl
  have hsqrt_sq (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hf2 : (∫⁻ z, f z ^ (2 : ℕ) ∂ρ) ≤ U := by
    rw [hcount (hf.pow_const 2)]
    have hF := measurable_mixedFibreDensity hu
    calc
      _ ≤ ∫⁻ z, K (p z,q z) * mixedFibreDensity (u (a+n)) z.1 ∂μ := by
        apply lintegral_mono
        intro z
        simp only [f, mul_pow, hsqrt_sq, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (fixedTotal_spin_slice_le a n (u (a+n)) z.1 i) (by positivity)
      _ = _ := lintegral_fixedTotalSpectatorMeasure a b n P (hk.mul (hF.comp measurable_fst))
      _ ≤ _ := fixedTotalSpectatorIntegral_incoming_le a b n hP hK hA hin hF
      _ = U := (lintegral_occupationFibreMeasure _ _ ((hA.comp (measurable_spectatorActiveShell a n)).mul hF)).symm
  have hg2 : (∫⁻ z, g z ^ (2 : ℕ) ∂ρ) ≤ V := by
    rw [hcount (hg.pow_const 2)]
    have hF := measurable_mixedFibreDensity hv
    calc
      _ ≤ ∫⁻ z, L (p z,q z) * mixedFibreDensity (v (b+n)) z.2 ∂μ := by
        apply lintegral_mono
        intro z
        simp only [g, mul_pow, hsqrt_sq, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (fixedTotal_spin_slice_le b n (v (b+n)) z.2 j) (by positivity)
      _ = _ := lintegral_fixedTotalSpectatorMeasure a b n P (hl.mul (hF.comp measurable_snd))
      _ ≤ _ := fixedTotalSpectatorIntegral_outgoing_le a b n hP hL hB hout hF
      _ = V := (lintegral_occupationFibreMeasure _ _ ((hB.comp (measurable_spectatorActiveShell b n)).mul hF)).symm
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ h2 hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two] at hHolder
  calc
    _ ≤ ∫⁻ z, ∑ k, f (z,k) * g (z,k) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfactor] with z hz
      unfold fixedTotalEntry
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [enorm_mul, enorm_mul, RCLike.enorm_conj]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        hz (by positivity)) (by positivity)).trans_eq ?_
      dsimp only [f, g, Prod.fst, Prod.snd]
      ac_rfl
    _ = ∫⁻ x, f x * g x ∂ρ := (hcount (hf.mul hg)).symm
    _ ≤ _ := hHolder
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hf2 (by norm_num)) (ENNReal.rpow_le_rpow hg2 (by norm_num))

end QG.Scalar.Scattering
