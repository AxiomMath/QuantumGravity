import QG.Scalar.Scattering.Collision.Mixed.MixedRemovalNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Fixed-total Wick pairing of a trial mixed-profile difference. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- The squared wave density on the full labelled occupation, with all spin
labels summed before averaging over the momentum removal slots. -/
def mixedFibreDensity {m : ℕ} (u : Sector m) (q : Shell m) : ℝ≥0∞ :=
  ∑ a : Spins m, ‖u q a‖ₑ ^ (2 : ℕ)

private theorem measurable_mixedFibreDensity {m : ℕ} {u : Sector m}
    (hu : ∀ a, Measurable (fun q => u q a)) : Measurable (mixedFibreDensity u) :=
  Finset.measurable_sum _ fun a _ => (hu a).enorm.pow_const 2

private theorem mixedFibreDensity_perm {m : ℕ} {u : Sector m}
    (hu : ∀ (σ : Equiv.Perm (Fin m)) q a, u (q ∘ σ) (a ∘ σ) = u q a)
    (σ : Equiv.Perm (Fin m)) (q : Shell m) : mixedFibreDensity u (q ∘ σ) = mixedFibreDensity u q := by
  unfold mixedFibreDensity
  let e : Spins m ≃ Spins m := ⟨fun a => a ∘ σ, fun a => a ∘ σ.symm,
    fun a => by ext i; simp, fun a => by ext i; simp⟩
  exact (Fintype.sum_equiv e _ _ fun a => congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ))
    (hu σ q a).symm).symm

private theorem spin_slice_le {n : ℕ} (u : Sector (2+n)) (q : Shell (2+n)) (a : Spins 2) :
    (∑ k : Spins n, ‖u q (Fin.append a k)‖ₑ ^ (2 : ℕ)) ≤ mixedFibreDensity u q := by
  let f (b : Spins 2 × Spins n) := ‖u q ((Fin.appendEquiv (α := Component) 2 n) b)‖ₑ ^ (2 : ℕ)
  have h : (∑ b, f b) = mixedFibreDensity u q :=
    (Fin.appendEquiv (α := Component) 2 n).sum_comp (fun j => ‖u q j‖ₑ ^ (2 : ℕ))
  rw [← h, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i => ∑ k : Spins n, f (i,k))
    (fun _ _ => by positivity) (Finset.mem_univ a)

/-- The Wick factor of the fixed `2 → 2` term, in terms of the same ordered
injections used to average the quadratic density. -/
theorem pair_wick_factor (n : ℕ) :
    Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
        (n.factorial * Real.sqrt ((Nat.factorial 2) * (Nat.factorial 2) : ℝ)) =
      (Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ) / 2 := by
  rw [← _root_.sq, Real.sqrt_sq (by positivity), ← _root_.sq, Real.sqrt_sq (by positivity)]
  have hcard : (Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ) = ((2+n).factorial : ℝ) / n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, eq_div_iff (by positivity), mul_comm]
    exact_mod_cast (show n.factorial * (2+n).descFactorial 2 = (2+n).factorial from by
      simpa only [Nat.add_sub_cancel_left] using Nat.factorial_mul_descFactorial (Nat.le_add_right 2 n))
  rw [hcard, Nat.factorial_two]
  ring

/-- At fixed total, integrate one incoming and one outgoing spin entry, with
all unchanged spectator spin labels. The bound is uniform in the spectator
count and the total boost. The inputs are invariant wave representatives. -/
theorem trialPairCorrection_fixedTotal_spin_bound (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {n : ℕ} {P : Four}, P ∈ futureCone →
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ → ∀ {D T : ℝ}, 0 ≤ D →
      c.G * invariantMass P ^ 2 / c.hbar ≤ T →
      (∀ s ∈ Ioc (0 : ℝ) T, |β s - γ s| ≤ D * s ^ (3/2 : ℝ)) →
      ∀ (u v : Sector (2+n)),
      (∀ a, Measurable (fun q => u q a)) → (∀ a, Measurable (fun q => v q a)) →
      (∀ (σ : Equiv.Perm (Fin (2+n))) q a, u (q ∘ σ) (a ∘ σ) = u q a) →
      (∀ (σ : Equiv.Perm (Fin (2+n))) q a, v (q ∘ σ) (a ∘ σ) = v q a) →
      ∀ i j : Spins 2,
      let μ := pairSpectatorFibreMeasure n P
      let ν := occupationFibreMeasure n P
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := ENNReal.ofReal K * phaseTwo univ * ENNReal.ofReal (D * t ^ (5/2 : ℝ))
      ENNReal.ofReal ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ) / 2) *
        (∫⁻ z, ∑ k : Spins n, ‖conj (v z.2 (Fin.append j k)) *
          trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j *
          u z.1 (Fin.append i k)‖ₑ ∂μ) ≤
        (C * ∫⁻ q, mixedFibreDensity u q ∂ν) ^ (1/2 : ℝ) *
          (C * ∫⁻ q, mixedFibreDensity v q ∂ν) ^ (1/2 : ℝ) := by
  classical
  obtain ⟨K, hK, hmargin⟩ := trialPairCorrection_spectator_weighted_marginals A c
  refine ⟨K, hK, ?_⟩
  intro n P hP β γ hβ hγ D T hD hT hprofile u v hu hv husym hvsym i j μ ν t C
  let Z := Shell (2+n) × Shell (2+n)
  let a := ENNReal.ofReal ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ) / 2)
  let M (z : Z) := trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j
  let ρ := μ.prod (Measure.count : Measure (Spins n))
  let w (z : Z) := ENNReal.ofReal (Real.sqrt ‖M z‖)
  let f (z : Z × Spins n) := w z.1 * ‖u z.1.1 (Fin.append i z.2)‖ₑ
  let g (z : Z × Spins n) := w z.1 * ‖v z.1.2 (Fin.append j z.2)‖ₑ
  have hw : Measurable w :=
    (measurable_trialPairCorrection_spectator A c (hβ.sub hγ) n i j).norm.sqrt.ennreal_ofReal
  have hf : Measurable f := measurable_from_prod_countable_left fun k =>
    hw.mul (((hu (Fin.append i k)).comp measurable_fst).enorm)
  have hg : Measurable g := measurable_from_prod_countable_left fun k =>
    hw.mul (((hv (Fin.append j k)).comp measurable_snd).enorm)
  have hw2 (z : Z) : w z ^ (2 : ℕ) = ‖M z‖ₑ := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ofReal_norm]
  have hprod (z : Z) (k : Spins n) :
      ‖conj (v z.2 (Fin.append j k)) * M z * u z.1 (Fin.append i k)‖ₑ = f (z,k) * g (z,k) := by
    rw [enorm_mul, enorm_mul, RCLike.enorm_conj, ← hw2]
    dsimp only [f, g, Prod.fst, Prod.snd]
    ring
  have hcount {l : Z × Spins n → ℝ≥0∞} (hl : Measurable l) :
      (∫⁻ x, l x ∂ρ) = ∫⁻ z, ∑ k, l (z,k) ∂μ := by
    rw [lintegral_prod l hl.aemeasurable]
    simp only [lintegral_count, tsum_fintype]
    rfl
  have hF := measurable_mixedFibreDensity hu
  have hG := measurable_mixedFibreDensity hv
  have hleft := (hmargin β γ hβ hγ n P i j hF).1
  have hright := (hmargin β γ hβ hγ n P i j hG).2
  have hbudget {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F)
      (hsym : ∀ (σ : Equiv.Perm (Fin (2+n))) q, F (q ∘ σ) = F q) :
      a * (ENNReal.ofReal K * phaseTwo univ *
        (∫⁻ q, ENNReal.ofReal (profileCost c β γ (firstPairEmbedding n) q) * F q ∂ν)) ≤
        C * ∫⁻ q, F q ∂ν := by
    calc
      _ = ENNReal.ofReal K * phaseTwo univ * (a *
          (∫⁻ q, ENNReal.ofReal (profileCost c β γ (firstPairEmbedding n) q) * F q ∂ν)) := by ac_rfl
      _ ≤ (ENNReal.ofReal K * phaseTwo univ) *
          (ENNReal.ofReal (D * t ^ (5/2 : ℝ)) * ∫⁻ q, F q ∂ν) :=
        mul_le_mul_of_nonneg_left (weighted_fibre_removal_le c hP β γ hβ hγ hD hT hprofile hF hsym) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hf2 : a * (∫⁻ z, f z ^ (2 : ℕ) ∂ρ) ≤ C * ∫⁻ q, mixedFibreDensity u q ∂ν := by
    rw [hcount (hf.pow_const 2)]
    calc
      _ ≤ a * (∫⁻ z, ‖M z‖ₑ * mixedFibreDensity u z.1 ∂μ) := by
        gcongr with z
        simp only [f, mul_pow, hw2, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (spin_slice_le u z.1 i) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hleft (by positivity)).trans (hbudget hF (mixedFibreDensity_perm husym))
  have hg2 : a * (∫⁻ z, g z ^ (2 : ℕ) ∂ρ) ≤ C * ∫⁻ q, mixedFibreDensity v q ∂ν := by
    rw [hcount (hg.pow_const 2)]
    calc
      _ ≤ a * (∫⁻ z, ‖M z‖ₑ * mixedFibreDensity v z.2 ∂μ) := by
        gcongr with z
        simp only [g, mul_pow, hw2, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (spin_slice_le v z.2 j) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hright (by positivity)).trans (hbudget hG (mixedFibreDensity_perm hvsym))
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ h2 hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two] at hHolder
  change a * _ ≤ _
  simp_rw [show ∀ (z : Z) k, ‖conj (v z.2 (Fin.append j k)) *
    trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j *
    u z.1 (Fin.append i k)‖ₑ = f (z,k) * g (z,k) from hprod]
  have he := hcount (hf.mul hg)
  change (∫⁻ x, (f * g) x ∂ρ) = ∫⁻ z, ∑ k, f (z,k) * g (z,k) ∂μ at he
  rw [← he]
  refine (mul_le_mul_of_nonneg_left hHolder (by positivity)).trans ?_
  have ha : a ^ (1/2 : ℝ) * a ^ (1/2 : ℝ) = a := by
    rw [← ENNReal.rpow_add_of_nonneg (1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  calc
    _ = (a * ∫⁻ z, f z ^ (2 : ℕ) ∂ρ) ^ (1/2 : ℝ) *
        (a * ∫⁻ z, g z ^ (2 : ℕ) ∂ρ) ^ (1/2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      conv_lhs => rw [← ha]
      ac_rfl
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hf2 (by norm_num))
      (ENNReal.rpow_le_rpow hg2 (by norm_num))

/-- The complete quartic variation on a single fixed-total occupation. The normalization is
the same factorial ratio used by `lifted`. -/
def trialPairFibreForm (A : CollisionData) (c : Constants) (β γ : ℝ → ℝ)
    {n : ℕ} (P : Four) (u v : Sector (2+n)) : ℂ :=
  (Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
    (n.factorial * Real.sqrt ((Nat.factorial 2) * (Nat.factorial 2) : ℝ)) : ℝ) *
    ∑ i : Spins 2, ∑ j : Spins 2, ∫ z, ∑ k : Spins n,
      conj (v z.2 (Fin.append j k)) *
        trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j *
        u z.1 (Fin.append i k) ∂pairSpectatorFibreMeasure n P

/-- Full spin sum on every fixed-total occupation. The constant depends on
the collision data and physical constants and is independent of `n` and `P`. -/
theorem trialPairFibreForm_bound (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {n : ℕ} {P : Four}, P ∈ futureCone →
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ → ∀ {D T : ℝ}, 0 ≤ D →
      c.G * invariantMass P ^ 2 / c.hbar ≤ T →
      (∀ s ∈ Ioc (0 : ℝ) T, |β s - γ s| ≤ D * s ^ (3/2 : ℝ)) →
      ∀ (u v : Sector (2+n)),
      (∀ a, Measurable (fun q => u q a)) → (∀ a, Measurable (fun q => v q a)) →
      (∀ (σ : Equiv.Perm (Fin (2+n))) q a, u (q ∘ σ) (a ∘ σ) = u q a) →
      (∀ (σ : Equiv.Perm (Fin (2+n))) q a, v (q ∘ σ) (a ∘ σ) = v q a) →
      let ν := occupationFibreMeasure n P
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := ENNReal.ofReal (K * (D * t ^ (5/2 : ℝ)))
      ‖trialPairFibreForm A c β γ P u v‖ₑ ≤
        C * (∫⁻ q, mixedFibreDensity u q ∂ν) ^ (1/2 : ℝ) *
          (∫⁻ q, mixedFibreDensity v q ∂ν) ^ (1/2 : ℝ) := by
  obtain ⟨K, hK, h⟩ := trialPairCorrection_fixedTotal_spin_bound A c
  have hphase : phaseTwo univ ≠ ⊤ := by
    let : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact measure_ne_top _ _
  let d := Fintype.card (Spins 2)
  refine ⟨(d : ℝ)^2 * K * (phaseTwo univ).toReal, by positivity, ?_⟩
  intro n P hP β γ hβ hγ D T hD hT hprofile u v hu hv husym hvsym ν t C
  let a := ENNReal.ofReal ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ) / 2)
  let μ := pairSpectatorFibreMeasure n P
  let W := ENNReal.ofReal K * phaseTwo univ * ENNReal.ofReal (D * t ^ (5/2 : ℝ))
  let U := ∫⁻ q, mixedFibreDensity u q ∂ν
  let V := ∫⁻ q, mixedFibreDensity v q ∂ν
  let f (i j : Spins 2) (z : Shell (2+n) × Shell (2+n)) (k : Spins n) :=
    conj (v z.2 (Fin.append j k)) *
      trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j *
      u z.1 (Fin.append i k)
  have hentry (i j : Spins 2) :
      a * ‖∫ z, ∑ k, f i j z k ∂μ‖ₑ ≤ (W * U) ^ (1/2 : ℝ) * (W * V) ^ (1/2 : ℝ) := by
    calc
      _ ≤ a * (∫⁻ z, ∑ k, ‖f i j z k‖ₑ ∂μ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
        exact enorm_sum_le _ _
      _ ≤ _ := h hP β γ hβ hγ hD hT hprofile u v hu hv husym hvsym i j
  have hC : (d : ℝ≥0∞)^2 * W = C := by
    dsimp only [C, W]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ)^2 * K * (phaseTwo univ).toReal),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ)^2 * K),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ)^2),
      ENNReal.ofReal_toReal hphase, ENNReal.ofReal_pow (by positivity : 0 ≤ (d : ℝ)), ENNReal.ofReal_natCast]
    ac_rfl
  have hsum : W ^ (1/2 : ℝ) * W ^ (1/2 : ℝ) = W := by
    rw [← ENNReal.rpow_add_of_nonneg (1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  unfold trialPairFibreForm
  rw [pair_wick_factor, enorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  change a * ‖∑ i, ∑ j, ∫ z, ∑ k, f i j z k ∂μ‖ₑ ≤ C * U ^ (1/2 : ℝ) * V ^ (1/2 : ℝ)
  calc
    _ ≤ ∑ i : Spins 2, ∑ j : Spins 2, a * ‖∫ z, ∑ k, f i j z k ∂μ‖ₑ := by
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (enorm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => enorm_sum_le _ _
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 2, (W * U) ^ (1/2 : ℝ) * (W * V) ^ (1/2 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (d : ℝ≥0∞) * ((d : ℝ≥0∞) * ((W * U) ^ (1/2 : ℝ) * (W * V) ^ (1/2 : ℝ))) = _
      rw [ENNReal.mul_rpow_of_nonneg W U (by norm_num),
        ENNReal.mul_rpow_of_nonneg W V (by norm_num), ← hC]
      calc
        _ = ((d : ℝ≥0∞)^2 * (W ^ (1/2 : ℝ) * W ^ (1/2 : ℝ))) * U ^ (1/2 : ℝ) * V ^ (1/2 : ℝ) := by
          rw [pow_two]
          ac_rfl
        _ = _ := by rw [hsum]

end QG.Scalar.Scattering
