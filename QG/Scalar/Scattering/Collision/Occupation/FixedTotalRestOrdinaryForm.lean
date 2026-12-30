import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalDominatedSchur

/-! Strong ordinary coefficient limits from the rest mass-balanced envelope. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

private theorem enorm_sq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ‖((Real.sqrt x : ℝ) : ℂ)‖ₑ ^ (2 : ℕ) = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx]

private theorem enorm_sq_ofReal_sqrt_inv {x : ℝ} (hx : 0 ≤ x) :
    ‖(((Real.sqrt x)⁻¹ : ℝ) : ℂ)‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (x⁻¹) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hx]

/-- Uniform outgoing form convergence of each balanced physical ordinary
coefficient, on a local lab-energy band. -/
theorem exists_fixedTotalOrdinaryCoeff_formError {I : Type*} {f : Filter I} [f.IsCountablyGenerated]
    (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n : ℕ)
    (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) {B D : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ p q, total p = total q → (total p).1 ≤ D →
      ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p) ^ (a+b) ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (hQD : Q.1 < D) (u : RestSector (a+n)) :
    ∃ e : I → ℝ, Tendsto e f (𝓝 0) ∧ ∀ᶠ x in f, 0 ≤ e x ∧ ∀ v : RestSector (b+n),
      ‖∫ z, conj (fixedTotalOccupationWave v z.2 r) *
        (fixedTotalOrdinaryCoeff A c S a b n i j k l r (P x) z -
          fixedTotalOrdinaryCoeff A c S a b n i j k l r Q z) *
        fixedTotalOccupationWave u z.1 l ∂μ[a,b,n]‖ ≤ e x * ‖v‖ := by
  let ξ (z : SpectatorShells a b n) :=
    (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2)
  let σ (z : SpectatorShells a b n) := ordinaryMassBalance a b (ξ z)
  let W (z : SpectatorShells a b n) := Real.sqrt (σ z)
  let E := 2 * (B * Real.sqrt (D^(2+a)) * Real.sqrt (D^(2+b)))
  let J := fixedTotalOrdinaryEnvelope a b E
  let H (z : SpectatorShells a b n) := ENNReal.ofReal (J (ξ z))
  let K (x : I) (z : SpectatorShells a b n) :=
    fixedTotalOrdinaryCoeff A c S a b n i j k l r (P x) z -
    fixedTotalOrdinaryCoeff A c S a b n i j k l r Q z
  let U (z : SpectatorShells a b n) := (W z : ℂ) * fixedTotalOccupationWave u z.1 l
  let V (v : RestSector (b+n)) (z : SpectatorShells a b n) :=
    ((W z)⁻¹ : ℝ) * fixedTotalOccupationWave v z.2 r
  have hE : 0 ≤ E := mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hJ (z) : 0 ≤ J z := div_nonneg hE (pow_nonneg (Real.sqrt_nonneg _) _)
  have hξ : Measurable ξ :=
    ((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell b n).comp measurable_snd)
  have hσ (z) : 0 < σ z := positive_ordinaryMassBalance a b (ξ z)
  have hW : Measurable W := ((measurable_ordinaryMassBalance a b).comp hξ).sqrt
  have hU : Measurable U :=
    (Complex.continuous_ofReal.measurable.comp hW).mul
      ((measurable_fixedTotalOccupationWave u l).comp measurable_fst)
  have hV (v : RestSector (b+n)) : Measurable (V v) :=
    (Complex.continuous_ofReal.measurable.comp hW.inv).mul
      ((measurable_fixedTotalOccupationWave v r).comp measurable_snd)
  have hm (x) : Measurable (K x) :=
    (measurable_fixedTotalOrdinaryCoeff A c S a b n i j k l r (hP x)).sub
      (measurable_fixedTotalOrdinaryCoeff A c S a b n i j k l r hQ)
  have hPt : ∀ᶠ x in f, (P x).1 ≤ D :=
    (((continuous_fst.tendsto Q).comp hPQ).eventually (Iio_mem_nhds hQD)).mono fun _ h => h.le
  have hb : ∀ᶠ x in f, ∀ᵐ z ∂μ[a,b,n], ‖K x z‖ₑ ≤ H z := by
    filter_upwards [hPt] with x hx
    filter_upwards [ae_fixedTotalOrdinaryCoeff_bound A c S a b n i j k l r hB hpoint] with z hz
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine (norm_sub_le _ _).trans ((add_le_add (hz _ (hP x) hx) (hz _ hQ hQD.le)).trans_eq ?_)
    unfold J fixedTotalOrdinaryEnvelope E
    rw [← add_div, ← two_mul]
  have hlim : ∀ᵐ z ∂μ[a,b,n], Tendsto (fun x => K x z) f (𝓝 0) := by
    filter_upwards [ae_continuousAt_fixedTotalOrdinaryCoeff A c S a b n i j k l r] with z hz
    have hconst : Tendsto (fun _ : I => fixedTotalOrdinaryCoeff A c S a b n i j k l r Q z) f
        (𝓝 (fixedTotalOrdinaryCoeff A c S a b n i j k l r Q z)) := tendsto_const_nhds
    simpa only [K, Function.comp_apply, sub_self] using ((hz Q hQ).tendsto.comp hPQ).sub hconst
  have hUbound :
      (∫⁻ z, H z * ‖U z‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≤
        (ENNReal.ofReal E * occupationRestMeasure b univ) * ENNReal.ofReal (‖u‖ ^ 2) := by
    refine le_trans ?_ (fixedTotalRestOrdinaryEnvelope_moments a b n hE u
      (0 : RestSector (b+n)) l r).1
    apply lintegral_mono fun z => ?_
    simp only [U, enorm_mul, mul_pow, W, enorm_sq_ofReal_sqrt (hσ z).le, H, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (hJ _)]
  have hfin : (∫⁻ z, H z * ‖U z‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hUbound
  let C := Real.sqrt ((ENNReal.ofReal E * occupationRestMeasure a univ).toReal)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hVbound (v) :
      (∫⁻ z, H z * ‖V v z‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≤ ENNReal.ofReal (C ^ 2 * ‖v‖ ^ 2) := by
    rw [show C^2 = (ENNReal.ofReal E * occupationRestMeasure a univ).toReal from
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine le_trans ?_ (fixedTotalRestOrdinaryEnvelope_moments a b n hE u v l r).2
    apply lintegral_mono fun z => ?_
    simp only [V, enorm_mul, mul_pow, W, enorm_sq_ofReal_sqrt_inv (hσ z).le, H, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (hJ _)]
  obtain ⟨e, he, heB⟩ := exists_schurFormError_of_dominated U V norm C hU hV norm_nonneg hC
    (Eventually.of_forall hm) hb hfin hVbound hlim
  refine ⟨e, he, heB.mono fun x hx => ⟨hx.1, fun v => ?_⟩⟩
  have hf (z : SpectatorShells a b n) :
      conj (V v z) * K x z * U z =
        conj (fixedTotalOccupationWave v z.2 r) * K x z * fixedTotalOccupationWave u z.1 l := by
    have hw₀ : W z ≠ 0 := (Real.sqrt_pos.mpr (hσ z)).ne'
    have hw₁ : (((W z)⁻¹ : ℝ) : ℂ) * (W z : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hw₀
    simp only [U, V, map_mul, Complex.conj_ofReal]
    calc
      _ = ((((W z)⁻¹ : ℝ) : ℂ) * (W z : ℂ)) *
          (conj (fixedTotalOccupationWave v z.2 r) * K x z * fixedTotalOccupationWave u z.1 l) := by
        ring
      _ = _ := by rw [hw₁, one_mul]
  have hv := hx.2 v
  simp_rw [hf] at hv
  exact hv

end QG.Scalar.Scattering
