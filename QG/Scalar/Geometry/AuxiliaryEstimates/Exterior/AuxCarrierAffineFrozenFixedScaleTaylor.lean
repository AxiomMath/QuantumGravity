import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenFixedScaleMonomials
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleTaylor

/-! Taylor coefficient prices on a single low-order ball for a frozen
configuration in weighted L¹ and a developed increment in weighted L². -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private formalTaylorTail_lt_top modeTaylorTerm_measurable modeTaylorTerm_L1 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

private abbrev normFactor := ‖(auxFourierNormalization : ℂ)‖ₑ

private theorem rescaledNorm_const_mul (ε : ℝ) (m : ℕ) (p : ℝ≥0∞)
    (a : ℂ) (f : ModeDensity) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => a * f l k)) p phaseFrequencyMeasure =
      ‖a‖ₑ * eLpNorm (cylinderRescaledMode ε m f) p phaseFrequencyMeasure := by
  rw [← eLpNorm_const_smul]
  congr 1
  funext q
  simp only [cylinderRescaledMode, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rescaledNorm_tsum_le {ι : Type*} [Countable ι] (ε : ℝ) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ι → ModeDensity)
    (hs : (∑' i, eLpNorm (cylinderRescaledMode ε m (f i)) p phaseFrequencyMeasure) < ∞) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => ∑' i, f i l k)) p phaseFrequencyMeasure ≤
      ∑' i, eLpNorm (cylinderRescaledMode ε m (f i)) p phaseFrequencyMeasure := by
  let X i := cylinderRescaledMode ε m (f i)
  have hX (i : ι) : MemLp (X i) p phaseFrequencyMeasure :=
    (ENNReal.le_tsum (f := fun i => eLpNorm (X i) p phaseFrequencyMeasure) i).trans_lt hs
  let Y (i : ι) : Lp ℂ p phaseFrequencyMeasure := (hX i).toLp (X i)
  have hy (i : ι) : ‖Y i‖ₑ = eLpNorm (X i) p phaseFrequencyMeasure := Lp.enorm_toLp (hX i)
  have he := Lp.coeFn_tsum (f := Y) (by simpa only [hy] using hs.ne)
  have hY : ∀ᵐ q ∂phaseFrequencyMeasure, ∀ i, Y i q = X i q :=
    ae_all_iff.mpr (fun i => (hX i).coeFn_toLp)
  have he' : cylinderRescaledMode ε m (fun l k => ∑' i, f i l k) =ᵐ[phaseFrequencyMeasure]
      ⇑(∑' i, Y i) := by
    filter_upwards [hY,he] with q hq hsum
    rw [hsum]
    simp only [hq,X,cylinderRescaledMode,tsum_mul_left]
  rw [eLpNorm_congr_ae he', ← Lp.enorm_def]
  simpa only [hy,X] using enorm_tsum_le_tsum_enorm (f := Y)

private theorem affineTaylor_sum {ι : Type*} [Fintype ι]
    (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (r : ℝ≥0)
    (V : TaylorWord ι → ℝ≥0∞) (K H L h : ℝ≥0∞)
    (hfit : L*((Fintype.card ι : ℝ≥0∞)*h) ≤ (r : ℝ≥0∞))
    (hword : ∀ n (w : Fin (n+1) → ι), V ⟨n,w⟩ ≤ K * (‖P (n+1)‖ₑ * (L^n*h^n*H))) :
    (∑' w, V w) ≤ (K*((Fintype.card ι : ℝ≥0∞) * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n))*H := by
  let N := (Fintype.card ι : ℝ≥0∞)
  rw [ENNReal.tsum_sigma', mul_comm (_*_), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  refine (ENNReal.tsum_le_tsum (hword n)).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  change N^(n+1) * (K * (‖P (n+1)‖ₑ * (L^n*h^n*H))) ≤
    H * (K * (N * (‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n)))
  have hp : L^n * (N^n * h^n) ≤ (r : ℝ≥0∞)^n := by
    rw [← mul_pow N h, ← mul_pow]
    exact pow_le_pow_left' hfit _
  rw [pow_succ N]
  calc
    _ = H * (K * (N * (‖P (n+1)‖ₑ * (L^n * (N^n * h^n))))) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)))

set_option maxHeartbeats 2400000 in
/-- Frozen coefficient and reached-minus-frozen coefficient bounds on a ball
whose radius depends only on the unweighted Fourier L¹ size. -/
theorem exists_affineFrozen_fixed_scale_Taylor (m : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    {r : ℝ≥0} (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ (ε : ℝ) {f g : ι → ModeDensity} {h a d : ℝ≥0∞},
      h < ∞ → 1 ≤ a → a < ∞ → d < ∞ →
      (∀ i l, Measurable (f i l)) → (∀ i l, Measurable (g i l)) →
      (∀ i, modeSourceNorm 0 1 (f i) ≤ h) → (∀ i, modeSourceNorm 0 1 (g i) ≤ h) →
      (∀ i, affineFrozenNorm ε m (g i) ≤ a*h) →
      (∀ i, carrierRescaledNorm ε m (f i-g i) ≤ d) →
      12*normFactor*((Fintype.card ι : ℝ≥0∞)*h) ≤ (r : ℝ≥0∞) →
      let F := modeTaylorSeries (coordinateTaylorCoefficient P) f
      let G := modeTaylorSeries (coordinateTaylorCoefficient P) g
      affineFrozenNorm ε m G ≤ K*(a*h) ∧ carrierRescaledNorm ε m (F-G) ≤ K*(a*d) := by
  obtain ⟨C,hC,hCfin,hMono⟩ := exists_affineFrozen_fixed_scale_monomials m
  let N := (Fintype.card ι : ℝ≥0∞)
  let L := 12*normFactor
  let b := coordinateTaylorCoefficient P
  let T := ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n
  let K := C^2*(N*T)
  have hT : T < ∞ := formalTaylorTail_lt_top P hr hP
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hCfin)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hT)
  refine ⟨K,hK,?_⟩
  intro ε f g h a d hh ha haFin hd hf hg hf₀ hg₀ hHigh hDiff hfit F G
  let U (w : TaylorWord ι) := modeTaylorTerm b f w
  let V (w : TaylorWord ι) := modeTaylorTerm b g w
  have hsmall : normFactor*(N*h) ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 12)) le_rfl).trans hfit
  have habs {v : ι → ModeDensity} (hv : ∀ i l, Measurable (v i l))
      (hv₀ : ∀ i, modeSourceNorm 0 1 (v i) ≤ h) :
      ∀ᵐ q ∂phaseFrequencyMeasure, Summable (fun w : TaylorWord ι => ‖modeTaylorTerm b v w q.1 q.2‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    simp_rw [eLpNorm_cylinderMode_L1_eq _ (modeTaylorTerm_measurable b hv _)]
    have hmajor := modeTaylorMajorant_bound 0 b (fun n => ‖P (n+1)‖ₑ) hv₀
      (fun n w => coordinateTaylorCoefficient_bound P ⟨n,w⟩) (by simpa using hsmall)
    exact ((ENNReal.tsum_le_tsum (modeTaylorTerm_L1 0 b hv)).trans hmajor).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hh) hT) |>.ne
  have he : cylinderRescaledMode ε m (F-G) =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε m (fun l k => ∑' w, (U w - V w) l k) := by
    filter_upwards [habs hf hf₀,habs hg hg₀] with q hq hq'
    exact congrArg (_ * ·) (hq.of_norm.tsum_sub hq'.of_norm).symm
  have hword (n : ℕ) (w : Fin (n+1) → ι) :
      affineFrozenNorm ε m (V ⟨n,w⟩) ≤ C^2 * (‖P (n+1)‖ₑ * (L^n*h^n*(a*h))) ∧
      carrierRescaledNorm ε m (U ⟨n,w⟩ - V ⟨n,w⟩) ≤
        C^2 * (‖P (n+1)‖ₑ * (L^n*h^n*(a*d))) := by
    let f' := modeMonomial n (fun i => f (w i))
    let g' := modeMonomial n (fun i => g (w i))
    obtain ⟨hm₁,_,hm₂⟩ := hMono n ε hh ha haFin hd (fun i => hf (w i)) (fun i => hg (w i))
      (fun i => hf₀ (w i)) (fun i => hg₀ (w i)) (fun i => hHigh (w i)) (fun i => hDiff (w i))
    have hC₂ : C ≤ C^2 := le_self_pow₀ hC (by decide)
    constructor
    · change eLpNorm (cylinderRescaledMode ε m (fun l k => (b ⟨n,w⟩ : ℂ) * g' l k))
        1 phaseFrequencyMeasure ≤ _
      rw [rescaledNorm_const_mul]
      refine (mul_le_mul' (coordinateTaylorCoefficient_bound P ⟨n,w⟩)
        (hm₁.trans (mul_le_mul' (mul_le_mul' hC₂ le_rfl) le_rfl))).trans_eq ?_
      rw [pow_succ h]
      ring
    · have hSub : U ⟨n,w⟩ - V ⟨n,w⟩ = fun l k => (b ⟨n,w⟩ : ℂ) * (f'-g') l k := by
        funext l k
        simp only [U,V,f',g',modeTaylorTerm,Pi.sub_apply,mul_sub]
      unfold carrierRescaledNorm
      rw [hSub,rescaledNorm_const_mul]
      exact (mul_le_mul' (coordinateTaylorCoefficient_bound P ⟨n,w⟩) hm₂).trans_eq (by ring)
  have hSum₁ := affineTaylor_sum P r (fun w => affineFrozenNorm ε m (V w))
    (C^2) (a*h) L h hfit (fun n w => (hword n w).1)
  have hSum₂ := affineTaylor_sum P r (fun w => carrierRescaledNorm ε m (U w - V w))
    (C^2) (a*d) L h hfit (fun n w => (hword n w).2)
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine ⟨?_,?_⟩
  · exact (rescaledNorm_tsum_le ε m 1 V (hSum₁.trans_lt
      (ENNReal.mul_lt_top hK (ENNReal.mul_lt_top haFin hh)))).trans hSum₁
  · unfold carrierRescaledNorm
    rw [eLpNorm_congr_ae he]
    exact (rescaledNorm_tsum_le ε m 2 _ (hSum₂.trans_lt
      (ENNReal.mul_lt_top hK (ENNReal.mul_lt_top haFin hd)))).trans hSum₂

end QG.Scalar.Geometry.AuxiliaryPrice
