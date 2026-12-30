import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor

/-! The analytic coefficients of the reached cutoff equation have an
ordinary Fourier bound at every finite order on one low-order ball. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq
  eLpNorm_cylinderMode_L2_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_tsum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor
open private formalTaylorTail_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

set_option maxHeartbeats 1800000 in
private theorem exists_carrierRescaledNorm_modeMonomial_fixed_scale (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
    ∀ (n : ℕ) (ε : ℝ) {f : Fin (n+1) → ModeDensity} {h H : ℝ≥0∞},
      h < ∞ → H < ∞ → (∀ i l, Measurable (f i l)) →
      (∀ i, modeSourceNorm 0 1 (f i) ≤ h) →
      (∀ i, carrierRescaledNorm ε m (f i) ≤ H) →
      carrierRescaledNorm ε m (modeMonomial n f) ≤
        C * ((3 * ‖(auxFourierNormalization : ℂ)‖ₑ)^n * h^n * H) := by
  obtain ⟨C,hC,hCtop,hConv⟩ := exists_carrierRescaledMode_convolutionRaw_one_sided m
  refine ⟨C,hC,hCtop,?_⟩
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  intro n
  induction n with
  | zero =>
    intro ε f h H _ _ _ _ h₂
    exact (h₂ 0).trans (by simpa only [pow_zero,one_mul] using le_mul_of_one_le_left' hC)
  | succ n ih =>
    intro ε f h H hh hH hf h₁ h₂
    let g := modeMonomial n (fun i => f i.succ)
    have hg : ∀ l, Measurable (g l) := modeMonomial_measurable (fun i => hf i.succ)
    have hg₁ : modeSourceNorm 0 1 g ≤ N^n * h^(n+1) := by
      refine (modeMonomial_L1 (s := 0) (fun i => hf i.succ)).trans ?_
      simp only [pow_zero,ENNReal.ofReal_one,mul_one]
      apply mul_le_mul_right
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (n+1)))) (fun i _ => h₁ i.succ))
    have hg₂ := ih ε hh hH (fun i => hf i.succ) (fun i => h₁ i.succ) (fun i => h₂ i.succ)
    have hgFin : carrierRescaledNorm ε m g < ∞ := hg₂.trans_lt
      (ENNReal.mul_lt_top hCtop (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) enorm_lt_top))
        (ENNReal.pow_lt_top hh)) hH))
    let F (p : PhaseFrequency) := f 0 p.1 p.2
    let G (p : PhaseFrequency) := g p.1 p.2
    have hF : Measurable F := measurable_from_prod_countable_right (hf 0)
    have hG : Measurable G := measurable_from_prod_countable_right hg
    have hF₁ : MemLp F 1 phaseFrequencyMeasure :=
      (eLpNorm_cylinderMode_L1_eq _ (hf 0)).trans_lt ((h₁ 0).trans_lt hh)
    have hG₂ : MemLp G 2 phaseFrequencyMeasure :=
      (eLpNorm_cylinderMode_L2_le ε m hg).trans_lt hgFin
    have he := cylinderConvolutionRaw_ae_modeProduct hF hG hF₁ hG₂
    have heL : carrierRescaledNorm ε m (modeProduct (f 0) g) =
        carrierRescaledNorm ε m (fun l k => cylinderConvolutionRaw F G (l,k)) := by
      apply eLpNorm_congr_ae
      filter_upwards [he] with p hp
      change cylinderConvolutionRaw F G (p.1,p.2) = modeProduct (f 0) g p.1 p.2 at hp
      simp only [cylinderRescaledMode,hp]
    change carrierRescaledNorm ε m (fun l k => (auxFourierNormalization : ℂ) *
      modeProduct (f 0) g l k) ≤ _
    rw [carrierRescaledNorm_const_mul,heL]
    have hRow := hConv ε hF hG
    change _ ≤ 2 * (eLpNorm F 1 phaseFrequencyMeasure * carrierRescaledNorm ε m g) +
      C * (eLpNorm G 1 phaseFrequencyMeasure * carrierRescaledNorm ε m (f 0)) at hRow
    rw [eLpNorm_cylinderMode_L1_eq _ (hf 0),eLpNorm_cylinderMode_L1_eq _ hg] at hRow
    have hN : N^n ≤ (3*N)^n := pow_le_pow_left' (le_mul_of_one_le_left' (by norm_num)) _
    refine (mul_le_mul_right hRow _).trans ((mul_le_mul_right (add_le_add
      (mul_le_mul_right (mul_le_mul' (h₁ 0) hg₂) _)
      (mul_le_mul_right (mul_le_mul' (hg₁.trans (mul_le_mul_left hN _)) (h₂ 0)) _)) _).trans_eq ?_)
    change N * (2 * (h * (C * ((3*N)^n * h^n * H))) +
      C * (((3*N)^n * h^(n+1)) * H)) = C * ((3*N)^(n+1) * h^(n+1) * H)
    rw [pow_succ (3*N), pow_succ h]
    ring


set_option maxHeartbeats 1800000 in
/-- The analytic Fourier substitution has a bound linear in the high
configuration norm at each order. The unweighted Fourier radius is
common to all orders. -/
theorem exists_carrierRescaledNorm_modeTaylorSeries_fixed_scale (m : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    {r : ℝ≥0} (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ (ε : ℝ) {f : ι → ModeDensity} {h H : ℝ≥0∞},
    h < ∞ → H < ∞ → (∀ i l, Measurable (f i l)) →
    (∀ i, modeSourceNorm 0 1 (f i) ≤ h) →
    (∀ i, carrierRescaledNorm ε m (f i) ≤ H) →
    3 * ‖(auxFourierNormalization : ℂ)‖ₑ * ((Fintype.card ι : ℝ≥0∞) * h) ≤ r →
    carrierRescaledNorm ε m (modeTaylorSeries (coordinateTaylorCoefficient P) f) ≤ K * H := by
  obtain ⟨C,_,hC,hMono⟩ := exists_carrierRescaledNorm_modeMonomial_fixed_scale m
  let N := (Fintype.card ι : ℝ≥0∞)
  let L := 3 * ‖(auxFourierNormalization : ℂ)‖ₑ
  let a := coordinateTaylorCoefficient P
  let T := ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n
  have hT : T < ∞ := formalTaylorTail_lt_top P hr hP
  have hK : C*(N*T) < ∞ := ENNReal.mul_lt_top hC (ENNReal.mul_lt_top (by simp [N]) hT)
  refine ⟨C*(N*T),hK,?_⟩
  intro ε f h H hh hH hf h₁ h₂ hfit
  have hterm (n : ℕ) (w : Fin (n+1) → ι) :
      carrierRescaledNorm ε m (modeTaylorTerm a f ⟨n,w⟩) ≤
        C * (‖P (n+1)‖ₑ * (L^n * h^n * H)) := by
    change carrierRescaledNorm ε m (fun l k => (a ⟨n,w⟩ : ℂ) *
      modeMonomial n (fun i => f (w i)) l k) ≤ _
    rw [carrierRescaledNorm_const_mul]
    refine (mul_le_mul' (coordinateTaylorCoefficient_bound P ⟨n,w⟩)
      (hMono n ε hh hH (fun i => hf (w i)) (fun i => h₁ (w i)) (fun i => h₂ (w i)))).trans_eq ?_
    change ‖P (n+1)‖ₑ * (C * (L^n * h^n * H)) = _
    ac_rfl
  have hsum : (∑' w : TaylorWord ι, carrierRescaledNorm ε m (modeTaylorTerm a f w)) ≤ (C*(N*T))*H := by
    rw [ENNReal.tsum_sigma', mul_comm (C*(N*T)), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    refine (ENNReal.tsum_le_tsum (fun w => hterm n w)).trans ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    change N^(n+1) * (C * (‖P (n+1)‖ₑ * (L^n * h^n * H))) ≤
      H * (C * (N * (‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n)))
    rw [pow_succ N]
    have hp : L^n * (N^n * h^n) ≤ (r : ℝ≥0∞)^n := by
      rw [← mul_pow N h, ← mul_pow]
      exact pow_le_pow_left' hfit _
    calc
      _ = H * (C * (N * (‖P (n+1)‖ₑ * (L^n * (N^n * h^n))))) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)))
  exact (carrierRescaledNorm_tsum_le ε m _ (hsum.trans_lt (ENNReal.mul_lt_top hK hH))).trans hsum

/-- The coefficient used in the projected equation has the same
fixed-scale bound as its Fourier Taylor series. -/
theorem exists_eLpNorm_carrierTaylorCoefficient_fixed_scale
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) (m : ℕ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ (s : ℕ) (A : ReducedComponent → HarmonicLp 1),
    normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖A‖ₑ) < r →
    ∀ (ε : ℝ) {h H : ℝ≥0∞}, h < ∞ → H < ∞ →
    (∀ j, modeSourceNorm 0 1 (sourceDensity s (A j)) ≤ h) →
    (∀ j, carrierRescaledNorm ε m (sourceDensity s (A j)) ≤ H) →
    3 * ‖(auxFourierNormalization : ℂ)‖ₑ * ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ r →
    let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum A
    carrierRescaledNorm ε m (fun l k => normalizedCylinderCoefficient s B (l,k)) ≤ K * H := by
  obtain ⟨K,hK,hTaylor⟩ := exists_carrierRescaledNorm_modeTaylorSeries_fixed_scale m P hr hP
  let C := (auxFourierNormalization : ℂ)
  refine ⟨‖C‖ₑ*K,ENNReal.mul_lt_top enorm_lt_top hK,?_⟩
  intro s A hA ε h H hh hH h₁ h₂ hfit B
  let f (j : ReducedComponent) := sourceDensity s (A j)
  let T := modeTaylorSeries (coordinateTaylorCoefficient P) f
  have hf (j l) : Measurable (f j l) := sourceDensity_measurable s (A j) l
  have hTail := (sourceTaylorSum_smooth_and_density s P A hr hP hA).2
  have he := cylinder_ae_of_mode (sourceDensity_measurable s B)
    (modeTaylorSeries_measurable (coordinateTaylorCoefficient P) hf) hTail
  have hn : (fun p : PhaseFrequency => normalizedCylinderCoefficient s B p)
      =ᵐ[phaseFrequencyMeasure] fun p => C * T p.1 p.2 := by
    filter_upwards [normalizedCylinderCoefficient_ae s B,he] with p hp h
    rw [hp,h]
  have hn' : carrierRescaledNorm ε m (fun l k => normalizedCylinderCoefficient s B (l,k)) =
        carrierRescaledNorm ε m (fun l k => C * T l k) :=
    eLpNorm_congr_ae (hn.mono fun p hp => by simp only [cylinderRescaledMode,hp])
  rw [hn',carrierRescaledNorm_const_mul,mul_assoc]
  exact mul_le_mul_right (hTaylor ε hh hH hf h₁ h₂ hfit) _

end QG.Scalar.Geometry.AuxiliaryPrice
