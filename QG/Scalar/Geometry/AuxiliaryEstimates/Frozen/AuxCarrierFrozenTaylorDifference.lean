import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenProducts

/-! A fixed weighted L¹ configuration and a weighted L² increment give
separate analytic coefficient prices at the original harmonic measure. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_tsum_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private formalTaylorTail_lt_top modeTaylorTerm_measurable modeTaylorTerm_L1 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries
open private modeMonomial_L1_le_pow from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2

private theorem modeSourceNorm_zero_sub_le {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l)) :
    modeSourceNorm 0 1 (f-g) ≤ modeSourceNorm 0 1 f + modeSourceNorm 0 1 g := by
  change modeSourceNorm 0 1 (fun l => f l - g l) ≤ _
  rw [← eLpNorm_cylinderMode_L1_eq _ (fun l => (hf l).sub (hg l)),
    ← eLpNorm_cylinderMode_L1_eq _ hf, ← eLpNorm_cylinderMode_L1_eq _ hg]
  change eLpNorm ((fun p : PhaseFrequency => f p.1 p.2) - fun p => g p.1 p.2) 1
    phaseFrequencyMeasure ≤ _
  exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)

private theorem carrierRescaledNorm_add_le (ε : ℝ) (m : ℕ) (f g : ModeDensity) :
    carrierRescaledNorm ε m (f+g) ≤ carrierRescaledNorm ε m f + carrierRescaledNorm ε m g := by
  unfold carrierRescaledNorm
  rw [show cylinderRescaledMode ε m (f+g) = cylinderRescaledMode ε m f + cylinderRescaledMode ε m g
    from funext fun p => by simp [cylinderRescaledMode, mul_add]]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem modeProduct_sub_frozen_ae {f g F G : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hF : ∀ l, Measurable (F l)) (hG : ∀ l, Measurable (G l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₁ : modeSourceNorm 0 1 g < ∞)
    (hF₁ : modeSourceNorm 0 1 F < ∞) (hG₁ : modeSourceNorm 0 1 G < ∞) :
    ∀ l, (normalizedModeProduct f F - normalizedModeProduct g G) l =ᵐ[volume]
      (normalizedModeProduct g (F-G) + normalizedModeProduct (f-g) (F-G) +
        normalizedModeProduct (f-g) G) l := by
  obtain ⟨hfi,hfs⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hf₁
  obtain ⟨hgi,hgs⟩ := modeSourceNorm_L1_integrable (fun l => (hg l).aestronglyMeasurable) hg₁
  obtain ⟨hFi,hFs⟩ := modeSourceNorm_L1_integrable (fun l => (hF l).aestronglyMeasurable) hF₁
  obtain ⟨hGi,hGs⟩ := modeSourceNorm_L1_integrable (fun l => (hG l).aestronglyMeasurable) hG₁
  obtain ⟨hdi,hds⟩ := modeSourceNorm_L1_integrable
    (fun l => ((hf l).sub (hg l)).aestronglyMeasurable)
    ((modeSourceNorm_zero_sub_le hf hg).trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁,hg₁⟩))
  intro l
  filter_upwards [modeProduct_sub_left_ae hfi hgi hFi hfs hgs hFs l,
    modeProduct_sub_right_ae hgi hFi hGi hgs hFs hGs l,
    modeProduct_sub_right_ae hdi hFi hGi hds hFs hGs l] with k h₁ h₂ h₃
  simp only [normalizedModeProduct, Pi.sub_apply, Pi.add_apply]
  change modeProduct (f-g) F l k = _ at h₁
  change modeProduct g (F-G) l k = _ at h₂
  change modeProduct (f-g) (F-G) l k = modeProduct (f-g) F l k - modeProduct (f-g) G l k at h₃
  rw [h₂, h₃, h₁]
  ring

private theorem carrierRescaledNorm_frozen_product_difference_le
    {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ) {f g F G : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hF : ∀ l, Measurable (F l)) (hG : ∀ l, Measurable (G l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₁ : modeSourceNorm (2*m) 1 g < ∞)
    (hF₁ : modeSourceNorm 0 1 F < ∞) (hG₁ : modeSourceNorm (2*m) 1 G < ∞)
    (he : carrierRescaledNorm ε m (f-g) < ∞) (hE : carrierRescaledNorm ε m (F-G) < ∞) :
    carrierRescaledNorm ε m (normalizedModeProduct f F - normalizedModeProduct g G) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)) *
        ((modeSourceNorm (2*m) 1 g + modeSourceNorm 0 1 (f-g)) * carrierRescaledNorm ε m (F-G) +
          (modeSourceNorm (2*m) 1 G + modeSourceNorm 0 1 (F-G)) * carrierRescaledNorm ε m (f-g)) := by
  let U := normalizedModeProduct g (F-G)
  let V := normalizedModeProduct (f-g) (F-G)
  let W := normalizedModeProduct (f-g) G
  have hd (l : ℤ) : Measurable ((f-g) l) := (hf l).sub (hg l)
  have hD (l : ℤ) : Measurable ((F-G) l) := (hF l).sub (hG l)
  have h₁ : modeSourceNorm 0 1 g < ∞ := (modeSourceNorm_order_mono (Nat.zero_le _) 1 g).trans_lt hg₁
  have h₂ : modeSourceNorm 0 1 G < ∞ := (modeSourceNorm_order_mono (Nat.zero_le _) 1 G).trans_lt hG₁
  have hd₁ : modeSourceNorm 0 1 (f-g) < ∞ :=
    (modeSourceNorm_zero_sub_le hf hg).trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁,h₁⟩)
  have hAe := cylinder_ae_of_mode
    (fun l => (normalizedModeProduct_measurable hf hF l).sub (normalizedModeProduct_measurable hg hG l))
    (fun l => ((normalizedModeProduct_measurable hg hD l).add
      (normalizedModeProduct_measurable hd hD l)).add (normalizedModeProduct_measurable hd hG l))
    (modeProduct_sub_frozen_ae hf hg hF hG hf₁ h₁ hF₁ h₂)
  have hWeight : ENNReal.ofReal ((2 : ℝ)^m) ≤ ENNReal.ofReal ((4 : ℝ)^m) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  rw [show carrierRescaledNorm ε m (normalizedModeProduct f F - normalizedModeProduct g G) =
      carrierRescaledNorm ε m (U+V+W) from eLpNorm_congr_ae (hAe.mono fun p hp => by
        change (normalizedModeProduct f F - normalizedModeProduct g G) p.1 p.2 =
          (U+V+W) p.1 p.2 at hp
        simp only [cylinderRescaledMode, hp])]
  refine (carrierRescaledNorm_add_le ε m (U+V) W).trans ?_
  refine (add_le_add (carrierRescaledNorm_add_le ε m U V) le_rfl).trans ?_
  refine (add_le_add (add_le_add
    ((carrierRescaledNorm_frozen_product_le hε m hg hD hg₁ hE).trans
      (mul_le_mul' (mul_le_mul' le_rfl hWeight) le_rfl))
    (carrierRescaledNorm_normalizedModeProduct_le ε m hd hD hd₁ hE))
    ((carrierRescaledNorm_frozen_product_right_le hε m hd hG he hG₁).trans
      (mul_le_mul' (mul_le_mul' le_rfl hWeight) le_rfl))).trans_eq ?_
  ring

set_option maxHeartbeats 2100000 in
theorem carrierRescaledNorm_modeMonomial_frozen_difference_le {n : ℕ} {ε : ℝ}
    (hε : |ε| ≤ 1) (m : ℕ) {f g : Fin (n+1) → ModeDensity} {h d : ℝ≥0∞}
    (hh : h < ∞) (hd : d < ∞) (hf : ∀ i l, Measurable (f i l)) (hg : ∀ i l, Measurable (g i l))
    (hF : ∀ i, modeSourceNorm 0 1 (f i) ≤ h) (hG : ∀ i, modeSourceNorm (2*m) 1 (g i) ≤ h)
    (hD : ∀ i, carrierRescaledNorm ε m (f i-g i) ≤ d) :
    carrierRescaledNorm ε m (modeMonomial n f-modeMonomial n g) ≤
      ((6 : ℝ≥0∞) * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)))^n * h^n * d := by
  let A := ‖(auxFourierNormalization : ℂ)‖ₑ
  let C := A * ENNReal.ofReal ((4 : ℝ)^m)
  have hC : C < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have h6C : 6*C < ∞ := ENNReal.mul_lt_top (by norm_num) hC
  have hAC : A ≤ C := by
    apply le_mul_of_one_le_right bot_le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  change _ ≤ (6*C)^n * h^n * d
  induction n with
  | zero => simpa [modeMonomial] using hD 0
  | succ n ih =>
    let F := modeMonomial n (fun i => f i.succ)
    let G := modeMonomial n (fun i => g i.succ)
    have hf' : ∀ l, Measurable (F l) := modeMonomial_measurable (fun i => hf i.succ)
    have hg' : ∀ l, Measurable (G l) := modeMonomial_measurable (fun i => hg i.succ)
    have hF' : modeSourceNorm 0 1 F ≤ C^n*h^(n+1) :=
      (modeMonomial_L1_le_pow (fun i => hf i.succ) (fun i => hF i.succ)).trans
        (mul_le_mul' (pow_le_pow_left' hAC _) le_rfl)
    have hG' : modeSourceNorm (2*m) 1 G ≤ C^n*h^(n+1) := by
      refine (modeMonomial_L1 (s := 2*m) (fun i => hg i.succ)).trans ?_
      have hPow : (2 : ℝ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
      rw [hPow]
      apply mul_le_mul' le_rfl
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod (s := Finset.univ) (fun (i : Fin (n+1)) _ => hG i.succ))
    have hE := ih (fun i => hf i.succ) (fun i => hg i.succ) (fun i => hF i.succ) (fun i => hG i.succ)
      (fun i => hD i.succ)
    have hBound : C^n*h^(n+1) < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (ENNReal.pow_lt_top hh)
    have hEfin : carrierRescaledNorm ε m (F-G) < ∞ := hE.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top h6C) (ENNReal.pow_lt_top hh)) hd)
    have hsum₀ : modeSourceNorm (2*m) 1 (g 0) + modeSourceNorm 0 1 (f 0-g 0) ≤ 3*h := by
      have hlow := (modeSourceNorm_order_mono (Nat.zero_le _) 1 (g 0)).trans (hG 0)
      exact (add_le_add (hG 0) ((modeSourceNorm_zero_sub_le (hf 0) (hg 0)).trans
        (add_le_add (hF 0) hlow))).trans_eq (by ring)
    have hsum : modeSourceNorm (2*m) 1 G + modeSourceNorm 0 1 (F-G) ≤ 3*(C^n*h^(n+1)) := by
      have hlow := (modeSourceNorm_order_mono (Nat.zero_le _) 1 G).trans hG'
      exact (add_le_add hG' ((modeSourceNorm_zero_sub_le hf' hg').trans
        (add_le_add hF' hlow))).trans_eq (by ring)
    change carrierRescaledNorm ε m (normalizedModeProduct (f 0) F-normalizedModeProduct (g 0) G) ≤ _
    refine (carrierRescaledNorm_frozen_product_difference_le hε m (hf 0) (hg 0) hf' hg'
      ((hF 0).trans_lt hh) ((hG 0).trans_lt hh) (hF'.trans_lt hBound) (hG'.trans_lt hBound)
      ((hD 0).trans_lt hd) hEfin).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' hsum₀ hE)
      (mul_le_mul' hsum (hD 0)))).trans ?_
    have hp : C^n ≤ (6*C)^n := pow_le_pow_left'
      (show C ≤ 6*C from le_mul_of_one_le_left bot_le (by norm_num)) n
    refine (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul'
      (mul_le_mul' le_rfl (mul_le_mul' hp le_rfl)) le_rfl))).trans_eq ?_
    rw [pow_succ (6*C), pow_succ h]
    ring

set_option maxHeartbeats 2000000 in
/-- The developed Taylor increment has a weighted cylindrical L² price.
The fixed input needs weighted Fourier L¹, and the reached input needs
unweighted Fourier L¹ and a weighted L² difference from the fixed input. -/
theorem carrierRescaledNorm_modeTaylorSeries_frozen_difference_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hP : (r : ℝ≥0∞) < P.radius) {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ)
    {f g : ι → ModeDensity} {h d : ℝ≥0∞}
    (hh : h < ∞) (hd : d < ∞) (hf : ∀ i l, Measurable (f i l))
    (hg : ∀ i l, Measurable (g i l))
    (hF : ∀ i, modeSourceNorm 0 1 (f i) ≤ h) (hG : ∀ i, modeSourceNorm (2*m) 1 (g i) ≤ h)
    (hD : ∀ i, carrierRescaledNorm ε m (f i-g i) ≤ d)
    (hfit : (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m))) *
      ((Fintype.card ι : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) :
    carrierRescaledNorm ε m (modeTaylorSeries (coordinateTaylorCoefficient P) f -
      modeTaylorSeries (coordinateTaylorCoefficient P) g) ≤
        ((Fintype.card ι : ℝ≥0∞) * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n) * d := by
  let A := ‖(auxFourierNormalization : ℂ)‖ₑ
  let C := 6 * (A * ENNReal.ofReal ((4 : ℝ)^m))
  let N := (Fintype.card ι : ℝ≥0∞)
  let a := coordinateTaylorCoefficient P
  let T := ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n
  let U (w : TaylorWord ι) := modeTaylorTerm a f w
  let V (w : TaylorWord ι) := modeTaylorTerm a g w
  have hT : T < ∞ := formalTaylorTail_lt_top P hr hP
  have hAC : A ≤ C := by
    exact (le_mul_of_one_le_right bot_le (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num)))).trans
      (le_mul_of_one_le_left bot_le (by norm_num))
  have hsmall : A * (N*h) ≤ (r : ℝ≥0∞) := (mul_le_mul' hAC le_rfl).trans hfit
  have habs {p : ι → ModeDensity} (hp : ∀ j l, Measurable (p j l))
      (hpm : ∀ j, modeSourceNorm 0 1 (p j) ≤ h) :
      ∀ᵐ q ∂phaseFrequencyMeasure, Summable (fun w : TaylorWord ι => ‖modeTaylorTerm a p w q.1 q.2‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    simp_rw [eLpNorm_cylinderMode_L1_eq _ (modeTaylorTerm_measurable a hp _)]
    have hmajor := modeTaylorMajorant_bound 0 a (fun n => ‖P (n+1)‖ₑ) hpm
      (fun n w => coordinateTaylorCoefficient_bound P ⟨n,w⟩) (by simpa using hsmall)
    exact ((ENNReal.tsum_le_tsum (modeTaylorTerm_L1 0 a hp)).trans hmajor).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hh) hT) |>.ne
  have hG₀ j := (modeSourceNorm_order_mono (Nat.zero_le (2*m)) 1 (g j)).trans (hG j)
  have he : cylinderRescaledMode ε m (modeTaylorSeries a f - modeTaylorSeries a g)
      =ᵐ[phaseFrequencyMeasure] cylinderRescaledMode ε m (fun l k => ∑' w, (U w - V w) l k) := by
    filter_upwards [habs hf hF, habs hg hG₀] with q hq hq'
    exact congrArg (_ * ·) (hq.of_norm.tsum_sub hq'.of_norm).symm
  have hterm (n : ℕ) (w : Fin (n+1) → ι) :
      carrierRescaledNorm ε m (U ⟨n,w⟩ - V ⟨n,w⟩) ≤ ‖P (n+1)‖ₑ * (C^n * h^n * d) := by
    let F := modeMonomial n (fun i => f (w i))
    let G := modeMonomial n (fun i => g (w i))
    have hw : U ⟨n,w⟩ - V ⟨n,w⟩ = fun l k => (a ⟨n,w⟩ : ℂ) * (F-G) l k := by
      funext l k
      simp only [U, V, F, G, modeTaylorTerm, Pi.sub_apply, mul_sub]
    rw [hw, carrierRescaledNorm_const_mul]
    exact mul_le_mul' (coordinateTaylorCoefficient_bound P ⟨n,w⟩)
      (carrierRescaledNorm_modeMonomial_frozen_difference_le hε m hh hd
        (fun i => hf (w i)) (fun i => hg (w i))
        (fun i => hF (w i)) (fun i => hG (w i)) (fun i => hD (w i)))
  have hsum : (∑' w, carrierRescaledNorm ε m (U w - V w)) ≤ (N*T)*d := by
    rw [ENNReal.tsum_sigma', mul_comm (N*T), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    refine (ENNReal.tsum_le_tsum (hterm n)).trans ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow]
    change N^(n+1) * (‖P (n+1)‖ₑ * (C^n * h^n * d)) ≤ d * (N * (‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n))
    have hp : C^n * (N^n * h^n) ≤ (r : ℝ≥0∞)^n := by
      rw [← mul_pow N h, ← mul_pow]
      exact pow_le_pow_left' hfit _
    rw [pow_succ N]
    calc
      _ = d * (N * (‖P (n+1)‖ₑ * (C^n * (N^n * h^n)))) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp))
  change eLpNorm _ _ _ ≤ _
  rw [eLpNorm_congr_ae he]
  exact (carrierRescaledNorm_tsum_le ε m (fun w => U w - V w) (hsum.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hT) hd))).trans hsum

end QG.Scalar.Geometry.AuxiliaryPrice
