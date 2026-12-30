import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor

/-! Analytic Taylor substitution is locally Lipschitz in ordinary cylindrical
Fourier L² on a sufficiently small Fourier L¹ ball. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private carrierRescaledNorm_tsum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor
open private formalTaylorTail_lt_top modeTaylorTerm_measurable modeTaylorTerm_L1 from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

private abbrev modeL2 (f : ModeDensity) : ℝ≥0∞ :=
  eLpNorm (fun p : PhaseFrequency => f p.1 p.2) 2 phaseFrequencyMeasure

private theorem modeL2_const_mul (a : ℂ) (f : ModeDensity) :
    modeL2 (fun l k => a * f l k) = ‖a‖ₑ * modeL2 f :=
  eLpNorm_const_smul a (fun p : PhaseFrequency => f p.1 p.2) 2 phaseFrequencyMeasure

private theorem modeL2_normalizedModeProduct_le {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₁ : modeSourceNorm 0 1 f < ∞) (hg₂ : modeL2 g < ∞) :
    modeL2 (normalizedModeProduct f g) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * (modeSourceNorm 0 1 f * modeL2 g) := by
  let F (p : PhaseFrequency) := f p.1 p.2
  let G (p : PhaseFrequency) := g p.1 p.2
  have hF : Measurable F := measurable_from_prod_countable_right hf
  have hG : Measurable G := measurable_from_prod_countable_right hg
  have hF₁ : MemLp F 1 phaseFrequencyMeasure := (eLpNorm_cylinderMode_L1_eq f hf).trans_lt hf₁
  have hG₂ : MemLp G 2 phaseFrequencyMeasure := hg₂
  change modeL2 (fun l k => (auxFourierNormalization : ℂ) * modeProduct f g l k) ≤ _
  rw [modeL2_const_mul]
  refine mul_le_mul' le_rfl ?_
  change eLpNorm (fun p : PhaseFrequency => modeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤ _
  rw [eLpNorm_congr_ae (cylinderConvolutionRaw_ae_modeProduct hF hG hF₁ hG₂).symm,
    ← eLpNorm_cylinderMode_L1_eq f hf]
  exact cylinderConvolutionRaw_bound hF hG

private theorem modeL2_normalizedModeProduct_le_right {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf₂ : modeL2 f < ∞) (hg₁ : modeSourceNorm 0 1 g < ∞) :
    modeL2 (normalizedModeProduct f g) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * (modeL2 f * modeSourceNorm 0 1 g) := by
  let F (p : PhaseFrequency) := f p.1 p.2
  let G (p : PhaseFrequency) := g p.1 p.2
  have hF : Measurable F := measurable_from_prod_countable_right hf
  have hG : Measurable G := measurable_from_prod_countable_right hg
  have hF₂ : MemLp F 2 phaseFrequencyMeasure := hf₂
  have hG₁ : MemLp G 1 phaseFrequencyMeasure := (eLpNorm_cylinderMode_L1_eq g hg).trans_lt hg₁
  have he : cylinderConvolutionRaw F G =ᵐ[phaseFrequencyMeasure]
      fun p => modeProduct f g p.1 p.2 := by
    filter_upwards [cylinderConvolutionRaw_exists_ae_right hF hG hF₂ hG₁] with p hp
    let H (y : PhaseFrequency) := f y.1 y.2 * g (p.1 - y.1) (p.2 - y.2)
    have hH : Integrable H ((Measure.count : Measure ℤ).prod (volume : Measure Space3)) := hp
    change (∫ y, H y ∂(Measure.count : Measure ℤ).prod volume) = _
    rw [integral_prod H hH, integral_countable hH.integral_prod_left]
    simp only [count_real_singleton, one_smul]
    rfl
  change modeL2 (fun l k => (auxFourierNormalization : ℂ) * modeProduct f g l k) ≤ _
  rw [modeL2_const_mul]
  refine mul_le_mul' le_rfl ?_
  change eLpNorm (fun p : PhaseFrequency => modeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤ _
  rw [eLpNorm_congr_ae he.symm, ← eLpNorm_cylinderMode_L1_eq g hg]
  exact cylinderConvolutionRaw_bound_right hF hG

private theorem modeL2_normalizedModeProduct_sub_le {f g f' g' : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hf' : ∀ l, Measurable (f' l)) (hg' : ∀ l, Measurable (g' l))
    (hF : modeSourceNorm 0 1 f < ∞) (hG : modeSourceNorm 0 1 g < ∞)
    (hF' : modeSourceNorm 0 1 f' < ∞) (hG' : modeSourceNorm 0 1 g' < ∞)
    (hdF : modeL2 (f-f') < ∞) (hdG : modeL2 (g-g') < ∞) :
    modeL2 (normalizedModeProduct f g - normalizedModeProduct f' g') ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ *
        (modeSourceNorm 0 1 f * modeL2 (g-g') + modeL2 (f-f') * modeSourceNorm 0 1 g') := by
  obtain ⟨hfi, hfs⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hF
  obtain ⟨hgi, hgs⟩ := modeSourceNorm_L1_integrable (fun l => (hg l).aestronglyMeasurable) hG
  obtain ⟨hfi', hfs'⟩ := modeSourceNorm_L1_integrable (fun l => (hf' l).aestronglyMeasurable) hF'
  obtain ⟨hgi', hgs'⟩ := modeSourceNorm_L1_integrable (fun l => (hg' l).aestronglyMeasurable) hG'
  let U := normalizedModeProduct f (g-g')
  let V := normalizedModeProduct (f-f') g'
  have hU : ∀ l, Measurable (U l) := normalizedModeProduct_measurable hf (fun l => (hg l).sub (hg' l))
  have hV : ∀ l, Measurable (V l) := normalizedModeProduct_measurable (fun l => (hf l).sub (hf' l)) hg'
  have he (l : ℤ) : (normalizedModeProduct f g - normalizedModeProduct f' g') l =ᵐ[volume] (U+V) l := by
    filter_upwards [modeProduct_sub_right_ae hfi hgi hgi' hfs hgs hgs' l,
      modeProduct_sub_left_ae hfi hfi' hgi' hfs hfs' hgs' l] with k h₁ h₂
    simp only [U,V,normalizedModeProduct, Pi.sub_apply, Pi.add_apply]
    rw [show modeProduct f (g-g') l k = _ from h₁, show modeProduct (f-f') g' l k = _ from h₂]
    ring
  have hmeas (l : ℤ) : Measurable ((normalizedModeProduct f g - normalizedModeProduct f' g') l) :=
    (normalizedModeProduct_measurable hf hg l).sub (normalizedModeProduct_measurable hf' hg' l)
  change eLpNorm (fun p : PhaseFrequency => (normalizedModeProduct f g - normalizedModeProduct f' g') p.1 p.2)
    2 phaseFrequencyMeasure ≤ _
  rw [eLpNorm_congr_ae (cylinder_ae_of_mode hmeas (fun l => (hU l).add (hV l)) he), mul_add]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add ?_ ?_)
  · exact modeL2_normalizedModeProduct_le hf (fun l => (hg l).sub (hg' l)) hF hdG
  · exact modeL2_normalizedModeProduct_le_right (fun l => (hf l).sub (hf' l)) hg' hdF hG'

private theorem modeMonomial_L1_le_pow {n : ℕ} {f : Fin (n+1) → ModeDensity}
    {h : ℝ≥0∞} (hf : ∀ i l, Measurable (f i l)) (hm : ∀ i, modeSourceNorm 0 1 (f i) ≤ h) :
    modeSourceNorm 0 1 (modeMonomial n f) ≤ ‖(auxFourierNormalization : ℂ)‖ₑ ^ n * h ^ (n+1) := by
  refine (modeMonomial_L1 hf).trans ?_
  simp only [pow_zero, ENNReal.ofReal_one, mul_one]
  apply mul_le_mul' le_rfl
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hm i))

private theorem modeMonomial_sub_L2 {n : ℕ} {f g : Fin (n+1) → ModeDensity}
    {h d : ℝ≥0∞} (hf : ∀ i l, Measurable (f i l)) (hg : ∀ i l, Measurable (g i l))
    (hF : ∀ i, modeSourceNorm 0 1 (f i) ≤ h) (hG : ∀ i, modeSourceNorm 0 1 (g i) ≤ h)
    (hD : ∀ i, modeL2 (f i - g i) ≤ d) (hh : h < ∞) (hd : d < ∞) :
    modeL2 (modeMonomial n f - modeMonomial n g) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ ^ n * ((n+1 : ℕ) : ℝ≥0∞) * h^n * d := by
  induction n with
  | zero => simpa [modeMonomial] using hD 0
  | succ n ih =>
    let A := ‖(auxFourierNormalization : ℂ)‖ₑ
    let F := modeMonomial n (fun i => f i.succ)
    let G := modeMonomial n (fun i => g i.succ)
    have hFF : modeSourceNorm 0 1 F ≤ A^n * h^(n+1) :=
      modeMonomial_L1_le_pow (fun i => hf i.succ) (fun i => hF i.succ)
    have hGG : modeSourceNorm 0 1 G ≤ A^n * h^(n+1) :=
      modeMonomial_L1_le_pow (fun i => hg i.succ) (fun i => hG i.succ)
    have hFin : A^n * h^(n+1) < ∞ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp [A])) (ENNReal.pow_lt_top hh)
    have hDiff : modeL2 (F-G) ≤ A^n * ((n+1 : ℕ) : ℝ≥0∞) * h^n * d :=
      ih (fun i => hf i.succ) (fun i => hg i.succ) (fun i => hF i.succ) (fun i => hG i.succ)
        (fun i => hD i.succ)
    have hDiffFin : modeL2 (F-G) < ∞ := hDiff.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp [A])) (by simp)) (ENNReal.pow_lt_top hh)) hd)
    change modeL2 (normalizedModeProduct (f 0) F - normalizedModeProduct (g 0) G) ≤ _
    calc
      _ ≤ A * (modeSourceNorm 0 1 (f 0) * modeL2 (F-G) +
          modeL2 (f 0-g 0) * modeSourceNorm 0 1 G) :=
        modeL2_normalizedModeProduct_sub_le (hf 0) (modeMonomial_measurable (fun i => hf i.succ))
          (hg 0) (modeMonomial_measurable (fun i => hg i.succ))
          ((hF 0).trans_lt hh) (hFF.trans_lt hFin) ((hG 0).trans_lt hh) (hGG.trans_lt hFin)
          ((hD 0).trans_lt hd) hDiffFin
      _ ≤ A * (h * (A^n * ((n+1 : ℕ) : ℝ≥0∞) * h^n * d) + d * (A^n * h^(n+1))) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hF 0) hDiff) (mul_le_mul' (hD 0) hGG))
      _ = _ := by
        change _ = A^(n+1) * ((n+1+1 : ℕ) : ℝ≥0∞) * h^(n+1) * d
        simp only [Nat.cast_add, Nat.cast_one]
        rw [pow_succ A, pow_succ h]
        ring

private theorem modeL2_tsum_le {ι : Type*} [Countable ι] (f : ι → ModeDensity)
    (hs : (∑' i, modeL2 (f i)) < ∞) :
    modeL2 (fun l k => ∑' i, f i l k) ≤ ∑' i, modeL2 (f i) := by
  have hEq (g : ModeDensity) : carrierRescaledNorm 0 0 g = modeL2 g := by
    change eLpNorm _ _ _ = eLpNorm _ _ _
    congr 1
    funext p
    simp [cylinderRescaledMode]
  have hsum : (∑' i, carrierRescaledNorm 0 0 (f i)) < ∞ := by simpa only [hEq] using hs
  simpa only [hEq] using carrierRescaledNorm_tsum_le 0 0 f hsum

set_option maxHeartbeats 2000000 in
/-- On a common Fourier L¹ ball, the Taylor coefficient difference is
measured in Fourier L², with a finite constant independent of the cutoffs.
The differentiated Taylor series uses the same radius reserve as the
original harmonic coefficient construction. -/
theorem modeTaylorSeries_sub_L2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hP : (r : ℝ≥0∞) < P.radius) {f g : ι → ModeDensity} {h d : ℝ≥0∞}
    (hf : ∀ j l, Measurable (f j l)) (hg : ∀ j l, Measurable (g j l))
    (hF : ∀ j, modeSourceNorm 0 1 (f j) ≤ h) (hG : ∀ j, modeSourceNorm 0 1 (g j) ≤ h)
    (hD : ∀ j, modeL2 (f j - g j) ≤ d) (hh : h < ∞) (hd : d < ∞)
    (hfit : 2 * ‖(auxFourierNormalization : ℂ)‖ₑ * ((Fintype.card ι : ℝ≥0∞) * h) ≤
      (r : ℝ≥0∞)) :
    modeL2 (modeTaylorSeries (coordinateTaylorCoefficient P) f -
      modeTaylorSeries (coordinateTaylorCoefficient P) g) ≤
        ((Fintype.card ι : ℝ≥0∞) * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n) * d := by
  let A := ‖(auxFourierNormalization : ℂ)‖ₑ
  let N := (Fintype.card ι : ℝ≥0∞)
  let a := coordinateTaylorCoefficient P
  let T := ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n
  let U (w : TaylorWord ι) := modeTaylorTerm a f w
  let V (w : TaylorWord ι) := modeTaylorTerm a g w
  have hT : T < ∞ := formalTaylorTail_lt_top P hr hP
  have hsmall : A * (N * h) ≤ (r : ℝ≥0∞) :=
    (show A * (N * h) ≤ 2 * A * (N * h) by
      rw [mul_assoc]; exact le_mul_of_one_le_left bot_le (by norm_num)).trans hfit
  have habs {p : ι → ModeDensity} (hp : ∀ j l, Measurable (p j l))
      (hpm : ∀ j, modeSourceNorm 0 1 (p j) ≤ h) :
      ∀ᵐ q ∂phaseFrequencyMeasure, Summable (fun w : TaylorWord ι => ‖modeTaylorTerm a p w q.1 q.2‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    simp_rw [eLpNorm_cylinderMode_L1_eq _ (modeTaylorTerm_measurable a hp _)]
    have hmajor := modeTaylorMajorant_bound 0 a (fun n => ‖P (n+1)‖ₑ) hpm
      (fun n w => coordinateTaylorCoefficient_bound P ⟨n,w⟩) (by simpa using hsmall)
    exact ((ENNReal.tsum_le_tsum (modeTaylorTerm_L1 0 a hp)).trans hmajor).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hh) hT) |>.ne
  have he : (fun q : PhaseFrequency => (modeTaylorSeries a f - modeTaylorSeries a g) q.1 q.2)
      =ᵐ[phaseFrequencyMeasure] fun q => ∑' w, (U w - V w) q.1 q.2 := by
    filter_upwards [habs hf hF, habs hg hG] with q hq hq'
    exact (hq.of_norm.tsum_sub hq'.of_norm).symm
  have hterm (n : ℕ) (w : Fin (n+1) → ι) :
      modeL2 (U ⟨n,w⟩ - V ⟨n,w⟩) ≤ ‖P (n+1)‖ₑ *
        (A^n * ((n+1 : ℕ) : ℝ≥0∞) * h^n * d) := by
    let F := modeMonomial n (fun i => f (w i))
    let G := modeMonomial n (fun i => g (w i))
    have hw : U ⟨n,w⟩ - V ⟨n,w⟩ = fun l k => (a ⟨n,w⟩ : ℂ) * (F-G) l k := by
      funext l k
      simp only [U, V, F, G, modeTaylorTerm, Pi.sub_apply, mul_sub]
    rw [hw, modeL2_const_mul]
    exact mul_le_mul' (coordinateTaylorCoefficient_bound P ⟨n,w⟩)
      (modeMonomial_sub_L2 (fun i => hf (w i)) (fun i => hg (w i))
        (fun i => hF (w i)) (fun i => hG (w i)) (fun i => hD (w i)) hh hd)
  have hsum : (∑' w, modeL2 (U w - V w)) ≤ (N*T)*d := by
    rw [ENNReal.tsum_sigma', mul_comm (N*T), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    refine (ENNReal.tsum_le_tsum (hterm n)).trans ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow]
    change N^(n+1) * (‖P (n+1)‖ₑ * (A^n * ((n+1 : ℕ) : ℝ≥0∞) * h^n * d)) ≤
      d * (N * (‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n))
    have hn : ((n+1 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    have hp : ((n+1 : ℕ) : ℝ≥0∞) * (A^n * (N^n * h^n)) ≤ (r : ℝ≥0∞)^n := by
      refine (mul_le_mul' hn le_rfl).trans ?_
      rw [← mul_pow N h, ← mul_pow, ← mul_pow, ← mul_assoc]
      exact pow_le_pow_left' hfit _
    rw [pow_succ N]
    calc
      _ = d * (N * (‖P (n+1)‖ₑ * (((n+1 : ℕ) : ℝ≥0∞) * (A^n * (N^n * h^n))))) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp))
  change eLpNorm _ _ _ ≤ _
  rw [eLpNorm_congr_ae he]
  exact (modeL2_tsum_le (fun w => U w - V w) (hsum.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hT) hd))).trans hsum

/-- The affine part of the reached configuration cancels exactly between
two cutoff solutions on the same incoming carrier. -/
theorem eLpNorm_configurationSources_sub_eq (s n m : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u v : CylinderReducedState) (j : ReducedComponent)
    (hu : cylinderCut n (u (.inl j)) = u (.inl j))
    (hv : cylinderCut m (v (.inl j)) = v (.inl j)) :
    modeL2 (sourceDensity s (configurationSources s n a u j) -
      sourceDensity s (configurationSources s m a v j)) = ‖u (.inl j) - v (.inl j)‖ₑ := by
  let f := sourceDensity s (configurationSources s n a u j)
  let g := sourceDensity s (configurationSources s m a v j)
  let w := u (.inl j) - v (.inl j)
  have h (l : ℤ) : (f-g) l =ᵐ[volume] fun k => w (l,k) := by
    filter_upwards [sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l,
      sourceDensity_add s (a j) (cylinderCutToSource s m (Or.inl rfl) (v (.inl j))) l,
      cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l,
      cylinderCutToSource_density s m (Or.inl rfl) (v (.inl j)) l,
      cylinder_ae_section (Lp.coeFn_sub (u (.inl j)) (v (.inl j))) l] with k h₁ h₂ h₃ h₄ h₅
    change f l k - g l k = w (l,k)
    change f l k = _ at h₁
    change g l k = _ at h₂
    simp only [Pi.add_apply] at h₁ h₂
    change w (l,k) = _ at h₅
    rw [h₁, h₂, h₃, h₄, hu, hv, h₅, Pi.sub_apply]
    abel
  have hMeas (l : ℤ) : Measurable ((f-g) l) :=
    (sourceDensity_measurable s _ l).sub (sourceDensity_measurable s _ l)
  have hAE : (fun q : PhaseFrequency => (f-g) q.1 q.2) =ᵐ[phaseFrequencyMeasure] ⇑w :=
    cylinder_ae_of_mode hMeas
      (fun _ => (Lp.stronglyMeasurable w).measurable.comp (measurable_const.prodMk measurable_id)) h
  exact (eLpNorm_congr_ae hAE).trans (Lp.enorm_def w).symm

/-- The harmonic Taylor substitution used in the projected equations
inherits the cylindrical L² Lipschitz bound of its Fourier series. -/
theorem modeL2_sourceTaylorSum_sub_le
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) (s : ℕ)
    (A B : ReducedComponent → HarmonicLp 1)
    (hA : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖A‖ₑ) < r)
    (hB : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖B‖ₑ) < r)
    {h d : ℝ≥0∞} (hh : h < ∞) (hd : d < ∞)
    (hF : ∀ j, modeSourceNorm 0 1 (sourceDensity s (A j)) ≤ h)
    (hG : ∀ j, modeSourceNorm 0 1 (sourceDensity s (B j)) ≤ h)
    (hD : ∀ j, modeL2 (sourceDensity s (A j) - sourceDensity s (B j)) ≤ d)
    (hfit : 2 * ‖(auxFourierNormalization : ℂ)‖ₑ *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) :
    let U := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum A
    let V := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum B
    modeL2 (sourceDensity s U - sourceDensity s V) ≤
      ((Fintype.card ReducedComponent : ℝ≥0∞) * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n) * d := by
  intro U V
  let a := coordinateTaylorCoefficient P
  let f (j : ReducedComponent) := sourceDensity s (A j)
  let g (j : ReducedComponent) := sourceDensity s (B j)
  have hf (j l) : Measurable (f j l) := sourceDensity_measurable s (A j) l
  have hg (j l) : Measurable (g j l) := sourceDensity_measurable s (B j) l
  have hU := (sourceTaylorSum_smooth_and_density s P A hr hP hA).2
  have hV := (sourceTaylorSum_smooth_and_density s P B hr hP hB).2
  have hUV (l : ℤ) : (sourceDensity s U - sourceDensity s V) l =ᵐ[volume]
      (modeTaylorSeries a f - modeTaylorSeries a g) l :=
    (hU l).sub (hV l)
  have hMeas (l : ℤ) : Measurable ((sourceDensity s U - sourceDensity s V) l) :=
    (sourceDensity_measurable s U l).sub (sourceDensity_measurable s V l)
  have hMeas' (l : ℤ) : Measurable ((modeTaylorSeries a f - modeTaylorSeries a g) l) :=
    (modeTaylorSeries_measurable a hf l).sub (modeTaylorSeries_measurable a hg l)
  have hEq : modeL2 (sourceDensity s U - sourceDensity s V) =
      modeL2 (modeTaylorSeries a f - modeTaylorSeries a g) :=
    eLpNorm_congr_ae (cylinder_ae_of_mode hMeas hMeas' hUV)
  rw [hEq]
  exact modeTaylorSeries_sub_L2 P hr hP hf hg hF hG hD hh hd hfit

end QG.Scalar.Geometry.AuxiliaryPrice
