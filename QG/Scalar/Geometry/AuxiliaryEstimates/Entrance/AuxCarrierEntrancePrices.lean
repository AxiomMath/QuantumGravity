import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCharge
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFiniteSlabSourceBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp

/-! Physical L² rate estimates and translation charge bounds on the original entrance. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM QG.Geometry.SpatialSimilarity
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open private scaledMode_memLp_two from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp

/-- Absolute mode mass controls the physical L² norm with the unitary normalization. -/
theorem evalMode_eLpNorm_le {s : ℕ} (Q t : ℝ) {b : ModeDensity}
    (hb : ∀ l, Measurable (b l)) (h₁ : modeSourceNorm s 1 b < ∞)
    (h₂ : modeSourceNorm s 2 b < ∞) : eLpNorm (evalMode Q b t) 2 volume ≤ modeSourceNorm s 2 b := by
  let μ : Measure Space3 := volume
  let f (l : ℤ) (x : Space3) := (auxFourierNormalization : ℂ) * auxFourierMode Q b t x l
  have hsum₂ : (∑' l, eLpNorm (b l) 2 μ) < ∞ := by
    have hzero := (modeSourceNorm_order_mono (Nat.zero_le s) 2 b).trans_lt h₂
    have he (l : ℤ) : weightedMode 0 b l = b l := by funext x; simp [weightedMode, auxModeWeight]
    simpa only [modeSourceNorm, he] using hzero
  obtain ⟨hint, _⟩ := modeSourceNorm_L1_integrable (fun l => (hb l).aestronglyMeasurable) h₁
  have hLm (l : ℤ) : MemLp (b l) 2 μ :=
    (ENNReal.le_tsum l).trans_lt hsum₂
  have hFm (l : ℤ) := scaledMode_memLp_two Q t l (hint l) (hLm l)
  let L (l : ℤ) : Lp ℂ 2 μ := (hFm l).1.toLp (f l)
  have hL (l : ℤ) : ‖L l‖ₑ = eLpNorm (b l) 2 μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (hFm l).1.coeFn_toLp]
    exact (hFm l).2
  have hs : (∑' l, ‖L l‖ₑ) ≠ ∞ := by simp_rw [hL]; exact hsum₂.ne
  have he (l : ℤ) : weightedMode 0 b l = b l := by
    funext x
    simp [weightedMode, auxModeWeight]
  have hnorm := modeSourceNorm_order_mono (Nat.zero_le s) 2 b
  simp only [modeSourceNorm, he] at hnorm
  have hAE : (⇑(∑' l, L l) : Space3 → ℂ) =ᵐ[μ] evalMode Q b t := by
    have hAE : ∀ᵐ x ∂μ, ∀ l, L l x = f l x := ae_all_iff.mpr fun l => (hFm l).1.coeFn_toLp
    filter_upwards [Lp.coeFn_tsum hs, hAE] with x hx hf
    rw [hx]
    change (∑' l, L l x) = (auxFourierNormalization : ℂ) * ∑' l, auxFourierMode Q b t x l
    simp_rw [hf, f, tsum_mul_left]
  rw [← eLpNorm_congr_ae hAE, ← Lp.enorm_def]
  apply (enorm_tsum_le_tsum_enorm (f := L)).trans
  simpa only [hL, modeSourceNorm] using hnorm


/-- The Fourier rate price on the original graph transfers to each physical
rate at every phase. -/
theorem initialCarrier_rate_eLpNorm_le {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    {c : Constants} {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (t : ℝ) {y : Amp} (hy : SmoothEnergy y)
    (hread : ∀ j, position y j = alongCarrier Q t (u.q j) ∧ velocity y j = alongCarrier Q t (u.p j))
    (i : RateIndex) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    let D := fun x => (baseDensityRates c y a x).entry i
    MemLp D 2 volume ∧
      eLpNorm D 2 volume ≤
        freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) + affineRateConstant * ‖z‖ₑ := by
  dsimp only
  let f := affineCarrierRates s (carrierFreeRates c Q u) z i
  let N := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) + affineRateConstant * ‖z‖ₑ
  have hN : N < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩
  obtain ⟨_, h₁, h₂⟩ := CarrierInput_freeBudgets hs c hu
  have hPrice₁ : modeSourceNorm s 1 f ≤ N :=
    (affineCarrierRates_bound z i (Or.inl rfl)).trans (add_le_add (h₁ i) le_rfl)
  have hPrice₂ : modeSourceNorm s 2 f ≤ N :=
    (affineCarrierRates_bound z i (Or.inr rfl)).trans (add_le_add (h₂ i) le_rfl)
  have hMeas := affineCarrierRates_measurable (s := s) (carrierFreeRates_measurable c Q u) z i
  have he (x : Space3) := (evalMode_initialCarrier_affineSource hs₁ hs c hu hz t
    hy hread x).2 i
  have hf : MemLp (evalMode Q f t) 2 volume :=
    evalMode_memLp_two Q t hMeas (hPrice₁.trans_lt hN) (hPrice₂.trans_lt hN)
  have hEq : Complex.re ∘ evalMode Q f t =
      fun x => (baseDensityRates c y (reconstructedAux Q (fun j => graphDensity s (z j)) t) x).entry i := by
    funext x
    exact congrArg Complex.re (he x)
  have hD := evalMode_re_memLp_two hf
  rw [hEq] at hD
  refine ⟨hD, ?_⟩
  calc
    _ = eLpNorm (evalMode Q f t) 2 volume := by
      apply eLpNorm_congr_norm_ae hD.aestronglyMeasurable hf.aestronglyMeasurable
      exact .of_forall fun x => by rw [he x, Complex.norm_real]
    _ ≤ modeSourceNorm s 2 f := evalMode_eLpNorm_le Q t hMeas (hPrice₁.trans_lt hN) (hPrice₂.trans_lt hN)
    _ ≤ N := hPrice₂

theorem CarrierEntranceSlice.translation_surface_limit
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t : ℝ) (i : Axis) :
    Tendsto (fun r => -2 * surfaceFlux (momentumVector (Lab.sliceMetric (E.development t) (-1))
        (Lab.sliceMomentum c (E.development t) (-1)) i) r) atTop
      (𝓝 (-(∫ x, entranceTranslationDensity c (E.amplitude t) (a t) i x))) :=
  (E.slice t).translation_surface_limit i

theorem CarrierEntranceSlice.rate_lpNorm_le {c : Constants} {S Q B L : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) (hB : 0 ≤ B) (hS : 1 ≤ S) (hμ : weakScale S ≤ 1) (hL : 0 ≤ L)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (hzPrice : ‖z‖ ≤ L * weakScale S ^ 2)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (i : RateIndex) :
    let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
    let D := fun x => (baseDensityRates c (E.amplitude t) a x).entry i
    MemLp D 2 volume ∧
      lpNorm D 2 volume ≤
        ((freeCarrierConstant c).toReal * B + affineRateConstant.toReal * L) * weakScale S := by
  dsimp only
  obtain ⟨hm,hp⟩ := initialCarrier_rate_eLpNorm_le (by decide) le_rfl hu hz t
    (E.slice t).smooth (E.data t) i
  refine ⟨hm, ?_⟩
  have hμ₀ := weakScale_nonneg hS
  have hν : ‖z‖ ≤ L * weakScale S := hzPrice.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hμ₀ (sub_nonneg.mpr hμ)]) hL)
  have hfinite : freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
      affineRateConstant * ‖z‖ₑ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩
  have h := ENNReal.toReal_mono hfinite.ne hp
  rw [toReal_eLpNorm, ENNReal.toReal_add
       (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top).ne
       (ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top).ne,
       ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hB hμ₀),
       toReal_enorm] at h
  exact h.trans (by
    rw [add_mul, mul_assoc, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hν ENNReal.toReal_nonneg))

private theorem integral_sum_abs_le {ι : Type*} [Fintype ι] {f : ι → Function3} {K : ℝ}
    (hf : ∀ i, Integrable (f i)) (hK : ∀ i, |∫ x, f i x| ≤ K) :
    |∫ x, ∑ i, f i x| ≤ (Fintype.card ι : ℝ) * K := by
  rw [integral_finsetSum _ (fun i _ => hf i)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hK i))

private theorem integral_product_le {f g : Function3} {T : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfT : lpNorm f 2 volume ≤ T) (hgT : lpNorm g 2 volume ≤ T) :
    Integrable (fun x => f x * g x) ∧ |∫ x, f x * g x| ≤ T ^ 2 := by
  obtain ⟨hInt,h⟩ := spatial_holder_pair hf hg
  exact ⟨hInt, h.trans (by
    rw [pow_two]
    exact mul_le_mul hfT hgT lpNorm_nonneg (lpNorm_nonneg.trans hfT))⟩

theorem entranceTranslationDensity_integral_le {c : Constants} {y : Amp} {a : Aux} {T : ℝ}
    (hD : ∀ j, MemLp (fun x => (baseDensityRates c y a x).entry j) 2 volume ∧
      lpNorm (fun x => (baseDensityRates c y a x).entry j) 2 volume ≤ T) (i : Axis) :
    |∫ x, entranceTranslationDensity c y a i x| ≤ 10 * T ^ 2 := by
  let D : RateIndex → Function3 := fun j x => (baseDensityRates c y a x).entry j
  let p := D (.inr (.inr (.inl ())))
  let d := D (.inr (.inr (.inr (.inl i))))
  let f (k l : Axis) : Function3 := fun x => D (.inr (.inl (k,l))) x * D (.inl (i,k,l)) x
  have hS : Integrable (fun x => p x * d x) ∧ |∫ x, p x * d x| ≤ T ^ 2 :=
    integral_product_le (hD _).1 (hD _).1 (hD _).2 (hD _).2
  have hF (k l : Axis) : Integrable (f k l) ∧ |∫ x, f k l x| ≤ T ^ 2 :=
    integral_product_le (hD _).1 (hD _).1 (hD _).2 (hD _).2
  have hRow (k : Axis) := integral_sum_abs_le (fun l => (hF k l).1) (fun l => (hF k l).2)
  have hSum := integral_sum_abs_le
    (fun k => integrable_finsetSum _ fun l _ => (hF k l).1) hRow
  change |∫ x, p x * d x + ∑ k, ∑ l, f k l x| ≤ _
  rw [integral_add hS.1 (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hF k l).1)]
  exact (abs_add_le _ _).trans ((add_le_add hS.2 hSum).trans_eq (by
    norm_num [Axis]
    ring))

/-- Every coordinate momentum of the original entrance has a uniform
quadratic bound, with the constant independent of frequency and phase. -/
theorem CarrierEntranceSlice.translation_weakScale_le
    {c : Constants} {S Q B L : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) (hB : 0 ≤ B) (hS : 1 ≤ S) (hμ : weakScale S ≤ 1) (hL : 0 ≤ L)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (hzPrice : ‖z‖ ≤ L * weakScale S ^ 2)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (i : Axis) :
    let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
    |-(∫ x, entranceTranslationDensity c (E.amplitude t) a i x)| ≤
      (10 * ((freeCarrierConstant c).toReal * B + affineRateConstant.toReal * L) ^ 2) * weakScale S ^ 2 := by
  dsimp only
  rw [abs_neg]
  exact (entranceTranslationDensity_integral_le (E.rate_lpNorm_le hu hB hS hμ hL hz hzPrice t)
    i).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
