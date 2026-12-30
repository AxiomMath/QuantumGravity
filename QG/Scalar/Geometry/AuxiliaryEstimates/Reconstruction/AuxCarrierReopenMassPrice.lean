import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSliceCharge
import QG.Scalar.Geometry.Dirichlet.PerturbSmooth
import QG.Scalar.Geometry.Dirichlet.RateExpansion

/-! Comparison of the unit-lapse bulk masses on the old and changed slices. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical.ProperChange

def flatBulkCoords : ValueCoordinates := (fun i j => kr i j, 0, 0)

private theorem bulkCoefficient_prices (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ u v : ValueCoordinates,
        u ∈ Metric.ball flatBulkCoords r → v ∈ Metric.ball flatBulkCoords r →
        ∀ i j : RateIndex,
          ‖rateEntry c (DensityValues.ofCoords u) i j‖ ≤ K ∧
          ‖rateEntry c (DensityValues.ofCoords v) i j -
              rateEntry c (DensityValues.ofCoords u) i j‖ ≤ K * ‖v - u‖ := by
  have hmat : (DensityValues.ofCoords flatBulkCoords).metric = 1 := by
    ext i j
    simp [DensityValues.ofCoords, flatBulkCoords, Matrix.one_apply, kr]
  have hpos : 0 < (DensityValues.ofCoords flatBulkCoords).metric.det := by
    simp [hmat]
  let f (v : ValueCoordinates) (i j : RateIndex) := rateEntry c (DensityValues.ofCoords v) i j
  have hs : ContDiffAt ℝ 1 f flatBulkCoords := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    have hH : DensityValuesSmoothAt DensityValues.ofCoords 1 flatBulkCoords := by
      constructor
      · intro k l
        exact ((contDiff_apply ℝ ℝ l).comp ((contDiff_apply ℝ _ k).comp contDiff_fst)).contDiffAt
      · exact (contDiff_fst.comp contDiff_snd).contDiffAt
      · intro k
        exact ((contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_snd)).contDiffAt
    have hD (k : RateIndex) : DensityRatesSmoothAt
        (fun _ : ValueCoordinates => rateBasis k) 1 flatBulkCoords := by
      constructor <;> intros <;> exact contDiffAt_const
    exact densityRatePair_smooth c hH (hD i) (hD j) hpos
  obtain ⟨L, s, hsN, hLip⟩ := hs.exists_lipschitzOnWith
  obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.mp hsN
  let K := ‖f flatBulkCoords‖ + L
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hzero : flatBulkCoords ∈ s := hSub (Metric.mem_ball_self hε)
  have hwithin {u : ValueCoordinates} (hu : u ∈ Metric.ball flatBulkCoords r) :
      u ∈ s := hSub (Metric.ball_subset_ball (min_le_left _ _) hu)
  refine ⟨r,K,hr,by positivity,fun u v hu hv i j => ⟨?_,?_⟩⟩
  · have h := hLip.norm_sub_le (hwithin hu) hzero
    have hu' : ‖u - flatBulkCoords‖ ≤ 1 :=
      (dist_eq_norm u flatBulkCoords ▸ (Metric.mem_ball.mp hu).le).trans (min_le_right _ _)
    have hb : ‖f u - f flatBulkCoords‖ ≤ (L : ℝ) := h.trans
      ((mul_le_mul_of_nonneg_left hu' L.coe_nonneg).trans_eq (mul_one _))
    have ha := norm_le_pi_norm (f u i) j |>.trans (norm_le_pi_norm (f u) i)
    refine ha.trans ?_
    calc
      ‖f u‖ = ‖f u - f flatBulkCoords + f flatBulkCoords‖ := by rw [sub_add_cancel]
      _ ≤ ‖f u - f flatBulkCoords‖ + ‖f flatBulkCoords‖ := norm_add_le _ _
      _ ≤ K := by dsimp only [K]; linarith
  · have ha := (norm_le_pi_norm ((f v - f u) i) j).trans (norm_le_pi_norm (f v - f u) i)
    refine ha.trans ((hLip.norm_sub_le (hwithin hv) (hwithin hu)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)

private theorem coefficient_product_price {b f g : Function3} {B X Y : ℝ}
    (hB : 0 ≤ B) (hb : AEStronglyMeasurable b volume) (hbB : ∀ x, ‖b x‖ ≤ B)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfX : lpNorm f 2 volume ≤ X) (hgY : lpNorm g 2 volume ≤ Y) :
    Integrable (fun x => b x * f x * g x) ∧
      |∫ x, b x * f x * g x| ≤ B * X * Y := by
  have hTop := memLp_top_of_bound hb B (.of_forall hbB)
  have hnorm : lpNorm b ∞ volume ≤ B := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hb, ← ENNReal.toReal_ofReal hB]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound (.of_forall hbB))
  have h := spatial_holder_grad_grad hTop hf hg
  refine ⟨h.1,h.2.trans ?_⟩
  exact mul_le_mul (mul_le_mul hnorm hfX lpNorm_nonneg hB) hgY lpNorm_nonneg
    (mul_nonneg hB (lpNorm_nonneg.trans hfX))

private theorem integral_sum_abs_bound {ι : Type*} [Fintype ι] {f : ι → Function3} {B : ℝ}
    (hi : ∀ i, Integrable (f i)) (hb : ∀ i, |∫ x, f i x| ≤ B) :
    Integrable (fun x => ∑ i, f i x) ∧ |∫ x, ∑ i, f i x| ≤ Fintype.card ι * B := by
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hb i)

/-- On a fixed near-flat band the old and changed physical bulk terms
are integrable. The mass difference is priced by the spatial L² rate
change and the uniform change of the actual spatial metric. -/
theorem exists_reopened_bulk_mass_price (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (H₀ H₁ : Space3 → DensityValues) (D₀ D₁ : Space3 → DensityRates)
        {T₀ T₁ Δ ε : ℝ},
        let u := fun x => (noShiftValues (H₀ x) 0).coords
        let v := fun x => (noShiftValues (H₁ x) 0).coords
        let d := fun i x => (noShiftRates (D₀ x) 0).entry i
        let e := fun i x => (noShiftRates (D₁ x) 0).entry i
        0 ≤ ε → Continuous u → Continuous v →
        (∀ x, u x ∈ Metric.ball flatBulkCoords r ∧ v x ∈ Metric.ball flatBulkCoords r) →
        (∀ x, ‖v x - u x‖ ≤ ε) →
        (∀ i, MemLp (d i) 2 volume ∧ lpNorm (d i) 2 volume ≤ T₀) →
        (∀ i, MemLp (e i) 2 volume ∧ lpNorm (e i) 2 volume ≤ T₁) →
        (∀ i, lpNorm (e i - d i) 2 volume ≤ Δ) →
        Integrable (fun x => canonicalBulkPart c (H₀ x) (D₀ x)) ∧
        Integrable (fun x => canonicalBulkPart c (H₁ x) (D₁ x)) ∧
        |(∫ x, canonicalBulkPart c (H₁ x) (D₁ x)) -
          (∫ x, canonicalBulkPart c (H₀ x) (D₀ x))| ≤
          K * (ε * T₀ ^ 2 + Δ * (T₁ + T₀)) := by
  obtain ⟨r,K,hr,hK,hB⟩ := bulkCoefficient_prices c
  let n := (Fintype.card RateIndex : ℝ)
  refine ⟨r,n ^ 2 * K,hr,by positivity,?_⟩
  intro H₀ H₁ D₀ D₁ T₀ T₁ Δ ε u v d e hε hu hv hNear hClose hd he hΔ
  let a (i j : RateIndex) (x : Space3) := rateEntry c (noShiftValues (H₀ x) 0) i j
  let b (i j : RateIndex) (x : Space3) := rateEntry c (noShiftValues (H₁ x) 0) i j
  have hc (f : Space3 → ValueCoordinates) (hf : Continuous f)
      (hNear : ∀ x, f x ∈ Metric.ball flatBulkCoords r) (i j : RateIndex) :
      Continuous (fun x => rateEntry c (DensityValues.ofCoords (f x)) i j) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := hNear x
    have hL : ContinuousWithinAt (fun z => rateEntry c (DensityValues.ofCoords z) i j)
        (Metric.ball flatBulkCoords r) (f x) := by
      refine (show LipschitzOnWith ⟨K,hK⟩ (fun z => rateEntry c (DensityValues.ofCoords z) i j)
        (Metric.ball flatBulkCoords r) from ?_).continuousOn _ h
      apply LipschitzOnWith.of_dist_le_mul
      intro w hw z hz
      rw [dist_eq_norm, dist_eq_norm]
      exact (hB z w hz hw i j).2
    exact (hL.continuousAt ((Metric.isOpen_ball).mem_nhds h)).comp hf.continuousAt
  have ha (i j) : Continuous (a i j) := hc u hu (fun x => (hNear x).1) i j
  have hb (i j) : Continuous (b i j) := hc v hv (fun x => (hNear x).2) i j
  have haK (i j x) : ‖a i j x‖ ≤ K := (hB _ _ (hNear x).1 (hNear x).1 i j).1
  have hbK (i j x) : ‖b i j x‖ ≤ K := (hB _ _ (hNear x).2 (hNear x).2 i j).1
  have hbaK (i j x) : ‖b i j x - a i j x‖ ≤ K * ε :=
    (hB _ _ (hNear x).1 (hNear x).2 i j).2.trans (mul_le_mul_of_nonneg_left (hClose x) hK)
  let f (i j : RateIndex) (x : Space3) := a i j x * d i x * d j x
  let g (i j : RateIndex) (x : Space3) := b i j x * e i x * e j x
  have hf (i j) : Integrable (f i j) :=
    (coefficient_product_price hK (ha i j).aestronglyMeasurable (haK i j)
      (hd i).1 (hd j).1 (hd i).2 (hd j).2).1
  have hg (i j) : Integrable (g i j) :=
    (coefficient_product_price hK (hb i j).aestronglyMeasurable (hbK i j)
      (he i).1 (he j).1 (he i).2 (he j).2).1
  have hRow (i j) : |∫ x, (g i j - f i j) x| ≤
      K * (ε * T₀ ^ 2 + Δ * (T₁ + T₀)) := by
    let F (x : Space3) := (b i j x - a i j x) * d i x * d j x
    let G (x : Space3) := b i j x * (e i x - d i x) * e j x
    let J (x : Space3) := b i j x * d i x * (e j x - d j x)
    have hF : Integrable F ∧ |∫ x, F x| ≤ K * ε * T₀ * T₀ :=
      coefficient_product_price (mul_nonneg hK hε)
        ((hb i j).sub (ha i j)).aestronglyMeasurable (hbaK i j)
        (hd i).1 (hd j).1 (hd i).2 (hd j).2
    have hG : Integrable G ∧ |∫ x, G x| ≤ K * Δ * T₁ :=
      coefficient_product_price hK (hb i j).aestronglyMeasurable (hbK i j)
        ((he i).1.sub (hd i).1) (he j).1 (hΔ i) (he j).2
    have hJ : Integrable J ∧ |∫ x, J x| ≤ K * T₀ * Δ :=
      coefficient_product_price hK (hb i j).aestronglyMeasurable (hbK i j)
        (hd i).1 ((he j).1.sub (hd j).1) (hd i).2 (hΔ j)
    have hE : g i j - f i j = F + G + J := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, f, g, F, G, J]
      ring
    change |∫ x, (g i j - f i j) x| ≤ _
    rw [hE]
    change |∫ x, (F + G) x + J x| ≤ _
    rw [integral_add (hF.1.add hG.1) hJ.1]
    change |(∫ x, F x + G x) + ∫ x, J x| ≤ _
    rw [integral_add hF.1 hG.1]
    calc
      _ ≤ (|∫ x, F x| + |∫ x, G x|) + |∫ x, J x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K * ε * T₀ * T₀ + K * Δ * T₁ + K * T₀ * Δ :=
        add_le_add (add_le_add hF.2 hG.2) hJ.2
      _ = _ := by ring
  have hSum (i : RateIndex) := integral_sum_abs_bound (fun j => (hg i j).sub (hf i j)) (hRow i)
  have hAll := integral_sum_abs_bound (fun i => (hSum i).1) (fun i => (hSum i).2)
  have hfI : Integrable (fun x => ∑ i, ∑ j, f i j x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j
  have hgI : Integrable (fun x => ∑ i, ∑ j, g i j x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j
  simp_rw [canonicalBulkPart, densityRatePair_expand]
  change Integrable (fun x => ∑ i, ∑ j, f i j x) ∧
    Integrable (fun x => ∑ i, ∑ j, g i j x) ∧
    |(∫ x, ∑ i, ∑ j, g i j x) - (∫ x, ∑ i, ∑ j, f i j x)| ≤ _
  refine ⟨hfI,hgI,?_⟩
  rw [← integral_sub hgI hfI]
  simp only [← Finset.sum_sub_distrib] at *
  exact hAll.2.trans_eq (by dsimp only [n]; ring)

end QG.Scalar.Geometry.AuxiliaryPrice
