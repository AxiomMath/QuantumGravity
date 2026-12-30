import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

/-! Leibniz grouping in the same rescaled envelope derivatives that enter
the physical tame estimates. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private weighted_cutJet_memLp from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private eLpNorm_two_sq_lintegral from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetFourier

/-- An ordered subset of the envelope derivatives, with spatial
directions scaled by the envelope parameter. -/
def carrierRescaledEnvelopeJet (ε : ℝ) {d : ℕ} (I : Fin d → Index)
    (S : Finset (Fin d)) (f : ModeDensity) : ModeDensity := fun l k =>
  (∏ j ∈ S, cylinderEnvelopeEnergySymbol ε (some (I j)) (l,k)) * f l k

theorem carrierRescaledEnvelopeJet_measurable (ε : ℝ) {d : ℕ} (I : Fin d → Index)
    (S : Finset (Fin d)) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (l : ℤ) :
    Measurable (carrierRescaledEnvelopeJet ε I S f l) :=
  (Finset.measurable_prod _ fun j _ => (cylinderEnvelopeEnergySymbol_measurable ε (some (I j))).comp
    (measurable_const.prodMk measurable_id)).mul (hf l)

private theorem cylinderEnvelopeEnergySymbol_some_add (ε : ℝ) (i : Index) (p q : PhaseFrequency) :
    cylinderEnvelopeEnergySymbol ε (some i) (p+q) =
      cylinderEnvelopeEnergySymbol ε (some i) p + cylinderEnvelopeEnergySymbol ε (some i) q := by
  induction i using Fin.cases with
  | zero => exact cylinderEnvelopeSymbol_add 0 p q
  | succ a =>
    change (ε : ℂ) * cylinderEnvelopeSymbol a.succ (p+q) = _
    rw [cylinderEnvelopeSymbol_add, mul_add]
    rfl

private theorem carrierRescaledEnvelopeJet_eq_ordered (ε : ℝ) {d : ℕ} (I : Fin d → Index)
    (S : Finset (Fin d)) (f : ModeDensity) :
    carrierRescaledEnvelopeJet ε I S f =
      cylinderEnvelopeDifferentiated ε (fun j : Fin S.card => some (I ((S.equivFin).symm j))) f := by
  funext l k
  unfold carrierRescaledEnvelopeJet cylinderEnvelopeDifferentiated
  congr 1
  rw [← Finset.prod_attach]
  exact Fintype.prod_equiv S.equivFin _ _ (by simp)

/-- The weighted Fourier Leibniz expansion in terms of the normalized
products priced by physical Plancherel. -/
theorem carrierRescaledEnvelopeJet_normalizedModeProduct_ae {d : ℕ} (ε : ℝ)
    (I : Fin d → Index) {f g : ModeDensity} (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hF : ∀ S : Finset (Fin d), modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S f) < ∞)
    (hG : ∀ S : Finset (Fin d), MemLp (fun p : PhaseFrequency =>
      carrierRescaledEnvelopeJet ε I S g p.1 p.2) 2 phaseFrequencyMeasure) :
    (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I Finset.univ (normalizedModeProduct f g) p.1 p.2)
      =ᵐ[phaseFrequencyMeasure] fun p => ∑ S ∈ Finset.univ.powerset,
        normalizedModeProduct (carrierRescaledEnvelopeJet ε I S f)
          (carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g) p.1 p.2 := by
  classical
  let F (S : Finset (Fin d)) (p : PhaseFrequency) := carrierRescaledEnvelopeJet ε I S f p.1 p.2
  let G (S : Finset (Fin d)) (p : PhaseFrequency) := carrierRescaledEnvelopeJet ε I S g p.1 p.2
  have hFm (S : Finset (Fin d)) : Measurable (F S) := measurable_from_prod_countable_right
    (carrierRescaledEnvelopeJet_measurable ε I S hf)
  have hGm (S : Finset (Fin d)) : Measurable (G S) := measurable_from_prod_countable_right
    (carrierRescaledEnvelopeJet_measurable ε I S hg)
  have hFp (S : Finset (Fin d)) : MemLp (F S) 1 phaseFrequencyMeasure := by
    change eLpNorm (F S) 1 phaseFrequencyMeasure < ∞
    rw [eLpNorm_cylinderMode_L1_eq _ (carrierRescaledEnvelopeJet_measurable ε I S hf)]
    exact hF S
  have hconv := ae_all_iff.mpr (fun S : Finset (Fin d) =>
    cylinderConvolutionRaw_ae_modeProduct (hFm S) (hGm (Finset.univ \ S)) (hFp S) (hG _))
  have hint := ae_all_iff.mpr (fun S : Finset (Fin d) =>
    cylinderConvolutionRaw_exists_ae (hFm S) (hGm (Finset.univ \ S)) (hFp S) (hG _))
  have hbase := cylinderConvolutionRaw_ae_modeProduct (hFm ∅) (hGm ∅) (hFp ∅) (hG ∅)
  filter_upwards [hconv, hint, hbase] with p hp hi hb
  have hconvProd : (∏ i, cylinderEnvelopeEnergySymbol ε (some (I i)) p) *
      modeProduct f g p.1 p.2 = ∑ S ∈ Finset.univ.powerset,
        modeProduct (carrierRescaledEnvelopeJet ε I S f)
          (carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g) p.1 p.2 := by
    simp only [← hp _]
    have hempty (h : ModeDensity) : carrierRescaledEnvelopeJet ε I ∅ h = h := by
      funext l k
      simp [carrierRescaledEnvelopeJet]
    change cylinderConvolutionRaw (fun p => carrierRescaledEnvelopeJet ε I ∅ f p.1 p.2)
      (fun p => carrierRescaledEnvelopeJet ε I ∅ g p.1 p.2) p =
        modeProduct (carrierRescaledEnvelopeJet ε I ∅ f) (carrierRescaledEnvelopeJet ε I ∅ g) p.1 p.2 at hb
    rw [hempty, hempty] at hb
    rw [← hb]
    change (∏ i, cylinderEnvelopeEnergySymbol ε (some (I i)) p) *
        (∫ q, f q.1 q.2 * g (p-q).1 (p-q).2 ∂phaseFrequencyMeasure) =
      ∑ S ∈ Finset.univ.powerset, ∫ q, F S q * G (Finset.univ \ S) (p-q) ∂phaseFrequencyMeasure
    have hInt (S : Finset (Fin d)) :
        Integrable (fun q => F S q * G (Finset.univ \ S) (p-q)) phaseFrequencyMeasure := hi S
    rw [← integral_const_mul, ← integral_finsetSum _ (fun S _ => hInt S)]
    apply integral_congr_ae
    refine Eventually.of_forall fun q => ?_
    have hadd (i : Fin d) : cylinderEnvelopeEnergySymbol ε (some (I i)) p =
        cylinderEnvelopeEnergySymbol ε (some (I i)) q + cylinderEnvelopeEnergySymbol ε (some (I i)) (p-q) := by
      rw [← cylinderEnvelopeEnergySymbol_some_add, show q + (p-q) = p by abel]
    simp only [hadd, Finset.prod_add, Finset.sum_mul, F, G, carrierRescaledEnvelopeJet]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp only [carrierRescaledEnvelopeJet, normalizedModeProduct]
  rw [← Finset.mul_sum, mul_left_comm, hconvProd]

/-- The full differentiated quadratic rate product has the same tame
price as the physical split estimates, summed over differentiation slots. -/
theorem eLpNorm_carrierRescaledEnvelopeJet_cutRateProduct_le
    (n : ℕ) (v w : CylinderL2) (ε : ℝ) {d r : ℕ} (hpos : 0 < d) (hd : d ≤ 2*r) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w)) (I : Fin d → Index) :
    let f := carrierCutJetDensity n v
    let g := carrierCutJetDensity n w
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    eLpNorm (fun p : PhaseFrequency =>
      carrierRescaledEnvelopeJet ε I Finset.univ (normalizedModeProduct f g) p.1 p.2) 2 phaseFrequencyMeasure ≤
      (2 : ℝ≥0∞)^d * ENNReal.ofReal
        (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2) * (Bv * Ew + Ev * Bw)) := by
  classical
  intro f g Ev Ew
  have hf := carrierCutJetDensity_measurable n v
  have hg := carrierCutJetDensity_measurable n w
  have hF (S : Finset (Fin d)) : modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S f) < ∞ := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    exact (carrierCutJet_sourcePrices_finite n v ε 0 _).1
  have hG (S : Finset (Fin d)) : MemLp (fun p : PhaseFrequency =>
      carrierRescaledEnvelopeJet ε I S g p.1 p.2) 2 phaseFrequencyMeasure := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    let v := cylinderEnvelopeDifferentiated ε (fun j : Fin S.card => some (I (S.equivFin.symm j))) g
    have he : cylinderWeightedMode 0 v = fun p => v p.1 p.2 := by
      funext p
      simp [cylinderWeightedMode]
    rw [← he]
    exact weighted_cutJet_memLp n w ε 0 _
  rw [eLpNorm_congr_ae (carrierRescaledEnvelopeJet_normalizedModeProduct_ae ε I hf hg hF hG)]
  let T (S : Finset (Fin d)) (p : PhaseFrequency) :=
    normalizedModeProduct (carrierRescaledEnvelopeJet ε I S f)
      (carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g) p.1 p.2
  let D := ENNReal.ofReal
    (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2) * (Bv * Ew + Ev * Bw))
  have hsplit (S : Finset (Fin d)) : eLpNorm (T S) 2 phaseFrequencyMeasure ≤ D := by
    have hcard : S.card + (Finset.univ \ S).card = d := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      have h := Finset.card_le_univ S
      rw [Fintype.card_fin] at h
      omega
    unfold T
    rw [carrierRescaledEnvelopeJet_eq_ordered, carrierRescaledEnvelopeJet_eq_ordered]
    unfold D
    simpa only [hcard, Function.comp_def, f, g, Ev, Ew] using eLpNorm_normalizedModeProduct_cutOrderedJets_le_of_order n v w ε
      (r := r) (by rwa [hcard]) (by rwa [hcard]) hBv hBw hv hw hvr hwr
      (fun j : Fin S.card => I (S.equivFin.symm j))
      (fun j : Fin (Finset.univ \ S).card => I ((Finset.univ \ S).equivFin.symm j))
  have hnorm : eLpNorm (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, T S) 2 phaseFrequencyMeasure ≤
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, D :=
    (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun S _ => hsplit S)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hnorm
  change eLpNorm (fun p => ∑ S ∈ Finset.univ.powerset, T S p) 2 phaseFrequencyMeasure ≤ _
  rw [show (fun p => ∑ S ∈ Finset.univ.powerset, T S p) = ∑ S ∈ Finset.univ.powerset, T S by
    funext p
    exact (Finset.sum_apply _ _ _).symm]
  exact hnorm

private theorem eLpNorm_cylinderRescaledMode_sq_eq_frequency_jets (ε : ℝ) (r : ℕ)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε r f) 2 phaseFrequencyMeasure ^ 2 =
      ∑ I : Fin (2*r) → Option Index,
        eLpNorm (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε I f p.1 p.2)
          2 phaseFrequencyMeasure ^ 2 := by
  have hJetMeas (I : Fin (2*r) → Option Index) :
      Measurable (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε I f p.1 p.2) :=
    measurable_from_prod_countable_right (cylinderEnvelopeDifferentiated_measurable ε I hf)
  simp_rw [eLpNorm_two_sq_lintegral phaseFrequencyMeasure (hJetMeas _).aestronglyMeasurable]
  rw [eLpNorm_two_sq_lintegral phaseFrequencyMeasure (cylinderRescaledMode_measurable ε r hf).aestronglyMeasurable]
  simp only [cylinderEnvelopeDifferentiated]
  rw [← lintegral_cylinderEnvelopeEnergyJet (2*r) ε (measurable_from_prod_countable_right hf)]
  apply lintegral_congr
  intro p
  congr 1
  simp only [cylinderRescaledMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2) ^ r),
    mul_pow, ← pow_mul, Nat.mul_comm]

private theorem cylinderEnvelopeDifferentiated_eq_selected (ε : ℝ) {d : ℕ}
    (I : Fin d → Option Index) (f : ModeDensity) :
    let S := Finset.univ.filter (fun j => (I j).isSome)
    let K (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
    cylinderEnvelopeDifferentiated ε I f = carrierRescaledEnvelopeJet ε K Finset.univ f := by
  intro S K
  let L (j : Fin d) := (I j).getD 0
  have he : cylinderEnvelopeDifferentiated ε I f = carrierRescaledEnvelopeJet ε L S f := by
    funext l k
    unfold cylinderEnvelopeDifferentiated carrierRescaledEnvelopeJet
    congr 1
    rw [show S = Finset.univ.filter (fun j => (I j).isSome) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    cases h : I j <;> simp [L, h, cylinderEnvelopeEnergySymbol]
  rw [he, carrierRescaledEnvelopeJet_eq_ordered]
  rfl

/-- The full quadratic product of the reached rates is tame in the
rescaled Fourier norm. The numerical constant depends only on the
derivative order, and the low factors are the physical real suprema. -/
theorem eLpNorm_cylinderRescaledMode_cutRateProduct_le
    (n : ℕ) (v w : CylinderL2) (ε : ℝ) (r : ℕ) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w)) :
    let f := carrierCutJetDensity n v
    let g := carrierCutJetDensity n w
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let L := max 1 (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2))
    eLpNorm (cylinderRescaledMode ε r (normalizedModeProduct f g)) 2 phaseFrequencyMeasure ≤
      (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) * ENNReal.ofReal (L * (Bv * Ew + Ev * Bw)) := by
  classical
  intro f g Ev Ew L
  let H := normalizedModeProduct f g
  let C := (2 : ℝ≥0∞)^(2*r) * ENNReal.ofReal (L * (Bv * Ew + Ev * Bw))
  have hE : 0 ≤ Bv * Ew + Ev * Bw := by dsimp [Ev, Ew]; positivity
  have hB (I : Fin (2*r) → Option Index) :
      eLpNorm (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε I H p.1 p.2)
        2 phaseFrequencyMeasure ≤ C := by
    let S := Finset.univ.filter (fun j => (I j).isSome)
    let K (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
    have hK : cylinderEnvelopeDifferentiated ε I H = carrierRescaledEnvelopeJet ε K Finset.univ H :=
      cylinderEnvelopeDifferentiated_eq_selected ε I H
    have hS : S.card ≤ 2*r := by simpa using Finset.card_le_univ S
    rw [hK]
    by_cases hpos : 0 < S.card
    · refine (eLpNorm_carrierRescaledEnvelopeJet_cutRateProduct_le n v w ε hpos hS hBv hBw hv hw hvr hwr K).trans ?_
      apply mul_le_mul' (pow_le_pow_right' (by norm_num) hS)
      apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right _ hE)
      refine (Real.exp_le_exp.mpr ?_).trans (le_max_right _ _)
      have hd : (S.card : ℝ) ≤ ((2*r : ℕ) : ℝ) := by exact_mod_cast hS
      have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast hpos
      exact mul_le_mul (Real.log_le_log (by positivity) (by linarith only [hd]))
        (pow_le_pow_left₀ (by positivity) hd _) (sq_nonneg _)
        (Real.log_nonneg (by linarith only [hd, hn]))
    · have hzero : S.card = 0 := by omega
      have hId : carrierRescaledEnvelopeJet ε K Finset.univ H = H := by
        funext l k
        have hEmpty : IsEmpty (Fin S.card) := by simp [hzero]
        simp [carrierRescaledEnvelopeJet, Finset.univ_eq_empty]
      rw [hId]
      refine (eLpNorm_normalizedModeProduct_cutRate_le n v w ε r hBv hv hvr hwr).trans ?_
      have hL : 1 ≤ L := le_max_left _ _
      calc
        ENNReal.ofReal (Bv * Ew) ≤ ENNReal.ofReal (Bv * Ew + Ev * Bw) :=
          ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by dsimp [Ev]; positivity))
        _ ≤ ENNReal.ofReal (L * (Bv * Ew + Ev * Bw)) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hE hL)
        _ ≤ C := le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
  change eLpNorm (cylinderRescaledMode ε r H) 2 phaseFrequencyMeasure ≤ _
  rw [mul_assoc]
  change _ ≤ (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * C
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, eLpNorm_cylinderRescaledMode_sq_eq_frequency_jets ε r
    (normalizedModeProduct_measurable (carrierCutJetDensity_measurable n v) (carrierCutJetDensity_measurable n w))]
  refine (Finset.sum_le_sum fun I _ => pow_le_pow_left' (hB I) 2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_pow (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) C]
  apply mul_le_mul' _ le_rfl
  have hcard : 0 < Fintype.card (Fin (2*r) → Option Index) := Fintype.card_pos
  have hcast : (1 : ℝ≥0∞) ≤ (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) := by exact_mod_cast hcard
  simpa only [pow_one] using (pow_le_pow_right' hcast (by decide : 1 ≤ (2 : ℕ)))

end QG.Scalar.Geometry.AuxiliaryPrice
