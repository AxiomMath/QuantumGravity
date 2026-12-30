import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutatorLimit

/-! The complete ordinary-envelope commutator, with the principal term
removed and the remaining products priced in physical L². -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledEnvelopeJet_eq_ordered from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private measurable_cylinderL2_density from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
open private cylinderWeightedMode_measurable_of_pair from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail

set_option maxHeartbeats 2100000

private theorem eLpNorm_cylinderWeightedMode_orderedJet_le {ε : ℝ} (hε : |ε| ≤ 1)
    {d q m : ℕ} (hd : 2*q + d ≤ 2*m) (I : Fin d → Option Index)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderWeightedMode q (cylinderEnvelopeDifferentiated ε I f)) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderWeightedMode m f) 2 phaseFrequencyMeasure := by
  refine eLpNorm_mono (cylinderWeightedMode_measurable_of_pair q
    (f := fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε I f p.1 p.2)
    (measurable_from_prod_countable_right
      (cylinderEnvelopeDifferentiated_measurable ε I hf))).aestronglyMeasurable fun p => ?_
  let A : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  let B : ℝ := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖]
  have hAB : A ≤ B := by
    have he : ε^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hε
    dsimp [A, B]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖p.2‖)]
  have hJ : ‖cylinderEnvelopeDifferentiated ε I f p.1 p.2‖^2 ≤ A^d * ‖f p.1 p.2‖^2 := by
    change ‖(∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * f p.1 p.2‖^2 ≤ _
    rw [← sum_norm_sq_cylinderEnvelopeEnergyJet]
    exact Finset.single_le_sum (f := fun J : Fin d → Option Index =>
      ‖(∏ j, cylinderEnvelopeEnergySymbol ε (J j) p) * f p.1 p.2‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(B^q : ℝ) • cylinderEnvelopeDifferentiated ε I f p.1 p.2‖^2 ≤
    ‖(B^m : ℝ) • f p.1 p.2‖^2
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hB) _),
    mul_pow, ← pow_mul]
  calc
    _ ≤ B^(q*2) * (B^d * ‖f p.1 p.2‖^2) := mul_le_mul_of_nonneg_left
      (hJ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hAB _) (sq_nonneg _))) (by positivity)
    _ = B^(q*2+d) * ‖f p.1 p.2‖^2 := by rw [pow_add, mul_assoc]
    _ ≤ B^(m*2) * ‖f p.1 p.2‖^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by omega)) (sq_nonneg _)

private theorem exists_weightedEnvelopeJet_Lp {ε : ℝ} (hε : |ε| ≤ 1)
    {d m : ℕ} (hd : 6+d ≤ 2*m) (I : Fin d → Option Index) (v : CylinderL2)
    (hv : eLpNorm (cylinderWeightedMode m (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    ∃ vI : CylinderL2,
      (⇑vI =ᵐ[phaseFrequencyMeasure] fun p =>
        cylinderEnvelopeDifferentiated ε I (fun l ξ => v (l,ξ)) p.1 p.2) ∧
      MemLp (⇑vI) 1 phaseFrequencyMeasure ∧
      eLpNorm (cylinderWeightedMode 3 (fun l ξ => vI (l,ξ))) 2 phaseFrequencyMeasure < ∞ := by
  let f := cylinderEnvelopeDifferentiated ε I (fun l ξ => v (l,ξ))
  have hf := cylinderEnvelopeDifferentiated_measurable ε I (measurable_cylinderL2_density v)
  have hF (q : ℕ) (hq : q ≤ 3) : MemLp (cylinderWeightedMode q f) 2 phaseFrequencyMeasure := by
    exact (eLpNorm_cylinderWeightedMode_orderedJet_le hε (by omega) I
      (measurable_cylinderL2_density v)).trans_lt hv
  have hF₂ : MemLp (fun p : PhaseFrequency => f p.1 p.2) 2 phaseFrequencyMeasure := by
    have he : cylinderWeightedMode 0 f = fun p => f p.1 p.2 := by funext p; simp [cylinderWeightedMode]
    rw [← he]
    exact hF 0 (by decide)
  let vI := hF₂.toLp (fun p : PhaseFrequency => f p.1 p.2)
  have hI : ⇑vI =ᵐ[phaseFrequencyMeasure] fun p => f p.1 p.2 := hF₂.coeFn_toLp
  have hF₁ : MemLp (fun p : PhaseFrequency => f p.1 p.2) 1 phaseFrequencyMeasure := by
    change eLpNorm (fun p : PhaseFrequency => f p.1 p.2) 1 phaseFrequencyMeasure < ∞
    rw [eLpNorm_cylinderMode_L1_eq f hf]
    exact (developedSource_prices_finite_of_cylinderL2 0 hf (hF 2 (by decide))).1
  refine ⟨vI,hI,hF₁.ae_eq hI.symm,?_⟩
  have he : cylinderWeightedMode 3 (fun l ξ => vI (l,ξ)) =ᵐ[phaseFrequencyMeasure]
      cylinderWeightedMode 3 f := hI.mono fun p hp => by simp only [cylinderWeightedMode, hp]
  rw [eLpNorm_congr_ae he]
  exact (hF 3 le_rfl).eLpNorm_lt_top

private theorem cylinderEnvelopeDifferentiated_snoc (ε : ℝ) {d : ℕ} (I : Fin d → Index)
    (a : Index) (f : ModeDensity) :
    cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc I a) f =
      cylinderEnvelopeDifferentiated ε (some ∘ I)
        (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a) f) := by
  funext l k
  simp only [cylinderEnvelopeDifferentiated]
  rw [Fin.prod_univ_castSucc]
  simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.prod_univ_one, mul_assoc]

private theorem carrierRescaledEnvelopeJet_extract (ε : ℝ) {d : ℕ} (I : Fin d → Index)
    (S : Finset (Fin d)) {a : Fin d} (ha : a ∈ S) (f : ModeDensity) :
    carrierRescaledEnvelopeJet ε I S f =
      carrierRescaledEnvelopeJet ε I (S.erase a)
        (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some (I a)) f) := by
  funext l k
  simp only [carrierRescaledEnvelopeJet, cylinderEnvelopeDifferentiated, Fin.prod_univ_one,
    ← mul_assoc, Finset.prod_erase_mul _ _ ha]

/-- Commuting the rescaled envelope column with a principal product
removes the empty Leibniz split. Each remaining term reserves its first
derivative on the coefficient and the given first derivative on the
rate. The ordinary high-weight finiteness only justifies these operations. -/
theorem eLpNorm_carrierRescaledEnvelopeJet_principal_commutator_le
    {ε : ℝ} (hε : |ε| ≤ 1) {d r : ℕ} (hd : 0 < d) (hdr : d ≤ 2*r)
    (I : Fin d → Index) (b : Index) (v w : CylinderL2)
    {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hV : ∀ a t x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
      (fun l ξ => v (l,ξ))) t x).re‖ ≤ Bv)
    (hW : ∀ t x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some b)
      (fun l ξ => w (l,ξ))) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
    (hwr : ModeConjugateSymmetric (fun l k => w (l,k)))
    (hvH : eLpNorm (cylinderRescaledMode ε r (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hwH : eLpNorm (cylinderRescaledMode ε r (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hvO : eLpNorm (cylinderWeightedMode (r+4) (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hwO : eLpNorm (cylinderWeightedMode (r+4) (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    let f : ModeDensity := fun l k => v (l,k)
    let g : ModeDensity := fun l k => w (l,k)
    let g₁ := cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some b) g
    let F := carrierRescaledEnvelopeJet ε I Finset.univ (normalizedModeProduct f g₁)
    let G := normalizedModeProduct f (carrierRescaledEnvelopeJet ε I Finset.univ g₁)
    let Ev := (eLpNorm (cylinderRescaledMode ε r f) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r g) 2 phaseFrequencyMeasure).toReal
    let m := d-1
    eLpNorm (fun p : PhaseFrequency => F p.1 p.2 - G p.1 p.2) 2 phaseFrequencyMeasure ≤
      (2 : ℝ≥0∞)^d * ENNReal.ofReal
        ((max 1 (Real.exp (Real.log (2 * (m : ℝ)) * (m : ℝ)^2))) * (Bv * Ew + Ev * Bw)) := by
  classical
  intro f g g₁ F G Ev Ew m
  let T (S : Finset (Fin d)) (p : PhaseFrequency) :=
    normalizedModeProduct (carrierRescaledEnvelopeJet ε I S f)
      (carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g₁) p.1 p.2
  have hf := measurable_cylinderL2_density v
  have hg := measurable_cylinderL2_density w
  have hg₁ := cylinderEnvelopeDifferentiated_measurable ε (fun _ : Fin 1 => some b) hg
  have hcard (S : Finset (Fin d)) : S.card ≤ d := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hF (S : Finset (Fin d)) : modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S f) < ∞ := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    let W (i : Fin S.card) := some (I (S.equivFin.symm i))
    obtain ⟨a,ha,haL,_⟩ := exists_weightedEnvelopeJet_Lp hε (by have := hcard S; omega) W v hvO
    rw [← eLpNorm_cylinderMode_L1_eq _ (cylinderEnvelopeDifferentiated_measurable ε W hf),
      eLpNorm_congr_ae ha.symm]
    exact haL.eLpNorm_lt_top
  have hG (S : Finset (Fin d)) : MemLp (fun p : PhaseFrequency =>
      carrierRescaledEnvelopeJet ε I S g₁ p.1 p.2) 2 phaseFrequencyMeasure := by
    let W (i : Fin S.card) := I (S.equivFin.symm i)
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    change MemLp (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε (some ∘ W)
        (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some b) g) p.1 p.2) 2 phaseFrequencyMeasure
    rw [← cylinderEnvelopeDifferentiated_snoc ε W b g]
    obtain ⟨a,ha,_,_⟩ := exists_weightedEnvelopeJet_Lp hε (by have := hcard S; omega)
      (some ∘ Fin.snoc W b) w hwO
    exact (Lp.memLp a).ae_eq ha
  have hsum : (fun p : PhaseFrequency => F p.1 p.2 - G p.1 p.2)
      =ᵐ[phaseFrequencyMeasure] ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, T S := by
    filter_upwards [carrierRescaledEnvelopeJet_normalizedModeProduct_ae ε I hf hg₁ hF hG] with p hp
    have hfEmpty : carrierRescaledEnvelopeJet ε I ∅ f = f := by
      funext l k
      simp [carrierRescaledEnvelopeJet]
    have hEmpty : T ∅ p = G p.1 p.2 := by simp only [T, G, Finset.sdiff_empty, hfEmpty]
    have hmem : ∅ ∈ (Finset.univ : Finset (Fin d)).powerset := by simp
    change F p.1 p.2 = ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, T S p at hp
    change F p.1 p.2 - G p.1 p.2 = _
    rw [hp, ← Finset.sum_erase_add _ _ hmem, hEmpty, add_sub_cancel_right]
    exact (Finset.sum_apply _ _ _).symm
  obtain ⟨w₁,hw₁,hw₁L,hw₁O⟩ := exists_weightedEnvelopeJet_Lp hε
    (by omega : 6 + 1 ≤ 2*(r+4)) (fun _ : Fin 1 => some b) w hwO
  let D := ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (m : ℝ)) * (m : ℝ)^2))) *
    (Bv * Ew + Ev * Bw))
  have hsingle (S : Finset (Fin d)) (hS : S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅) :
      eLpNorm (T S) 2 phaseFrequencyMeasure ≤ D := by
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    let U := S.erase a
    let V := Finset.univ \ S
    let P (i : Fin U.card) := I (U.equivFin.symm i)
    let N (i : Fin V.card) := I (V.equivFin.symm i)
    have hcards : U.card + V.card = m := by
      have hU : U.card = S.card-1 := Finset.card_erase_of_mem ha
      have hV : V.card = d-S.card := by
        simp only [V, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      have hp := Finset.card_pos.mpr ⟨a,ha⟩
      have hb := hcard S
      dsimp [m]
      omega
    have hD : U.card + V.card + 1 ≤ 2*r := by rw [hcards]; dsimp [m]; omega
    obtain ⟨v₁,hv₁,hv₁L,hv₁O⟩ := exists_weightedEnvelopeJet_Lp hε
      (by omega : 6 + 1 ≤ 2*(r+4)) (fun _ : Fin 1 => some (I a)) v hvO
    obtain ⟨vP,hvP,hvPL,_⟩ := exists_weightedEnvelopeJet_Lp hε (by omega)
      (some ∘ Fin.snoc P (I a)) v hvO
    obtain ⟨wN,hwN,_,_⟩ := exists_weightedEnvelopeJet_Lp hε (by omega)
      (some ∘ Fin.snoc N b) w hwO
    have hlowV t x : ‖(evalMode 0 (fun l ξ => v₁ (l,ξ)) t x).re‖ ≤ Bv := by
      rw [evalMode_congr_ae 0 t x (cylinder_ae_section hv₁)]
      exact hV (I a) t x
    have hlowW t x : ‖(evalMode 0 (fun l ξ => w₁ (l,ξ)) t x).re‖ ≤ Bw := by
      rw [evalMode_congr_ae 0 t x (cylinder_ae_section hw₁)]
      exact hW t x
    have hbound := eLpNorm_normalizedModeProduct_orderedJets_first_le
      v w v₁ w₁ vP wN ε hD hBv hBw (I a) b P N hv₁ hw₁ hvP hwN
      hv₁L hw₁L hv₁O hw₁O hvPL hlowV hlowW hvr hwr hvH hwH
    change eLpNorm (T S) 2 phaseFrequencyMeasure ≤ _
    have hfirst : carrierRescaledEnvelopeJet ε I S f =
        cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc P (I a)) f := by
      rw [carrierRescaledEnvelopeJet_extract ε I S ha, carrierRescaledEnvelopeJet_eq_ordered,
        cylinderEnvelopeDifferentiated_snoc]
      rfl
    have hsecond : carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g₁ =
        cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc N b) g := by
      rw [carrierRescaledEnvelopeJet_eq_ordered, cylinderEnvelopeDifferentiated_snoc]
      rfl
    have hprod : normalizedModeProduct (fun l ξ => vP (l,ξ)) (fun l ξ => wN (l,ξ)) =
        normalizedModeProduct (cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc P (I a)) f)
          (cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc N b) g) :=
      normalizedModeProduct_congr_ae (cylinder_ae_section hvP) (cylinder_ae_section hwN)
    simp only [T, hfirst, hsecond, ← hprod]
    simpa only [D, hcards] using hbound
  rw [eLpNorm_congr_ae hsum]
  refine ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum hsingle)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul' _ le_rfl
  have hc' : ((Finset.univ : Finset (Fin d)).powerset.erase ∅).card ≤ 2^d := by simp
  simpa only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using (show (((Finset.univ : Finset (Fin d)).powerset.erase ∅).card : ℝ≥0∞) ≤
      ((2^d : ℕ) : ℝ≥0∞) by exact_mod_cast hc')

end QG.Scalar.Geometry.AuxiliaryPrice
