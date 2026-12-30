import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval

/-! Tame estimates with one derivative reserved on each commutator factor. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutJetMeasure cutJet_support from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private carrierCutRescaledNorm_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private carrierOrderedJetNorm_nonneg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetTame

private def carrierJetWithDerivative (J : CarrierOrderedJet) (a : Index) : CarrierOrderedJet :=
  fun n I => J (n+1) (Fin.snoc I a)

private theorem carrierJetWithDerivative_compatible (J : CarrierOrderedJet) (a : Index)
    {m : ℕ} (h : CarrierOrderedJetCompatible J (m+1)) :
    CarrierOrderedJetCompatible (carrierJetWithDerivative J a) m := by
  intro n hn I
  have hI : Fin.snoc I a =
      @Fin.cons (n+1) (fun _ => Index) (I 0) (Fin.snoc (Fin.tail I) a) := by
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
  have ht : @Fin.tail (n+1) (fun _ => Index) (Fin.snoc I a) = Fin.snoc (Fin.tail I) a := by
    rw [hI, Fin.tail_cons]
  have hh : (@Fin.snoc (n+1) (fun _ => Index) I a) 0 = I 0 := by rw [hI, Fin.cons_zero]
  have hd := h (n+1) (by omega) (Fin.snoc I a)
  rw [ht, hh, Fin.cons_snoc_eq_snoc_cons] at hd
  exact hd

private theorem carrierJetWithDerivative_low_le (J : CarrierOrderedJet) (m : ℕ) (a : Index)
    {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ I, MemLp (J 1 I) 2 cutJetMeasure)
    (hLow : ∀ p, ‖J 1 (fun _ => a) p‖ ≤ B) :
    carrierOrderedJetNorm (carrierJetWithDerivative J a) m 0 ≤ B := by
  apply Finset.sup'_le
  intro I _
  have hI : Fin.snoc I a = fun _ => a := Fin.snoc_zero _ _
  change lpNorm (J 1 (Fin.snoc I a)) (carrierJetExponent m 0) cutJetMeasure ≤ B
  rw [hI, carrierJetExponent_zero, ← toReal_eLpNorm,
    eLpNorm_exponent_top (h₁ _).aestronglyMeasurable, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (.of_forall hLow))

/-- In a nonleading commutator term, one derivative falls on each
factor before interpolation. Only the remaining derivatives are split,
so the physical suprema are those of the first envelope derivatives. -/
theorem eLpNorm_carrierCutOrderedJet_mul_first_le (n : ℕ) (v w : CylinderL2) (ε : ℝ)
    {r j k : ℕ} (horder : j+k+1 ≤ 2*r) {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (a b : Index) (I : Fin j → Index) (N : Fin k → Index)
    (hv : ∀ p, ‖carrierReachedOrderedJet (carrierCutJetModes n) ε
      (carrierCutJetDensity n v) 1 (fun _ => a) p‖ ≤ Bv)
    (hw : ∀ p, ‖carrierReachedOrderedJet (carrierCutJetModes n) ε
      (carrierCutJetDensity n w) 1 (fun _ => b) p‖ ≤ Bw) :
    let J := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n v)
    let L := carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n w)
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ)))
      2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure).toReal
    let d := j+k
    eLpNorm (J (j+1) (Fin.snoc I a) * L (k+1) (Fin.snoc N b)) 2 cutJetMeasure ≤
      ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))) *
        (Bv * Ew + Ev * Bw)) := by
  intro J L Ev Ew d
  let U := carrierJetWithDerivative J a
  let V := carrierJetWithDerivative L b
  obtain ⟨hJ, hJ₂, hJSup⟩ := carrierCutOrderedJet_inputs n v ε (d+1)
  obtain ⟨hL, hL₂, hLSup⟩ := carrierCutOrderedJet_inputs n w ε (d+1)
  have hEnd (u : CylinderL2) (i : Index) (hd : 0 < d) :
      carrierOrderedJetNorm (carrierJetWithDerivative
        (carrierReachedOrderedJet (carrierCutJetModes n) ε (carrierCutJetDensity n u)) i) d d ≤
        (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n u (l,ξ)))
          2 phaseFrequencyMeasure).toReal := by
    apply Finset.sup'_le
    intro W _
    rw [carrierJetExponent_self hd, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (carrierCutRescaledNorm_lt_top n u ε r).ne
      (eLpNorm_carrierCutOrderedJet_le_of_order n u ε horder (Fin.snoc W i))
  change eLpNorm (U j I * V k N) 2 cutJetMeasure ≤ _
  by_cases hd : 0 < d
  · refine (eLpNorm_carrierOrderedJet_mul_le U V hd rfl
      (carrierJetWithDerivative_compatible J a hJ) (carrierJetWithDerivative_compatible L b hL)
      (fun i hi W => hJ₂ _ (Nat.succ_le_succ hi) (Fin.snoc W a))
      (fun i hi W => hL₂ _ (Nat.succ_le_succ hi) (Fin.snoc W b))
      (fun i hi W => hJSup _ (Nat.succ_le_succ hi) (Fin.snoc W a))
      (fun i hi W => hLSup _ (Nat.succ_le_succ hi) (Fin.snoc W b)) I N).trans ?_
    have hNonneg : 0 ≤ carrierOrderedJetNorm U d 0 * carrierOrderedJetNorm V d d +
        carrierOrderedJetNorm U d d * carrierOrderedJetNorm V d 0 :=
      add_nonneg (mul_nonneg (carrierOrderedJetNorm_nonneg ..) (carrierOrderedJetNorm_nonneg ..))
        (mul_nonneg (carrierOrderedJetNorm_nonneg ..) (carrierOrderedJetNorm_nonneg ..))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _) ?_ hNonneg (by positivity))
    exact add_le_add
      (mul_le_mul (carrierJetWithDerivative_low_le J d a hBv (hJ₂ 1 (by omega)) hv)
        (hEnd w b hd) (carrierOrderedJetNorm_nonneg ..) hBv)
      (mul_le_mul (hEnd v a hd) (carrierJetWithDerivative_low_le L d b hBw (hL₂ 1 (by omega)) hw)
        (carrierOrderedJetNorm_nonneg ..) ENNReal.toReal_nonneg)
  · have hzero : j = 0 ∧ k = 0 := by dsimp [d] at hd; omega
    rcases hzero with ⟨rfl, rfl⟩
    have hI : Fin.snoc I a = fun _ => a := Fin.snoc_zero _ _
    have hpt : ∀ p, ‖U 0 I p‖ ≤ Bv := by simpa only [U, carrierJetWithDerivative, hI] using hv
    have h₁ := hJ₂ 1 le_rfl (Fin.snoc I a)
    have h₂ := hL₂ 1 le_rfl (Fin.snoc N b)
    have hW : eLpNorm (V 0 N) 2 cutJetMeasure ≤
        eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ)))
          2 phaseFrequencyMeasure :=
      eLpNorm_carrierCutOrderedJet_le_of_order n w ε horder (Fin.snoc N b)
    have h :=
      eLpNorm_mono_ae (p := 2) (g := Bv • V 0 N) (h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable)
        (.of_forall fun p => by
          simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, smul_eq_mul, Real.norm_of_nonneg hBv]
          exact mul_le_mul_of_nonneg_right (hpt p) (norm_nonneg _))
    rw [eLpNorm_const_smul] at h
    refine h.trans ((mul_le_mul' le_rfl hW).trans ?_)
    rw [show ‖Bv‖ₑ = ENNReal.ofReal Bv by rw [← ofReal_norm, Real.norm_of_nonneg hBv],
      ← ENNReal.ofReal_toReal (carrierCutRescaledNorm_lt_top n w ε r).ne, ← ENNReal.ofReal_mul hBv]
    apply ENNReal.ofReal_le_ofReal
    change Bv * Ew ≤ _
    refine (le_add_of_nonneg_right (show 0 ≤ Ev * Bw by dsimp [Ev]; positivity)).trans ?_
    exact le_mul_of_one_le_left (by dsimp [Ev, Ew]; positivity) (le_max_left _ _)

/-- Plancherel identifies each first-derivative commutator product with
its exact Fourier convolution. The estimate has no frequency-cutoff,
carrier, or envelope-scale loss. -/
theorem eLpNorm_normalizedModeProduct_cutOrderedJets_first_le (n : ℕ) (v w : CylinderL2) (ε : ℝ)
    {r j k : ℕ} (horder : j+k+1 ≤ 2*r) {Bv Bw : ℝ} (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (a b : Index) (I : Fin j → Index) (N : Fin k → Index)
    (hv : ∀ p, ‖carrierReachedOrderedJet (carrierCutJetModes n) ε
      (carrierCutJetDensity n v) 1 (fun _ => a) p‖ ≤ Bv)
    (hw : ∀ p, ‖carrierReachedOrderedJet (carrierCutJetModes n) ε
      (carrierCutJetDensity n w) 1 (fun _ => b) p‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w)) :
    let f := cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc I a) (carrierCutJetDensity n v)
    let g := cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc N b) (carrierCutJetDensity n w)
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ)))
      2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure).toReal
    let d := j+k
    eLpNorm (fun p : PhaseFrequency => normalizedModeProduct f g p.1 p.2) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (d : ℝ)) * (d : ℝ)^2))) *
        (Bv * Ew + Ev * Bw)) := by
  intro f g Ev Ew d
  let J := carrierCutJetModes n
  let O := some ∘ Fin.snoc I a
  let P := some ∘ Fin.snoc N b
  obtain ⟨hf₁, _⟩ := carrierCutJet_sourcePrices_finite n v ε 0 O
  obtain ⟨hg₁, hg₂⟩ := carrierCutJet_sourcePrices_finite n w ε 0 P
  have hf := cylinderEnvelopeDifferentiated_measurable ε O (carrierCutJetDensity_measurable n v)
  have hg := cylinderEnvelopeDifferentiated_measurable ε P (carrierCutJetDensity_measurable n w)
  rw [eLpNorm_normalizedModeProduct_eq_real_carrierPhaseReadout_mul J J
    (cutJet_support n v ε O) (cutJet_support n w ε P) hf hg hf₁ hg₁ hg₂
    (evalMode_eq_ofReal_re (cylinderEnvelopeDifferentiated_reality ε O hvr))
    (evalMode_eq_ofReal_re (cylinderEnvelopeDifferentiated_reality ε P hwr))]
  exact eLpNorm_carrierCutOrderedJet_mul_first_le n v w ε horder hBv hBw a b I N hv hw

end QG.Scalar.Geometry.AuxiliaryPrice
