import QG.Scalar.Fields.Slices.SliceTranslationRegularity
import QG.Scalar.Geometry.Flow.JointFields
import QG.Scalar.Geometry.Dirichlet.TranslationLaw
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Recover the true energy representative of a translation-covariant
strong reduced observation by undoing the test smoothing multiplier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

private theorem smoothingSymbol_pos (k : Space3) : 0 < smoothingSymbol k := by
  unfold smoothingSymbol
  positivity

private theorem smoothingSymbol_measurable : Measurable smoothingSymbol := by
  unfold smoothingSymbol
  fun_prop

private theorem smoothingSymbol_bound (k : Space3) : smoothingSymbol k ≤ bracket k ^ 4 := by
  have h : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h, smoothingSymbol]
  nlinarith [sq_nonneg ‖k‖]

private theorem translate_pair (x : Space3) (u v : Amp) :
    pairAmp (DS.translate x u) (DS.translate x v) = pairAmp u v := by
  apply integral_congr_ae
  exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
    simp only [DS.translate, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [mul_mul_mul_comm, Complex.conj_mul', cis, Complex.norm_exp_I_mul_ofReal]
    simp

private theorem smoothAmp_translate (r : Space3) (v : Amp) :
    smoothAmp (DS.translate r v) = DS.translate r (smoothAmp v) := by
  funext k i
  simp only [smoothAmp, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- Riesz representatives carry the same translation covariance as the
load when the translated directions and test weights are kept together. -/
theorem sliceLoadAmplitude_translate (c : Constants) {a b : Phase →L[ℝ] ℝ} (r : Space3)
    (h : ∀ v, SmoothEnergy v → a (coordinates 2 (DS.translate r v)) = b (coordinates 2 v)) :
    loadAmplitude a =ᵐ[volume] DS.translate r (loadAmplitude b) := by
  let U := loadAmplitude a
  let V := DS.translate r (loadAmplitude b)
  have hU : X 2 U := loadAmplitude_X _
  have hV : X 2 V := X_translate (loadAmplitude_X _) _
  have hUA := (amplitude_norm_of_order hU).1
  have hVA := (amplitude_norm_of_order hV).1
  have hsep := energyData_separates c (x_sub hU hV) (fun z => by
    let w := energyData c z
    let v := DS.translate (-r) w
    have hw : SmoothEnergy w := Canonical.CarrierLabels.smoothLabels c z
    have hv : SmoothEnergy v := smoothEnergy_translate hw _
    have hc : DS.translate r v = w := by
      funext k
      simp only [v, DS.translate, inner_neg_right, smul_smul]
      rw [cis, cis, ← Complex.exp_add]
      simp
    have hp := h (smoothAmp v) (smoothAmp_smooth hv)
    rw [← smoothAmp_translate, loadAmplitude_pair a (X_translate (hv 2) r),
      loadAmplitude_pair b (hv 2)] at hp
    have hpair := translate_pair r (loadAmplitude b) v
    change 2 * (pairAmp U (DS.translate r v)).re = 2 * (pairAmp (loadAmplitude b) v).re at hp
    rw [← hpair, hc] at hp
    have hneg : pairAmp (-V) w = -pairAmp V w := by
      simpa only [neg_one_smul, map_neg, map_one, neg_mul, one_mul] using pair_smul_left (-1) V w
    change (pairAmp (U - V) w).re = 0
    rw [sub_eq_add_neg, pair_add_left hUA (amplitude_neg hVA) (amplitude_norm_of_order (hw 2)).1,
      hneg, Complex.add_re, Complex.neg_re]
    linarith)
  exact hsep.mono fun k hk => sub_eq_zero.mp hk

/-- Undo the strong test smoothing in the Riesz construction. -/
def sliceUnsmoothLoad (a : Amp) : Amp :=
  weightedAmp a smoothingSymbol

theorem sliceUnsmoothLoad_valid (m : ℕ) {a : Amp} (ha : X (m+4) a) :
    X m (sliceUnsmoothLoad a) := by
  have he : xWeight m (sliceUnsmoothLoad a) =
      weightedAmp a (fun k => smoothingSymbol k * bracket k ^ m) := by
    funext k
    simp only [sliceUnsmoothLoad, xWeight, weightedAmp, smul_smul, mul_comm]
  rw [X, he]
  refine (weighted_amplitude_of_X ha
    (smoothingSymbol_measurable.mul (by unfold bracket; fun_prop)) (B := 1) ?_).1
  intro k
  have hbr : 0 ≤ bracket k := Real.sqrt_nonneg _
  change |smoothingSymbol k * bracket k ^ m| ≤ 1 * bracket k ^ (m + 4)
  rw [abs_of_nonneg (mul_nonneg (smoothingSymbol_pos k).le (pow_nonneg hbr _)), one_mul, pow_add]
  exact (mul_le_mul_of_nonneg_right (smoothingSymbol_bound k) (pow_nonneg hbr _)).trans_eq (mul_comm _ _)

private theorem coordinates_ae {m : ℕ} {a : Amp} (ha : X m a) (i : Component) :
    ⇑(coordinates m a i) =ᵐ[volume] fun k => xWeight m a k i := by
  rw [coordinates, dite_eq_left (ha.1 i)]
  exact (ha.1 i).coeFn_toLp

private def unsmoothRatio (k : Space3) : ℂ :=
  (smoothingSymbol k / bracket k ^ 4 : ℝ)

private theorem unsmoothRatio_measurable : Measurable unsmoothRatio :=
  Complex.continuous_ofReal.measurable.comp
    (smoothingSymbol_measurable.div (by unfold bracket; fun_prop))

private theorem unsmoothRatio_bound (k : Space3) : ‖unsmoothRatio k‖ ≤ 1 := by
  have hbr : 0 < bracket k ^ 4 := by unfold bracket; positivity
  rw [unsmoothRatio, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (smoothingSymbol_pos k).le hbr.le)]
  exact (div_le_one hbr).mpr (smoothingSymbol_bound k)

theorem coordinates_sliceUnsmoothLoad (m : ℕ) {a : Amp} (ha : X (m+4) a) :
    coordinates m (sliceUnsmoothLoad a) =
      mulPhase unsmoothRatio_measurable unsmoothRatio_bound (coordinates (m+4) a) := by
  funext i
  apply Lp.ext
  filter_upwards [coordinates_ae (sliceUnsmoothLoad_valid m ha) i, coordinates_ae ha i,
    mulPhase_ae unsmoothRatio_measurable unsmoothRatio_bound (coordinates (m+4) a) i] with k hL hA hR
  rw [hL, hR, hA]
  simp only [xWeight, sliceUnsmoothLoad, weightedAmp, Pi.smul_apply, Complex.real_smul,
    unsmoothRatio, pow_add]
  have hbr : 0 < bracket k ^ 4 := by unfold bracket; positivity
  have he : smoothingSymbol k / bracket k ^ 4 * (bracket k ^ m * bracket k ^ 4) =
      bracket k ^ m * smoothingSymbol k := by
    rw [mul_comm (bracket k ^ m), ← mul_assoc, div_mul_cancel₀ _ hbr.ne', mul_comm]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, he]

/-- The unsmoothed representative pairs with the original load on its
smooth energy directions. -/
theorem sliceUnsmoothLoad_pair (l : Phase →L[ℝ] ℝ) {v : Amp} (hv : X 6 v) :
    l (coordinates 2 v) = 2 * (pairAmp v (sliceUnsmoothLoad (loadAmplitude l))).re := by
  have he : smoothAmp (sliceUnsmoothLoad v) = v := by
    funext k
    simp only [smoothAmp, sliceUnsmoothLoad, weightedAmp, smul_smul,
      inv_mul_cancel₀ (smoothingSymbol_pos k).ne', one_smul]
  have h := loadAmplitude_pair l (sliceUnsmoothLoad_valid 2 hv)
  rw [he] at h
  rw [h, ← pair_conj (sliceUnsmoothLoad (loadAmplitude l)) v, Complex.conj_re]
  congr 2
  unfold pairAmp sliceUnsmoothLoad weightedAmp
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem rieszOrbit_contDiffOn {I : Set ℝ} (c : Constants)
    {L : ScalarModel.Four → Phase →L[ℝ] ℝ} (hL : ContDiffOn ℝ ∞ L (I ×ˢ univ))
    (hcov : ∀ t ∈ I, ∀ r : Space3, ∀ v, SmoothEnergy v →
      L (t,r) (coordinates 2 (DS.translate r v)) = L (t,0) (coordinates 2 v)) :
    ContDiffOn ℝ ∞
      (fun p : ScalarModel.Four => coordinates 2 (DS.translate p.2 (loadAmplitude (L (p.1,0))))) (I ×ˢ univ) := by
  let U := I ×ˢ (univ : Set Space3)
  have hPc : ContDiff ℝ ∞ (fun l : Phase →L[ℝ] ℝ => physicalRiesz l) :=
    physicalRiesz.contDiff
  have hPhysical : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => physicalRiesz (L p)) U :=
    hPc.comp_contDiffOn hL
  refine hPhysical.congr ?_
  intro p hp
  have hpI : p.1 ∈ I := hp.1
  have htrans : loadAmplitude (L p) =ᵐ[volume] DS.translate p.2 (loadAmplitude (L (p.1,0))) :=
    sliceLoadAmplitude_translate c p.2 (hcov p.1 hpI p.2)
  have hv : X 2 (DS.translate p.2 (loadAmplitude (L (p.1,0)))) :=
    X_translate (loadAmplitude_X (L (p.1,0))) p.2
  exact (Canonical.SmallBranch.coordinates_congr hv (loadAmplitude_X (L p)) htrans.symm).trans
    (coordinates_loadAmplitude (L p))

private theorem sliceUnsmoothLoad_family {I : Set ℝ} {a : ℝ → Amp}
    (hS : ∀ t ∈ I, SmoothEnergy (a t)) (hC : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ a) I) :
    (∀ t ∈ I, SmoothEnergy (sliceUnsmoothLoad (a t))) ∧
      ∀ m, ContDiffOn ℝ ∞ (fun t => coordinates m (sliceUnsmoothLoad (a t))) I := by
  have hvalid (t : ℝ) (ht : t ∈ I) (m : ℕ) : X m (sliceUnsmoothLoad (a t)) :=
    sliceUnsmoothLoad_valid m (hS t ht (m+4))
  refine ⟨hvalid, fun m => ?_⟩
  let T : Phase →L[ℝ] Phase := mulPhase unsmoothRatio_measurable unsmoothRatio_bound
  have hT : ContDiffOn ℝ ∞ (fun t => T (coordinates (m+4) (a t))) I :=
    T.contDiff.comp_contDiffOn (hC (m+4))
  exact hT.congr (fun t ht => coordinates_sliceUnsmoothLoad m (hS t ht (m+4)))

/-- Joint smoothness of the translated reduced load gives an all-order
time-smooth energy representative of the untranslated reduced load. -/
theorem sliceEnergyRepresentative_of_translated_loads {I : Set ℝ}
    (c : Constants) (hI : IsOpen I) {L : ScalarModel.Four → Phase →L[ℝ] ℝ}
    (hL : ContDiffOn ℝ ∞ L (I ×ˢ univ))
    (hcov : ∀ t ∈ I, ∀ r : Space3, ∀ v, SmoothEnergy v →
      L (t,r) (coordinates 2 (DS.translate r v)) = L (t,0) (coordinates 2 v)) :
    ∃ a : ℝ → Amp, (∀ t ∈ I, SmoothEnergy (a t)) ∧
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ a) I) ∧
      (∀ t ∈ I, ∀ v : Amp, X 6 v → L (t,0) (coordinates 2 v) = 2 * (pairAmp v (a t)).re) := by
  let a₀ (t : ℝ) := loadAmplitude (L (t,0))
  have hbase (t : ℝ) (_ht : t ∈ I) : X 2 (a₀ t) := loadAmplitude_X (L (t,0))
  have hR : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => coordinates 2 (DS.translate p.2 (a₀ p.1)))
      (I ×ˢ univ) := rieszOrbit_contDiffOn c hL hcov
  obtain ⟨hS, hC⟩ := sliceRegularity_of_joint_translate hI hbase hR
  obtain ⟨hUp, hUpC⟩ := sliceUnsmoothLoad_family hS hC
  let a : ℝ → Amp := fun t => sliceUnsmoothLoad (a₀ t)
  have hpair (t : ℝ) (_ht : t ∈ I) (v : Amp) (hv : X 6 v) :
      L (t,0) (coordinates 2 v) = 2 * (pairAmp v (a t)).re :=
    sliceUnsmoothLoad_pair (L (t,0)) hv
  exact ⟨a, hUp, hUpC, hpair⟩

end QG.Scalar.Fields
