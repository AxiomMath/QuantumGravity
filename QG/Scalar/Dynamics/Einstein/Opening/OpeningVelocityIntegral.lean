import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Boson.TripleBound
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Removal Radiation
open QG.Boson.TensorTests (screenCoordinate measurable_screenCoordinate)
open private integral_mul_le_sqrt from QG.Boson.TripleBound
open private calibration_normAmp_sq from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private idealColourContact_cartesian idealColourContact_reverse_zero from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private wickVertexCubeKernelSpin wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private datedGap_raw_empty datedGap_contact_congr datedGap_pair_raw_ae datedGap_single_raw_ae from
  QG.Scalar.Scattering.DatedPackets.DatedGapSpectator
open private idealColourPower_wave idealColourPolar_wave from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private wickShell_pair_projection wickShellPairEquiv raw_two_empty from
  QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev pvol : Measure (Space3 × Space3) := (volume : Measure Space3).prod volume

private def sqN (f : Space3 → ℝ) : ℝ := Real.sqrt (∫ x, f x ^ 2)

private theorem openingConvolution {f g h : Space3 → ℝ}
    (hf : Integrable f) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hh₀ : ∀ x, 0 ≤ h x)
    (ε : Bool) :
    let k : Space3 × Space3 → ℝ := fun p => f p.1 * (g p.2 * h (if ε then p.1+p.2 else p.1-p.2))
    Integrable k pvol ∧ (∫ p, k p ∂pvol) ≤ (∫ x, f x) * (sqN g * sqN h) := by
  intro k
  let shift (x : Space3) := fun y : Space3 => if ε then x+y else x-y
  have hShift (x : Space3) : MeasurePreserving (shift x) volume volume := by
    cases ε
    · exact measurePreserving_sub_left volume x
    · exact measurePreserving_add_left volume x
  have hVar : QuasiMeasurePreserving (fun p : Space3 × Space3 => shift p.1 p.2) pvol volume := by
    cases ε
    · exact quasiMeasurePreserving_sub volume volume
    · exact quasiMeasurePreserving_add volume volume
  have hm : AEStronglyMeasurable k pvol :=
    hf.aestronglyMeasurable.comp_fst.mul
      (hg.aestronglyMeasurable.comp_snd.mul (hh.aestronglyMeasurable.comp_quasiMeasurePreserving hVar))
  have hRow (x : Space3) : Integrable (fun y => k (x,y)) ∧
      (∫ y, ‖k (x,y)‖) ≤ f x * (sqN g * sqN h) := by
    have hhx := hh.comp_measurePreserving (hShift x)
    have hEq : (∫ y, h (shift x y) ^ 2) = ∫ y, h y ^ 2 :=
      calc
        _ = ∫ y, h y ^ 2 ∂Measure.map (shift x) volume :=
          (integral_map (hShift x).measurable.aemeasurable
            (by rw [(hShift x).map_eq]; exact hh.integrable_sq.aestronglyMeasurable)).symm
        _ = _ := by rw [(hShift x).map_eq]
    have hi : Integrable (fun y => k (x,y)) := by
      change Integrable (fun y => f x * (g y * h (shift x y)))
      simpa only [Pi.mul_apply, Function.comp_apply] using (hg.integrable_mul hhx).const_mul (f x)
    refine ⟨hi, ?_⟩
    have hPos (y : Space3) : 0 ≤ k (x,y) :=
      mul_nonneg (hf₀ _) (mul_nonneg (hg₀ _) (hh₀ _))
    simp_rw [Real.norm_of_nonneg (hPos _)]
    change (∫ y, f x * (g y * h (shift x y))) ≤ _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hf₀ x)
    simpa only [sqN, Function.comp_apply, hEq] using integral_mul_le_sqrt hg hhx hg₀ (fun y => hh₀ (shift x y))
  have hD : Integrable (fun x => ∫ y, ‖k (x,y)‖) := by
    refine (hf.mul_const (sqN g * sqN h)).mono' hm.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hRow x).2
  have hK := (integrable_prod_iff hm).2 ⟨ae_of_all _ fun x => (hRow x).1, hD⟩
  refine ⟨hK, ?_⟩
  calc
    _ = ∫ p, ‖k p‖ ∂pvol := by
      congr 1
      funext p
      exact (Real.norm_of_nonneg (mul_nonneg (hf₀ _) (mul_nonneg (hg₀ _) (hh₀ _)))).symm
    _ = ∫ x, ∫ y, ‖k (x,y)‖ := integral_prod _ hK.norm
    _ ≤ ∫ x, f x * (sqN g * sqN h) := integral_mono hD (hf.mul_const _) fun x => (hRow x).2
    _ = _ := integral_mul_const _ _

private theorem openingConvolutionPlacements {a b d : Space3 → ℝ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) (hd : MemLp d 2 volume)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (hd₀ : ∀ x, 0 ≤ d x) :
    let f : Space3 × Space3 → ℝ := fun p => a p.1 * b p.2 * d (p.1+p.2)
    (Integrable a → Integrable f pvol ∧ (∫ p, f p ∂pvol) ≤ (∫ x, a x) * sqN b * sqN d) ∧
    (Integrable b → Integrable f pvol ∧ (∫ p, f p ∂pvol) ≤ (∫ x, b x) * sqN a * sqN d) ∧
    (Integrable d → Integrable f pvol ∧ (∫ p, f p ∂pvol) ≤ (∫ x, d x) * sqN a * sqN b) := by
  intro f
  have hA (hai : Integrable a) : Integrable f pvol ∧
      (∫ p, f p ∂pvol) ≤ (∫ x, a x) * sqN b * sqN d := by
    simpa only [f, ite_true, ← mul_assoc] using openingConvolution hai hb hd ha₀ hb₀ hd₀ true
  have hB (hbi : Integrable b) : Integrable f pvol ∧
      (∫ p, f p ∂pvol) ≤ (∫ x, b x) * sqN a * sqN d := by
    let e : Space3 × Space3 ≃ᵐ Space3 × Space3 := MeasurableEquiv.prodComm
    have hE : MeasurePreserving e pvol pvol := Measure.measurePreserving_swap
    have he : f ∘ e = (fun p : Space3 × Space3 => b p.1 * (a p.2 * d (p.1 + p.2))) := by
      funext p
      change a p.2 * b p.1 * d (p.2+p.1) = _
      rw [add_comm p.2 p.1]
      ring
    have h := openingConvolution hbi ha hd hb₀ ha₀ hd₀ true
    simp only [ite_true] at h
    rw [← he] at h
    refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).mp h.1, ?_⟩
    have hbnd := h.2
    change (∫ p, f (e p) ∂pvol) ≤ _ at hbnd
    rw [hE.integral_comp' f, ← mul_assoc] at hbnd
    exact hbnd
  have hD (hdi : Integrable d) : Integrable f pvol ∧
      (∫ p, f p ∂pvol) ≤ (∫ x, d x) * sqN a * sqN b := by
    let e : Space3 × Space3 ≃ᵐ Space3 × Space3 := {
      toFun p := (p.2,p.1-p.2)
      invFun p := (p.2+p.1,p.1)
      left_inv p := by simp
      right_inv p := by simp
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_fst }
    have hE : MeasurePreserving e pvol pvol :=
      Measure.measurePreserving_swap.comp (measurePreserving_sub_prod volume volume)
    have he : f ∘ e = (fun p : Space3 × Space3 => d p.1 * (a p.2 * b (p.1-p.2))) := by
      funext p
      change a p.2 * b (p.1-p.2) * d (p.2+(p.1-p.2)) = _
      rw [show p.2+(p.1-p.2) = p.1 by abel]
      ring
    have h := openingConvolution hdi ha hb hd₀ ha₀ hb₀ false
    simp only [Bool.false_eq_true, ite_false] at h
    rw [← he] at h
    refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).mp h.1, ?_⟩
    have hbnd := h.2
    change (∫ p, f (e p) ∂pvol) ≤ _ at hbnd
    rw [hE.integral_comp' f, ← mul_assoc] at hbnd
    exact hbnd
  exact ⟨hA,hB,hD⟩

private def openingAbs (f : Amp) (k : Space3) : ℝ :=
  Real.sqrt (∑ a : Component, ‖f k a‖ ^ 2)

private theorem openingAbs_nonneg (f : Amp) (k : Space3) : 0 ≤ openingAbs f k :=
  Real.sqrt_nonneg _

private theorem openingAbs_sq (f : Amp) (k : Space3) :
    openingAbs f k ^ 2 = ∑ a : Component, ‖f k a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem le_openingAbs (f : Amp) (k : Space3) (a : Component) :
    ‖f k a‖ ≤ openingAbs f k := by
  apply (sq_le_sq₀ (norm_nonneg _) (openingAbs_nonneg f k)).mp
  rw [openingAbs_sq]
  exact Finset.single_le_sum (fun b _ => sq_nonneg ‖f k b‖) (Finset.mem_univ a)

private theorem openingAbs_mem {f : Amp} (hf : Amplitude f) :
    MemLp (openingAbs f) 2 volume := by
  apply (memLp_two_iff_integrable_sq ?_).mpr
  · simp_rw [openingAbs_sq]
    exact integrable_finsetSum _ (fun a _ => (hf.1 a).integrable_norm_pow (by decide))
  · apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
      (hf.1 a).aestronglyMeasurable.norm.pow 2

private theorem openingAbs_norm {f : Amp} (hf : Amplitude f) :
    sqN (openingAbs f) = normAmp f := by
  change Real.sqrt (∫ k, openingAbs f k ^ 2) = _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (show 0 ≤ normAmp f from Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), calibration_normAmp_sq hf]
  simp_rw [openingAbs_sq]
  exact integral_finsetSum _ fun a _ => (hf.1 a).integrable_norm_pow (by decide)

private theorem openingAbs_integrable {f : Amp} (hf : Amplitude f)
    {A : Set Space3} (hA : MeasurableSet A) (hVol : volume A < ⊤)
    (hs : ∀ k ∉ A, f k = 0) :
    Integrable (openingAbs f) ∧
      (∫ k, openingAbs f k) ≤ Real.sqrt (volume.real A) * normAmp f := by
  let F := openingAbs f
  have hF := openingAbs_mem hf
  have hPos := openingAbs_nonneg f
  let oneA : Space3 → ℝ := A.indicator (fun _ => 1)
  have hOne : MemLp oneA 2 volume := memLp_indicator_const 2 hA.nullMeasurableSet _ (Or.inr hVol.ne)
  have hOne₀ (k : Space3) : 0 ≤ oneA k := by
    by_cases hk : k ∈ A <;> simp [oneA, hk]
  have hEq : (fun k => oneA k * F k) = F := by
    funext k
    by_cases hk : k ∈ A
    · simp [oneA, hk]
    · simp [oneA, hk, F, openingAbs, hs k hk]
  have hSq : (fun k => oneA k ^ 2) = oneA := by
    funext k
    by_cases hk : k ∈ A <;> simp [oneA, hk]
  have hI : (∫ k, oneA k) = volume.real A := by
    simp [oneA, integral_indicator hA]
  have hi := hOne.integrable_mul hF
  change Integrable (fun k => oneA k * F k) at hi
  rw [hEq] at hi
  have h := integral_mul_le_sqrt hOne hF hOne₀ hPos
  rw [hEq, hSq, hI, show Real.sqrt (∫ k, F k ^ 2) = normAmp f from openingAbs_norm hf] at h
  exact ⟨hi,h⟩

private theorem opening_kernel_bound (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ ℓ ≥ (1 : ℝ), ∀ s : ℝ, ∀ (u : Sector 2) (v : Sector 1)
      (p : RegularWickShellCoordinates 0) {M Q : ℝ}, 0 ≤ M → 0 ≤ Q →
      ‖raw u (regularPairChart p.2) p.1‖ ≤ M →
      (∀ d : Spins 1, ‖raw v ((fun _ => p.2.1), d) p.1‖ ≤ Q) →
      ‖cartesianShellContact c (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c)
        ℓ s u v p‖ ≤ K * ℓ^3 * (M*Q) := by
  classical
  open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges) in
  obtain ⟨J₀,hJ,hCoeff⟩ := relativeEntry_wickShell_cutVertexJet_bound (E := Space3) (F := ℂ)
    (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 0
  open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges) in
  have hV (a : Fin 3 → Component) :
      ∃ B ≥ (0:ℝ), ∀ ℓ ≥ (1:ℝ), ∀ q : WickVertexMomenta,
      ‖(relativeEntry_wickShellGapCutoff (ramp c) (profile c) c.hbar ℓ 1 q : ℂ) *
        relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) q‖ ≤ J₀*B*ℓ^3 := by
    obtain ⟨B,hB,hV⟩ := relativeEntry_wickShell_physicalVertexJet_bound c (a 0) (a 1) (a 2) 0
    refine ⟨B,hB,fun ℓ hℓ q => ?_⟩
    have h := (hCoeff c.quantum hℓ (V := relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2))
      (b := 2) hB (fun y hy => (hV hℓ y hy).1) (fun i hi y hy => (hV hℓ y hy).2 i hi)).2
      0 le_rfl q
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
      Nat.mul_zero, Nat.zero_add, Complex.real_smul] using h
  choose B hB hBound using hV
  let K := (Fintype.card (Spins 1) : ℝ) * (∑ a : Fin 3 → Component, J₀ * B a)
  refine ⟨K, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => mul_nonneg hJ (hB a)), ?_⟩
  intro ℓ hℓ s u v p M Q hM hQ hu hv
  let q := wickVertexContactMomenta p
  let A (a : Fin 3 → Component) := (relativeEntry_wickShellGapCutoff (QG.Scalar.Integration.RegisteredSplitting.ramp c)
      (QG.Scalar.Integration.RegisteredSplitting.profile c) c.hbar ℓ 1 (s • q) : ℂ) *
    (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q))
  let G (a : Fin 3 → Component) (d : Spins 1) :=
    ∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (wickVertexCubeKernelSpin d p j)
  have hm (a : Fin 3 → Component) : ‖A a‖ ≤ J₀ * B a * ℓ^3 := by
    have he : A a = Complex.I * ((relativeEntry_wickShellGapCutoff (QG.Scalar.Integration.RegisteredSplitting.ramp c)
        (QG.Scalar.Integration.RegisteredSplitting.profile c) c.hbar ℓ 1 (s • q) : ℂ) *
      relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q)) := by
      unfold A
      ring
    rw [he,norm_mul,Complex.norm_I,one_mul]
    exact hBound a ℓ hℓ (s • q)
  have hg (a : Fin 3 → Component) (d : Spins 1) : ‖G a d‖ ≤ 1 := by
    simp only [G,Complex.norm_prod]
    apply Finset.prod_le_one₀
    · exact fun _ _ => norm_nonneg _
    · exact fun j _ => screenCoordinate_norm_le_one (a j) (wickVertexCubeKernelSpin d p j) _
  have hW (d : Spins 1) : ‖wickVertexCubeKernelWave u v d p‖ ≤ M*Q := by
    rw [wickVertexCubeKernelWave,norm_mul,Complex.norm_conj]
    exact mul_le_mul hu (hv d) (norm_nonneg _) hM
  change ‖∑ a : Fin 3 → Component, ∑ d : Spins 1, A a * (G a d * _)‖ ≤ _
  calc
    _ ≤ ∑ a : Fin 3 → Component, ∑ d : Spins 1, J₀*B a*ℓ^3*(M*Q) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [norm_mul (A a),norm_mul (G a d)]
      refine mul_le_mul (hm a) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hJ (hB a)) (pow_nonneg (zero_le_one.trans hℓ) _))
      exact (mul_le_mul (hg a d) (hW d) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, K, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

private theorem opening_polar_wave {H : Hilbert} (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    S.wave 2 (idealColourPolar S f g) =ᵐ[volume]
      (fun k d => exponentialSector (f+g) 2 k d -
        exponentialSector f 2 k d - exponentialSector g 2 k d) := by
  filter_upwards [idealColourPolar_wave S 2 f g, idealColourPower_wave S 2 (amplitude_add hf hg),
    idealColourPower_wave S 2 hf, idealColourPower_wave S 2 hg] with k h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃]
  rfl

private theorem opening_raw_polar {H : Hilbert} (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0,
      let a := regularPairChart p.2
      ‖raw (S.wave 2 (idealColourPolar S f g)) a p.1‖ ≤
        openingAbs f (a.1 0) * openingAbs g (a.1 1) +
        openingAbs g (a.1 0) * openingAbs f (a.1 1) := by
  filter_upwards [datedGap_pair_raw_ae (m := 0) (opening_polar_wave S hf hg)] with p hp
  dsimp only
  rw [hp]
  let a := regularPairChart p.2
  have hRaw : raw (fun k d => exponentialSector (f+g) 2 k d -
        exponentialSector f 2 k d - exponentialSector g 2 k d) a p.1 =
      f (a.1 0) (a.2 0) * g (a.1 1) (a.2 1) + g (a.1 0) (a.2 0) * f (a.1 1) (a.2 1) := by
    rw [raw_two_empty]
    simp only [exponentialSector, Fin.prod_univ_two, Pi.add_apply]
    norm_num
    have hRoot : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
    field_simp [hRoot]
    ring
  rw [hRaw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (le_openingAbs f _ _) (le_openingAbs g _ _) (norm_nonneg _) (openingAbs_nonneg _ _)
  · rw [norm_mul]
    exact mul_le_mul (le_openingAbs g _ _) (le_openingAbs f _ _) (norm_nonneg _) (openingAbs_nonneg _ _)

private abbrev contactPair (p : RegularWickShellCoordinates 0) : Space3 × Space3 :=
  ((regularPairChart p.2).1 0, (regularPairChart p.2).1 1)

private theorem opening_pair_integral (f : Space3 × Space3 → ℝ)
    (hf : Integrable f pvol) :
    Integrable (f ∘ contactPair) (relativeEntry_wickShellMeasure 0) ∧
      (∫ p, f (contactPair p) ∂relativeEntry_wickShellMeasure 0) =
        (Fintype.card (Spins 2) : ℝ) * (∫ p, f p ∂pvol) := by
  let e : (Fin 2 → Space3) ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving e volume pvol := volume_preserving_finTwoArrow Space3
  have hF : Integrable (f ∘ e) volume := hE.integrable_comp_of_integrable hf
  have hOne : Integrable (fun _ : Spins 2 => (1:ℝ)) count :=
    integrable_count_iff.mpr Summable.of_finite
  have hi : Integrable (fun p : Modes 2 => (f ∘ e) p.1 * (fun _ : Spins 2 => (1:ℝ)) p.2) (dm 2) :=
    hF.mul_prod hOne
  have hC : MeasurePreserving wickShellPairEquiv (relativeEntry_wickShellMeasure 0) (dm 2) :=
    wickShell_pair_projection
  refine ⟨?_, ?_⟩
  · have hi' := hC.integrable_comp_of_integrable hi
    change Integrable (fun p : RegularWickShellCoordinates 0 => f (contactPair p) * 1) _ at hi'
    change Integrable (fun p : RegularWickShellCoordinates 0 => f (contactPair p)) _
    simpa only [mul_one] using hi'
  · let g : Modes 2 → ℝ := fun x => f (e x.1)
    change (∫ p, g (wickShellPairEquiv p) ∂relativeEntry_wickShellMeasure 0) = _
    rw [hC.integral_comp' g]
    change (∫ x, (f ∘ e) x.1 ∂(volume.prod (count : Measure (Spins 2)))) = _
    conv_lhs => enter [2,x]; rw [← mul_one ((f ∘ e) x.1)]
    rw [integral_prod_mul (f ∘ e) (fun _ : Spins 2 => (1:ℝ))]
    change (∫ x, f (e x))*_ = _
    rw [hE.integral_comp' f, integral_const, measureReal_def,
      count_apply_finite Set.univ Set.finite_univ]
    simp [mul_comm]

private theorem opening_raw_power_two {H : Hilbert} (S : Sectors H) {f : Amp}
    (hf : Amplitude f) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0,
      let a := regularPairChart p.2
      ‖raw (S.wave 2 (datedGapPower S 2 f)) a p.1‖ ≤
        openingAbs f (a.1 0) * openingAbs f (a.1 1) := by
  filter_upwards [datedGap_pair_raw_ae (m := 0) (idealColourPower_wave S 2 hf)] with p hp
  dsimp only
  rw [hp,datedGap_raw_empty]
  simp only [modeProd,Fin.prod_univ_two,norm_mul]
  exact mul_le_mul (le_openingAbs f _ _) (le_openingAbs f _ _) (norm_nonneg _) (openingAbs_nonneg _ _)

private theorem opening_raw_power_one {H : Hilbert} (S : Sectors H) {f : Amp}
    (hf : Amplitude f) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0, ∀ d : Spins 1,
      ‖raw (S.wave 1 (datedGapPower S 1 f)) ((fun _ => p.2.1), d) p.1‖ ≤ openingAbs f p.2.1 := by
  filter_upwards [datedGap_single_raw_ae (m := 0) (idealColourPower_wave S 1 hf)] with p hp
  intro d
  rw [hp d,datedGap_raw_empty]
  simp only [modeProd,Fin.prod_univ_one]
  exact le_openingAbs f p.2.1 (d 0)

/-- The Cartesian contact binds a single integrable test in any one of
the three momentum slots, with two ordinary square-integrable labels. -/
private theorem opening_contact_bound (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
      {H : Hilbert} (S : Sectors H) (i : ℕ) {a X : Amp}, Amplitude a → Amplitude X →
      Integrable (openingAbs a) →
      let b := K * wickVertexDyadicStageLength (w.J i)^3 *
        (∫ k, openingAbs a k) * normAmp X^2
      ‖idealColourContact C (ramp c) (profile c) w S 0 i
        (idealColourPolar S a X) (datedGapPower S 1 X)‖ ≤ 2*b ∧
      ‖idealColourContact C (ramp c) (profile c) w S 0 i
        (datedGapPower S 2 X) (datedGapPower S 1 a)‖ ≤ b := by
  obtain ⟨K,hK,hKernel⟩ := opening_kernel_bound c
  let D : ℝ := Fintype.card (Spins 2)
  refine ⟨K*D,by positivity,?_⟩
  intro N C w H S i a X ha hX hai b
  let A := openingAbs a
  let F := openingAbs X
  let j₁ (p : Space3 × Space3) := A p.1 * F p.2 * F (p.1+p.2)
  let j₂ (p : Space3 × Space3) := F p.1 * A p.2 * F (p.1+p.2)
  let j₃ (p : Space3 × Space3) := F p.1 * F p.2 * A (p.1+p.2)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let r := idealColourCutRadius w i
  let m := K*ℓ^3
  let d := (∫ k, A k) * normAmp X^2
  have hA := openingAbs_mem ha
  have hF := openingAbs_mem hX
  have hA₀ := openingAbs_nonneg a
  have hF₀ := openingAbs_nonneg X
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w i).1
  have hm : 0 ≤ m := mul_nonneg hK (pow_nonneg (zero_le_one.trans hℓ) _)
  have h₁ : Integrable j₁ pvol ∧ (∫ p, j₁ p ∂pvol) ≤ d := by
    simpa only [j₁,d, openingAbs_norm hX, pow_two, mul_assoc] using
      (openingConvolutionPlacements hA hF hF hA₀ hF₀ hF₀).1 hai
  have h₂ : Integrable j₂ pvol ∧ (∫ p, j₂ p ∂pvol) ≤ d := by
    simpa only [j₂,d, openingAbs_norm hX, pow_two, mul_assoc] using
      (openingConvolutionPlacements hF hA hF hF₀ hA₀ hF₀).2.1 hai
  have h₃ : Integrable j₃ pvol ∧ (∫ p, j₃ p ∂pvol) ≤ d := by
    simpa only [j₃,d, openingAbs_norm hX, pow_two, mul_assoc] using
      (openingConvolutionPlacements hF hF hA hF₀ hF₀ hA₀).2.2 hai
  obtain ⟨hI₁,hE₁⟩ := opening_pair_integral j₁ h₁.1
  obtain ⟨hI₂,hE₂⟩ := opening_pair_integral j₂ h₂.1
  obtain ⟨hI₃,hE₃⟩ := opening_pair_integral j₃ h₃.1
  have hX₁ := opening_raw_power_one S hX
  have hA₁ := opening_raw_power_one S ha
  have hX₂ := opening_raw_power_two S hX
  have hAX := opening_raw_polar S ha hX
  have hTotal (p : RegularWickShellCoordinates 0) :
      (contactPair p).1+(contactPair p).2 = p.2.1 := regularPairChart_total p.2
  have hD : 0 ≤ D := Nat.cast_nonneg _
  constructor
  · rw [idealColourContact_cartesian C (ramp c) (profile c) (profile_edges c).1 (profile_edges c).2]
    refine (norm_integral_le_of_norm_le ((hI₁.add hI₂).const_mul m) ?_).trans ?_
    · filter_upwards [hX₁,hAX] with p hp hq
      have h := hKernel ℓ hℓ r (S.wave 2 (idealColourPolar S a X)) (S.wave 1 (datedGapPower S 1 X))
        p (add_nonneg (mul_nonneg (hA₀ _) (hF₀ _)) (mul_nonneg (hF₀ _) (hA₀ _))) (hF₀ _) hq hp
      change _ ≤ m*(j₁ (contactPair p) + j₂ (contactPair p))
      dsimp only [j₁,j₂]
      rw [hTotal,← add_mul]
      exact h
    · rw [integral_const_mul]
      change m * (∫ p, (j₁ ∘ contactPair) p + (j₂ ∘ contactPair) p
        ∂relativeEntry_wickShellMeasure 0) ≤ _
      rw [integral_add hI₁ hI₂]
      simp only [Function.comp_apply,hE₁,hE₂]
      calc
        _ ≤ m*(D*d+D*d) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left h₁.2 hD) (mul_le_mul_of_nonneg_left h₂.2 hD)) hm
        _ = 2*b := by dsimp only [m,b,d,D,A,ℓ]; ring
  · rw [idealColourContact_cartesian C (ramp c) (profile c) (profile_edges c).1 (profile_edges c).2]
    refine (norm_integral_le_of_norm_le (hI₃.const_mul m) ?_).trans ?_
    · filter_upwards [hA₁,hX₂] with p hp hq
      have h := hKernel ℓ hℓ r (S.wave 2 (datedGapPower S 2 X)) (S.wave 1 (datedGapPower S 1 a))
        p (mul_nonneg (hF₀ _) (hF₀ _)) (hA₀ _) hq hp
      change _ ≤ m*j₃ (contactPair p)
      dsimp only [j₃]
      rw [hTotal]
      exact h
    · simp only [Function.comp_apply]
      rw [integral_const_mul,hE₃]
      calc
        _ ≤ m*(D*d) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃.2 hD) hm
        _ = b := by dsimp only [m,b,d,D,A,ℓ]; ring

end QG.Scalar.Dynamics.Einstein
