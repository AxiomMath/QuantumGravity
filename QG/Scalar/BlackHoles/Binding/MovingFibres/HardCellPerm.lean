import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellBumpUpper
import Mathlib.Algebra.Order.Chebyshev

/-! Relabelling of the hard reference and bounds for the sum of relabelled bumps. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff Topology

namespace QG.Scalar.Binding.HardCellPerm

open MovingHardQuotient HardCellBump HardCellBumpUpper
open private closeCLM closeCLM_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardLengthCoordinates
open private vacancyRadialPower vacancyRestClose_smul vacancyRestAtEnergy_measurable
  vacancyRestDensity_single_measurable coareaEnergy_continuous from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private restDensity_scale from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapeCone
open private radialIntegral_bounds from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRelativeMass
open private Patch.restShape Patch.mass from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

private def shellPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Shell n ≃ₗᵢ[ℝ] Shell n where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℝ (fun _ : Fin n => Space3) π.symm
  norm_map' z := by
    change ‖z ∘ π‖ = ‖z‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm z (π i))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        norm_le_pi_norm (z ∘ π) (π.symm i)

private theorem perm_normalized {n : ℕ} (π : Equiv.Perm (Fin n)) {z : Shell n}
    (hz : z ∈ normalizedShapeSpace n) : z ∘ π ∈ normalizedShapeSpace n := by
  exact ⟨(Equiv.sum_comp π z).trans hz.1,
    (Equiv.sum_comp π (fun i => ‖z i‖)).trans hz.2⟩

private def restPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* Module.End ℝ (Shell n) where
  toFun π := LinearMap.pi (fun i => (ContinuousLinearMap.proj (π.symm i.castSucc)).toLinearMap
    |>.comp (closeCLM n).toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro q
    funext i
    change closeCLM n q i.castSucc = q i
    rw [closeCLM_apply]
    exact Fin.snoc_castSucc _ _ _
  map_mul' π σ := by
    apply LinearMap.ext
    intro q
    funext i
    change closeCLM n q ((π * σ).symm i.castSucc) =
      closeCLM n (Fin.init (closeCLM n q ∘ σ.symm)) (π.symm i.castSucc)
    simp only [closeCLM_apply]
    have hc : vacancyRestClose (Fin.init (vacancyRestClose q ∘ σ.symm)) =
        vacancyRestClose q ∘ σ.symm :=
      vacancyRestClose_init ((Equiv.sum_comp σ.symm (vacancyRestClose q)).trans (vacancyRestClose_sum q))
    exact (congrFun hc (π.symm i.castSucc)).symm

private theorem restPerm_close {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (q : Shell n) :
    vacancyRestClose (restPerm n π q) = vacancyRestClose q ∘ π.symm := by
  have h : restPerm n π q = Fin.init (vacancyRestClose q ∘ π.symm) := by
    funext i
    change closeCLM n q (π.symm i.castSucc) = _
    rw [closeCLM_apply]
    rfl
  rw [h]
  exact vacancyRestClose_init ((Equiv.sum_comp π.symm (vacancyRestClose q)).trans (vacancyRestClose_sum q))

private theorem restPerm_volume {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (restPerm n π) volume volume := by
  let L := restPerm n π
  have hPow : (LinearMap.det L) ^ orderOf π = 1 := by
    change (((LinearMap.det).comp (restPerm n)) π) ^ orderOf π = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hAbs : |LinearMap.det L| = 1 := by
    apply (pow_left_inj₀ (abs_nonneg _) zero_le_one (orderOf_pos π).ne').mp
    rw [← abs_pow, hPow, abs_one, one_pow]
  have hNe : LinearMap.det L ≠ 0 := by
    intro h
    simp [h] at hAbs
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map L volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hNe, abs_inv, hAbs, inv_one,
    ENNReal.ofReal_one, one_smul]

private theorem read_unit_fibre (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 < d)
    {S : Set (Shell (n + 1))} (hS : MeasurableSet S) :
    vacancyRestFibre c (n := n) d ((fun k => d⁻¹ • k) ⁻¹' S) =
      ENNReal.ofReal (d ^ vacancyRadialPower n) * vacancyRestFibre c (n := n) 1 S := by
  have hScale : Measurable (fun k : Shell (n + 1) => d⁻¹ • k) := by fun_prop
  unfold vacancyRestFibre
  rw [Measure.map_apply (vacancyRestAtEnergy_measurable c n d) (hS.preimage hScale),
    Measure.map_apply (vacancyRestAtEnergy_measurable c n 1) hS]
  have hRead (u : VacancyDirection n) : d⁻¹ • vacancyRestAtEnergy c d u = vacancyRestAtEnergy c 1 u := by
    simp only [vacancyRestAtEnergy, vacancyRestClose_smul, smul_smul]
    rw [div_eq_mul_inv d, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul, one_div]
  have hPre : vacancyRestAtEnergy c d ⁻¹' ((fun k => d⁻¹ • k) ⁻¹' S) =
      vacancyRestAtEnergy c 1 ⁻¹' S := Set.ext fun u => by
    change d⁻¹ • vacancyRestAtEnergy c d u ∈ S ↔ vacancyRestAtEnergy c 1 u ∈ S
    rw [hRead]
  have hDensity : vacancyRestDensity c (n := n) d =
      ENNReal.ofReal (d ^ vacancyRadialPower n) • vacancyRestDensity c 1 := by
    funext u
    exact restDensity_scale c u hd.le
  rw [hPre, hDensity, withDensity_smul _ (vacancyRestDensity_single_measurable c n 1),
    Measure.smul_apply, smul_eq_mul]

private def unitSlab (c : Constants) {n : ℕ} (S : Set (Shell (n + 1))) : Set (Shell n) :=
  {q | BH.Body.energy c (vacancyRestClose q) ∈ Icc (1 : ℝ) 2 ∧
    (BH.Body.energy c (vacancyRestClose q))⁻¹ • vacancyRestClose q ∈ S}

private theorem volume_unitSlab (c : Constants) {n : ℕ} [NeZero n]
    {S : Set (Shell (n + 1))} (hS : MeasurableSet S) :
    volume (unitSlab c S) =
      (∫⁻ d in Icc (1 : ℝ) 2, ENNReal.ofReal (d ^ vacancyRadialPower n)) *
        vacancyRestFibre c (n := n) 1 S := by
  let I := Icc (1 : ℝ) 2
  let read (p : ℝ × Shell (n + 1)) := p.1⁻¹ • p.2
  let Z := Prod.fst ⁻¹' I ∩ read ⁻¹' S
  have hZ : MeasurableSet Z := (measurableSet_Icc.preimage measurable_fst).inter
    (hS.preimage (measurable_fst.inv.smul measurable_snd))
  let φ (q : Shell n) := (BH.Body.energy c (vacancyRestClose q), vacancyRestClose q)
  have hφ : Measurable φ := ((coareaEnergy_continuous c _).measurable.comp
    (vacancyRestClose_continuous n).measurable).prodMk (vacancyRestClose_continuous n).measurable
  change volume (φ ⁻¹' Z) = _
  rw [← lintegral_indicator_one (hZ.preimage hφ)]
  change (∫⁻ q, Z.indicator (1 : ℝ × Shell (n + 1) → ENNReal) (φ q)) = _
  dsimp only [φ]
  rw [lintegral_vacancyRestCoarea c (F := Z.indicator (1 : ℝ × Shell (n + 1) → ENNReal))
    (measurable_const.indicator hZ)]
  have hInner (d : ℝ) :
      (∫⁻ k, Z.indicator (1 : ℝ × Shell (n + 1) → ENNReal) (d, k) ∂vacancyRestFibre c d) =
        I.indicator (fun u => ENNReal.ofReal (u ^ vacancyRadialPower n) *
          vacancyRestFibre c (n := n) 1 S) d := by
    by_cases hd : d ∈ I
    · have hEq : (fun k => Z.indicator (1 : ℝ × Shell (n + 1) → ENNReal) (d, k)) =
          ((fun k => d⁻¹ • k) ⁻¹' S).indicator 1 := by
        funext k
        by_cases hk : d⁻¹ • k ∈ S <;> simp [Z, read, hd, hk]
      have hm : Measurable (fun k : Shell (n + 1) => d⁻¹ • k) := by fun_prop
      rw [hEq, lintegral_indicator_one (hS.preimage hm), indicator_of_mem hd]
      exact read_unit_fibre c (one_pos.trans_le hd.1) hS
    · have hEq : (fun k => Z.indicator (1 : ℝ × Shell (n + 1) → ENNReal) (d, k)) = 0 := by
        funext k
        simp [Z, hd]
      simp only [hEq, Pi.zero_def, lintegral_zero, indicator_of_notMem hd]
  simp_rw [hInner]
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Icc),
    Measure.restrict_restrict (show MeasurableSet I from measurableSet_Icc),
    inter_eq_left.mpr (show I ⊆ Ioi 0 from fun d hd => one_pos.trans_le hd.1)]
  exact lintegral_mul_const _ (measurable_id.pow_const _).ennreal_ofReal

private theorem unit_fibre_perm (c : Constants) {n : ℕ} [NeZero n]
    (π : Equiv.Perm (Fin (n + 1))) :
    Measure.map (shellPerm π) (vacancyRestFibre c (n := n) 1) = vacancyRestFibre c (n := n) 1 := by
  apply Measure.ext
  intro S hS
  let J := shellPerm π
  let L := restPerm n π.symm
  have hPre : L ⁻¹' unitSlab c S = unitSlab c (J ⁻¹' S) := by
    ext q
    have hc : vacancyRestClose (L q) = vacancyRestClose q ∘ π := restPerm_close π.symm q
    have he : BH.Body.energy c (vacancyRestClose (L q)) = BH.Body.energy c (vacancyRestClose q) := by
      rw [hc]
      exact congrArg Prod.fst (vacancyTotals_perm c (vacancyRestClose q) π)
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [he, hc]
    rfl
  have hVol := congrArg (fun μ : Measure (Shell n) => μ (unitSlab c S))
    (restPerm_volume π.symm).map_eq
  have hm : MeasurableSet (unitSlab c S) := by
    let E := (coareaEnergy_continuous c _).comp (vacancyRestClose_continuous n)
    exact (measurableSet_Icc.preimage E.measurable).inter
      (hS.preimage (E.measurable.inv.smul (vacancyRestClose_continuous n).measurable))
  change Measure.map L volume (unitSlab c S) = volume (unitSlab c S) at hVol
  rw [Measure.map_apply (restPerm_volume π.symm).measurable hm, hPre,
    volume_unitSlab c (hS.preimage J.continuous.measurable), volume_unitSlab c hS] at hVol
  rw [Measure.map_apply J.continuous.measurable hS]
  obtain ⟨hPos, hFin⟩ := radialIntegral_bounds (a := 1) (b := 2) one_pos (by norm_num)
    (vacancyRadialPower n)
  exact (ENNReal.mul_right_inj hPos.ne' hFin.ne).mp hVol

/-- The physical hard reference is invariant under every permutation of its labelled legs. -/
theorem reference_perm (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (π : Equiv.Perm (Fin (m + 2))) :
    Measure.map (fun z : Shell (m + 2) => z ∘ π) (reference c hn) = reference c hn := by
  let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
  let J := shellPerm π
  let E := J.toHomeomorph.toMeasurableEquiv
  let μ := vacancyRestFibre c (n := m + 1) 1
  let S := shape ⁻¹' P.shapes
  have hμ : Measure.map E μ = μ := unit_fibre_perm c π
  have hcomm : J ∘ shape = shape ∘ J := by
    funext k
    exact (vacancyShape_perm k π).symm
  have hS : E ⁻¹' S = S := by
    ext k
    change shape (J k) ∈ P.shapes ↔ shape k ∈ P.shapes
    have hk : J (shape k) = shape (J k) := congrFun hcomm k
    rw [← hk]
    exact P.invariant (LinearIsometryEquiv.refl ℝ Space3) π (shape k)
  have hrestrict : Measure.map J (μ.restrict S) = μ.restrict S := by
    change Measure.map E (μ.restrict S) = μ.restrict S
    rw [← hS, ← E.restrict_map, hμ, hS]
  have hJ := J.continuous.measurable
  have hs := vacancyShape_measurable (m + 2)
  change Measure.map J ((Patch.mass P)⁻¹ • Measure.map shape (μ.restrict S)) =
    (Patch.mass P)⁻¹ • Measure.map shape (μ.restrict S)
  rw [Measure.map_smul _ hJ.aemeasurable, Measure.map_map hJ hs, hcomm,
    ← Measure.map_map hs hJ, hrestrict]

private theorem norm_derivative_perm_sum_le {n : ℕ} {f : Shell n → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (z : Shell n) :
    ‖iteratedFDeriv ℝ r (fun x : Shell n => ∑ π : Equiv.Perm (Fin n), f (x ∘ π)) z‖ ≤
      ∑ π : Equiv.Perm (Fin n), ‖iteratedFDeriv ℝ r f (z ∘ π)‖ := by
  let g (π : Equiv.Perm (Fin n)) := f ∘ shellPerm π
  have hg (π : Equiv.Perm (Fin n)) : ContDiff ℝ r (g π) :=
    (hf.of_le (by exact_mod_cast le_top)).comp (shellPerm π).toContinuousLinearEquiv.contDiff
  change ‖iteratedFDeriv ℝ r (fun x => ∑ π, g π x) z‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun π _ => (hg π).contDiffAt)]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun π _ => ?_)
  exact (shellPerm π).norm_iteratedFDeriv_comp_right f z r

/-- The sum of all relabelled bumps has the same inverse-width loss per derivative,
with a constant uniform in the centre and the width. -/
theorem perm_sum_bump_derivative_bound {n : ℕ} {χ : Shell (n + 1) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (e : Fin 7 ↪ Fin n) (l : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (y : Shell (n + 1)) {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ r ≤ l, ∀ z ∈ normalizedShapeSpace (n + 1),
        ‖iteratedFDeriv ℝ r (fun x : Shell (n + 1) =>
          ∑ π : Equiv.Perm (Fin (n + 1)), bump χ e y w (x ∘ π)) z‖ ≤ C * (w⁻¹) ^ r := by
  obtain ⟨D, hD, hBound⟩ := bump_derivative_bound hχ e l
  let K : ℝ := Fintype.card (Equiv.Perm (Fin (n + 1)))
  refine ⟨K * D, mul_nonneg (by positivity) hD, ?_⟩
  intro y w hw hw₁ r hr z hz
  refine (norm_derivative_perm_sum_le (bump_smooth hχ e y w) r z).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin (n + 1)), D * (w⁻¹) ^ r :=
      Finset.sum_le_sum (fun π _ => hBound y hw hw₁ r hr _ (perm_normalized π hz))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K, mul_assoc]

/-- The permutation sum keeps the seventh-power width bound for its squared
derivatives on the same physical hard reference. -/
theorem perm_sum_bump_integrated_derivative_bound (c : Constants) {m : ℕ}
    (hn : m + 2 = 8 ∨ m + 2 = 9) (F : Bands (m + 2))
    (e : Fin 7 ↪ Fin (m + 1)) {χ : Shell (m + 2) → ℝ} {G : Set (Shell (m + 2))}
    (hχ : ContDiff ℝ ∞ χ) (hG : IsCompact G) (hGF : G ⊆ F.sets 0)
    (hGχ : ∀ z ∈ normalizedShapeSpace (m + 2), z ∉ G → χ =ᶠ[𝓝 z] 0) (l : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ y ∈ F.sets 0, ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ r ≤ l,
      Integrable (fun z => ‖iteratedFDeriv ℝ r (fun x : Shell (m + 2) =>
        ∑ π : Equiv.Perm (Fin (m + 2)), bump χ e y w (x ∘ π)) z‖ ^ 2) (reference c hn) ∧
      (∫ z, ‖iteratedFDeriv ℝ r (fun x : Shell (m + 2) =>
        ∑ π : Equiv.Perm (Fin (m + 2)), bump χ e y w (x ∘ π)) z‖ ^ 2 ∂reference c hn) ≤
        C * w ^ 7 * (w⁻¹) ^ (2 * r) := by
  obtain ⟨D, hD, hBound⟩ := bump_integrated_derivative_bound c hn F e hχ hG hGF hGχ l
  let K : ℝ := Fintype.card (Equiv.Perm (Fin (m + 2)))
  have hK : 0 ≤ K := by positivity
  refine ⟨K ^ 2 * D, mul_nonneg (sq_nonneg _) hD, ?_⟩
  intro y hy w hw hw₁ r hr
  let μ := reference c hn
  let f := bump χ e y w
  let g (z : Shell (m + 2)) := ‖iteratedFDeriv ℝ r f z‖ ^ 2
  let h (z : Shell (m + 2)) := ∑ π : Equiv.Perm (Fin (m + 2)), f (z ∘ π)
  let d (z : Shell (m + 2)) := ‖iteratedFDeriv ℝ r h z‖ ^ 2
  obtain ⟨hg, hGint⟩ := hBound y hy hw hw₁ r hr
  have hf := bump_smooth hχ e y w
  have hh : ContDiff ℝ ∞ h := ContDiff.sum fun π _ =>
    hf.comp (shellPerm π).toContinuousLinearEquiv.contDiff
  have hd : Continuous d := (hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2
  have hMP (π : Equiv.Perm (Fin (m + 2))) : MeasurePreserving (shellPerm π) μ μ :=
    ⟨(shellPerm π).continuous.measurable, reference_perm c hn π⟩
  have hInt (π : Equiv.Perm (Fin (m + 2))) : Integrable (fun z => g (z ∘ π)) μ :=
    (hMP π).integrable_comp_of_integrable hg
  have hMajor (z : Shell (m + 2)) : d z ≤ K * ∑ π : Equiv.Perm (Fin (m + 2)), g (z ∘ π) := by
    calc
      _ ≤ (∑ π : Equiv.Perm (Fin (m + 2)), ‖iteratedFDeriv ℝ r f (z ∘ π)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_derivative_perm_sum_le hf r z) 2
      _ ≤ _ := by
        simpa only [pow_one, K, Finset.card_univ, g] using
          (pow_sum_le_card_mul_sum_pow (s := Finset.univ)
            (f := fun π : Equiv.Perm (Fin (m + 2)) => ‖iteratedFDeriv ℝ r f (z ∘ π)‖)
            (fun _ _ => norm_nonneg _) 1)
  have hMajorInt : Integrable (fun z => K * ∑ π : Equiv.Perm (Fin (m + 2)), g (z ∘ π)) μ :=
    (integrable_finsetSum Finset.univ fun π _ => hInt π).const_mul K
  have hdInt : Integrable d μ := hMajorInt.mono hd.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      ((hMajor z).trans (le_abs_self _)))
  refine ⟨hdInt, (integral_mono_ae hdInt hMajorInt (ae_of_all _ hMajor)).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hInt π)]
  have hTransfer (π : Equiv.Perm (Fin (m + 2))) :
      (∫ z, g (z ∘ π) ∂μ) = ∫ z, g z ∂μ :=
    (hMP π).integral_comp (shellPerm π).toHomeomorph.toMeasurableEquiv.measurableEmbedding g
  simp_rw [hTransfer]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    K * (K * (∫ z, g z ∂μ)) ≤ K * (K * (D * w ^ 7 * (w⁻¹) ^ (2 * r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGint hK) hK
    _ = _ := by ring

end QG.Scalar.Binding.HardCellPerm
