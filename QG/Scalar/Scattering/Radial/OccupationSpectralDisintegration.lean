import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

/-! Lab-frame spectral disintegration with the canonical phase-space normalization. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The first two ordered legs determine the initial timelike chart. -/
def occupationFirstPairTimelike (n : ℕ) : Set (Shell (2+n)) :=
  {p | (fun j : Fin 2 => p (j.castAdd n)) ∈ pairTimelike}

theorem measurableSet_occupationFirstPairTimelike (n : ℕ) :
    MeasurableSet (occupationFirstPairTimelike n) := by
  have hm : Measurable (fun p : Shell (2+n) => fun j : Fin 2 => p (j.castAdd n)) := by
    rw [measurable_pi_iff]
    exact fun j => measurable_pi_apply (j.castAdd n)
  exact hm measurableSet_pairTimelike

@[simp] theorem occupationFirstPairTimelike_zero : occupationFirstPairTimelike 0 = pairTimelike := by
  ext p
  change (fun j : Fin 2 => p (j.castAdd 0)) ∈ pairTimelike ↔ p ∈ pairTimelike
  have h : (fun j : Fin 2 => p (j.castAdd 0)) = p := by
    funext j
    congr 1
  rw [h]

@[simp] theorem shell_snoc_mem_occupationFirstPairTimelike (n : ℕ) (p : Shell (2+n)) (k : Space3) :
    Fin.snoc p k ∈ occupationFirstPairTimelike (n+1) ↔ p ∈ occupationFirstPairTimelike n := by
  change (fun j : Fin 2 => (Fin.snoc p k : Shell (2+n+1)) (j.castAdd (n+1))) ∈ pairTimelike ↔
    (fun j : Fin 2 => p (j.castAdd n)) ∈ pairTimelike
  have h (j : Fin 2) : j.castAdd (n+1) = (j.castAdd n).castSucc := Fin.ext rfl
  simp only [h, Fin.snoc_castSucc]

/-- The initial timelike chart is conull for Cartesian shell volume. -/
theorem ae_occupationFirstPairTimelike (n : ℕ) :
    ∀ᵐ p : Shell (2+n) ∂volume, p ∈ occupationFirstPairTimelike n := by
  let c : Constants := ⟨1, 1, by norm_num, by norm_num⟩
  have hpair : ∀ᵐ p : Shell 2 ∂volume, p ∈ pairTimelike := by
    filter_upwards [ae_timelike_freeTotal c (n := 2) le_rfl] with p hp
    change ‖(total p).2‖ < (total p).1
    simpa only [freeTotal, show c.hbar = 1 from rfl, one_smul, total, nullVec] using hp
  have h := fin_append_volume_preserving (V := Space3) 2 n
  have hfirst : ∀ᵐ z : Shell 2 × Shell n ∂volume, z.1 ∈ pairTimelike :=
    Measure.quasiMeasurePreserving_fst.ae hpair
  have hmem : ∀ᵐ z : Shell 2 × Shell n ∂volume,
      Fin.append z.1 z.2 ∈ occupationFirstPairTimelike n := by
    filter_upwards [hfirst] with z hz
    simpa only [occupationFirstPairTimelike, mem_ofPred_eq, Fin.append_left] using hz
  rw [← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable (measurableSet_occupationFirstPairTimelike n)).mpr hmem

theorem restrict_occupationFirstPairTimelike (n : ℕ) :
    (volume : Measure (Shell (2+n))).restrict (occupationFirstPairTimelike n) = volume :=
  Measure.restrict_eq_self_of_ae_mem (ae_occupationFirstPairTimelike n)

/-- Add the last null momentum to the Lebesgue total and move its integral inside. -/
theorem lintegral_occupation_last_leg_shift {J : Four × Space3 → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ k : Space3, ∫⁻ P : Four, J (P, k) ∂volume ∂occupationLegMeasure) =
      ∫⁻ P : Four, ∫⁻ k : Space3, J (P - nullVec k, k) ∂occupationLegMeasure ∂volume := by
  have hsub : Measurable (fun z : Four × Space3 => z.1 - nullVec z.2) := by
    unfold nullVec
    fun_prop
  let G (P : Four) (k : Space3) := J (P - nullVec k, k)
  have hG : Measurable (Function.uncurry G) := hJ.comp (hsub.prodMk measurable_snd)
  have : (volume : Measure Four).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure Space3)).IsAddRightInvariant
    infer_instance
  calc
    _ = ∫⁻ k : Space3, ∫⁻ P : Four, G P k ∂volume ∂occupationLegMeasure := by
      refine lintegral_congr fun k => ?_
      have hg : Measurable (fun P : Four => G P k) :=
        hG.comp (measurable_id.prodMk measurable_const)
      have h := (measurePreserving_add_right (volume : Measure Four) (nullVec k)).lintegral_comp hg
      simpa only [G, add_sub_cancel_right] using h
    _ = _ := (lintegral_lintegral_swap (μ := (volume : Measure Four)) (ν := occupationLegMeasure)
      (f := G) hG.aemeasurable).symm

/-- Disintegration on the regular initial pair chart, keeping the fixed
canonical factor `(2π)^4` at every occupation. -/
theorem lintegral_occupation_firstPairTimelike (n : ℕ) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in occupationFirstPairTimelike n, ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p) =
      ∫⁻ P : Four, occupationFibreIntegral n P F := by
  induction n with
  | zero =>
    have hW : Measurable (fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) := by
      unfold onShell legMeasure
      fun_prop
    rw [occupationFirstPairTimelike_zero]
    calc
      _ = ∫⁻ p, F p ∂pairSpectral := by
        simpa only [pairSpectral, Pi.mul_apply] using
          (lintegral_withDensity_eq_lintegral_mul _ hW hF).symm
      _ = _ := by
        rw [lintegral_pairSpectral hF, ← lintegral_indicator isOpen_futureCone.measurableSet]
        rfl
  | succ n ih =>
    let V := (volume : Measure (Shell (2+n)))
    let K := (volume : Measure Space3)
    let U := occupationFirstPairTimelike n
    have hUn := measurableSet_occupationFirstPairTimelike (n+1)
    let T (z : Shell (2+n) × Space3) : Shell (2+n+1) := Fin.snoc z.1 z.2
    have hT : Measurable T := measurable_shell_snoc (2+n)
    let A (k : Space3) (p : Shell (2+n)) := F (Fin.snoc p k)
    have hA (k : Space3) : Measurable (A k) :=
      (hF.comp hT).comp (measurable_id.prodMk measurable_const)
    have hB (k : Space3) : Measurable (fun p : Shell (2+n) =>
        ENNReal.ofReal (legMeasure k) * A k p) :=
      measurable_const.mul (hA k)
    let J (z : Four × Space3) := occupationFibreIntegral n z.1 (A z.2)
    have harg : Measurable (fun z : (Four × Space3) × Shell (2+n) =>
        F (Fin.snoc z.2 z.1.2)) :=
      hF.comp (hT.comp (measurable_snd.prodMk measurable_fst.snd))
    have hJ : Measurable J := measurable_occupationFibreIntegral_param n measurable_fst harg
    let W (z : Shell (2+n+1)) := ENNReal.ofReal ((2 * Real.pi)^4 * onShell z) * F z
    have hW : Measurable W := by
      have htmp : Measurable (fun z : Shell (2+n+1) => ENNReal.ofReal ((2 * Real.pi)^4 * onShell z)) := by
        unfold onShell legMeasure
        fun_prop
      exact htmp.mul hF
    have hcut : T ⁻¹' occupationFirstPairTimelike (n+1) = U ×ˢ univ := by
      ext z
      simpa only [mem_preimage, mem_prod, mem_univ, and_true, T, U]
        using shell_snoc_mem_occupationFirstPairTimelike n z.1 z.2
    calc
      _ = ∫⁻ z in U ×ˢ univ, W (T z) ∂V.prod K := by
        rw [← hcut]
        exact ((shell_snoc_volume_preserving (2+n)).setLIntegral_comp_preimage hUn hW).symm
      _ = ∫⁻ k : Space3, ∫⁻ p in U,
          ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * (ENNReal.ofReal (legMeasure k) * A k p) := by
        have hWT : Measurable (fun z => W (T z)) := hW.comp hT
        rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm' _ hWT]
        refine lintegral_congr fun k => lintegral_congr fun p => ?_
        simp only [W, T, A, onShell_shell_snoc, ← mul_assoc]
        have hk : 0 ≤ legMeasure k := by unfold legMeasure; positivity
        rw [ENNReal.ofReal_mul' hk]
      _ = ∫⁻ k : Space3, ∫⁻ P : Four,
          occupationFibreIntegral n P (fun p => ENNReal.ofReal (legMeasure k) * A k p) :=
        lintegral_congr fun k => ih (hB k)
      _ = ∫⁻ k : Space3, ∫⁻ P : Four, J (P, k) ∂volume ∂occupationLegMeasure := by
        simp_rw [occupationFibreIntegral_const_mul n _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        unfold occupationLegMeasure
        rw [lintegral_withDensity_eq_lintegral_mul _ measurable_occupationLegWeight
          hJ.lintegral_prod_left]
        rfl
      _ = _ := lintegral_occupation_last_leg_shift hJ

/-- The full Cartesian shell density with the normalization used in the
canonical conservation measure. -/
def occupationSpectralMeasure (n : ℕ) : Measure (Shell (2+n)) :=
  volume.withDensity (fun p => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p))

theorem lintegral_occupation_full_shell (n : ℕ) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Shell (2+n), ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p) =
      ∫⁻ P : Four, occupationFibreIntegral n P F := by
  have h := lintegral_occupation_firstPairTimelike n hF
  rw [restrict_occupationFirstPairTimelike n] at h
  exact h

theorem lintegral_occupationSpectralMeasure (n : ℕ) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationSpectralMeasure n) =
      ∫⁻ P : Four, occupationFibreIntegral n P F := by
  have hW : Measurable (fun p : Shell (2+n) => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  rw [occupationSpectralMeasure, lintegral_withDensity_eq_lintegral_mul _ hW hF]
  exact lintegral_occupation_full_shell n hF

/-- A jointly measurable test can also depend on the total, which is fixed
in each conditional integral. -/
theorem lintegral_occupationSpectralMeasure_total (n : ℕ)
    {F : Four × Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (total p, p) ∂occupationSpectralMeasure n) =
      ∫⁻ P : Four, occupationFibreIntegral n P (fun p => F (P, p)) := by
  have ht : Measurable (total (n := 2+n)) := by unfold total nullVec; fun_prop
  have htest : Measurable (fun p : Shell (2+n) => F (total p, p)) :=
    hF.comp (ht.prodMk measurable_id)
  rw [lintegral_occupationSpectralMeasure n htest]
  exact lintegral_congr fun P => occupationFibreIntegral_congr_total n P
    (fun p hp => by rw [hp])

end QG.Scalar.Scattering
