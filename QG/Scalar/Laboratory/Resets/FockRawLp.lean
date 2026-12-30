import QG.Scalar.Laboratory.Resets.FockEnergyRows
import QG.Boson.Removal.Normal
import QG.Boson.Coordinates

/-! Continuous fixed-sector maps for mode removal and for tensoring a fixed
removed mode with a surviving Fock sector. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Boson Boson.Removal Recognition

variable {H : Hilbert} (S : Sectors H)

private theorem fixedSector_mass_le (n : ℕ) (v : H.E) :
    (sectorInner (S.wave n v) (S.wave n v)).re ≤ ‖v‖ ^ 2 := by
  have hs := Complex.hasSum_re (S.inner v v)
  have hnorm : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [hnorm] at hs
  rw [← hs.tsum_eq]
  have hnonneg (k : ℕ) : 0 ≤ (sectorInner (S.wave k v) (S.wave k v)).re := by
    rw [← sector_integral_sq (S.valid k v)]
    exact integral_nonneg fun _ => sq_nonneg _
  simpa using hs.summable.sum_le_tsum {n} (fun j _ => hnonneg j)

private theorem fixedSectorCLM_aux {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : H.E → X → ℂ) (hf : ∀ v, MemLp (f v) 2 μ)
    (ha : ∀ v w, f (v + w) =ᵐ[μ] f v + f w) (hs : ∀ (c : ℂ) v, f (c • v) =ᵐ[μ] c • f v)
    {C : ℝ} (hb : ∀ v, ‖sqRep μ (f v)‖ ≤ C * ‖v‖) :
    ∃ T : H.E →L[ℂ] Lp ℂ 2 μ, ∀ v, ⇑(T v) =ᵐ[μ] f v := by
  let T : H.E →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v => sqRep μ (f v)
      map_add' := fun v w => Lp.ext <| calc
        ⇑(sqRep μ (f (v + w))) =ᵐ[μ] f (v + w) := sqCoe (hf (v + w))
        _ =ᵐ[μ] f v + f w := ha v w
        _ =ᵐ[μ] ⇑(sqRep μ (f v)) + ⇑(sqRep μ (f w)) :=
          ((sqCoe (hf v)).add (sqCoe (hf w))).symm
        _ =ᵐ[μ] ⇑(sqRep μ (f v) + sqRep μ (f w)) := (Lp.coeFn_add _ _).symm
      map_smul' := fun c v => Lp.ext <| calc
        ⇑(sqRep μ (f (c • v))) =ᵐ[μ] f (c • v) := sqCoe (hf (c • v))
        _ =ᵐ[μ] c • f v := hs c v
        _ =ᵐ[μ] c • ⇑(sqRep μ (f v)) := ((sqCoe (hf v)).const_smul c).symm
        _ =ᵐ[μ] ⇑(c • sqRep μ (f v)) := (Lp.coeFn_smul _ _).symm }
  exact ⟨T.mkContinuous C hb, fun v => sqCoe (hf v)⟩

private theorem rawMem (n : ℕ) (v : H.E) :
    MemLp (fun p : Modes 1 × Modes n => raw (S.wave (1 + n) v) p.1 p.2) 2 ((dm 1).prod (dm n)) :=
  (((sector_memLp (S.valid (1 + n) v)).comp_measurePreserving (join_preserving 1 n)).const_mul _)

private theorem rawNorm_le (n : ℕ) (v : H.E) :
    ‖sqRep ((dm 1).prod (dm n)) (fun p => raw (S.wave (1 + n) v) p.1 p.2)‖ ≤
      Real.sqrt (((1 + n).factorial : ℝ) / n.factorial) * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [sqNorm (rawMem S n v)]
  simp only [raw, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hj : MeasurePreserving (joinEquiv 1 n) ((dm 1).prod (dm n)) (dm (1 + n)) := by
    simpa only [show (joinEquiv 1 n : Modes 1 × Modes n → Modes (1 + n)) =
      Function.uncurry join from funext fun p => joinEquiv_apply p] using join_preserving 1 n
  have hint := hj.integral_comp' (fun p : Modes (1 + n) => ‖S.wave (1 + n) v p.1 p.2‖ ^ 2)
  simp only [joinEquiv_apply] at hint
  rw [integral_const_mul, hint, sector_integral_sq (S.valid (1 + n) v)]
  exact mul_le_mul_of_nonneg_left (fixedSector_mass_le S _ _) (sq_nonneg _)

private theorem rawSectorMap_exists (n : ℕ) :
    ∃ T : H.E →L[ℂ] Lp ℂ 2 ((dm 1).prod (dm n)), ∀ v,
      ⇑(T v) =ᵐ[(dm 1).prod (dm n)] fun p => raw (S.wave (1 + n) v) p.1 p.2 := by
  apply fixedSectorCLM_aux _ (rawMem S n)
    (C := Real.sqrt (((1+n).factorial : ℝ) / n.factorial))
  · intro v w
    filter_upwards [ae_join (d := 1) (S.wave_add (1 + n) v w)] with p hp
    simp only [raw, hp, Pi.add_apply, mul_add]
  · intro c v
    filter_upwards [ae_join (d := 1) (S.wave_smul (1 + n) c v)] with p hp
    simp only [raw, hp, Pi.smul_apply, smul_eq_mul]
    ring
  · exact rawNorm_le S n

private def rawSectorMap (n : ℕ) : H.E →L[ℂ] Lp ℂ 2 ((dm 1).prod (dm n)) :=
  (rawSectorMap_exists S n).choose

private theorem rawSectorMap_ae (n : ℕ) (v : H.E) :
    ⇑(rawSectorMap S n v) =ᵐ[(dm 1).prod (dm n)] fun p => raw (S.wave (1 + n) v) p.1 p.2 :=
  (rawSectorMap_exists S n).choose_spec v

private theorem tensorSectorMem (n : ℕ) {u : Amp} (hu : Amplitude u) (v : H.E) :
    MemLp (fun p : Modes 1 × Modes n => modeProd u p.1 * S.wave n v p.2.1 p.2.2) 2 ((dm 1).prod (dm n)) := by
  have h1 := modeProd_memLp (d := 1) hu
  have h2 := sector_memLp (S.valid n v)
  rw [memLp_two_iff_integrable_sq_norm]
  · simp only [norm_mul, mul_pow]
    exact (h1.integrable_norm_pow (by decide : 2 ≠ 0)).mul_prod
      (h2.integrable_norm_pow (by decide : 2 ≠ 0))
  · exact (h1.aestronglyMeasurable.comp_fst).mul h2.aestronglyMeasurable.comp_snd

private theorem tensorSectorNorm_le (n : ℕ) {u : Amp} (hu : Amplitude u) (v : H.E) :
    ‖sqRep ((dm 1).prod (dm n)) (fun p => modeProd u p.1 * S.wave n v p.2.1 p.2.2)‖ ≤
      Real.sqrt (∫ k : Modes 1, ‖modeProd u k‖ ^ 2 ∂dm 1) * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [sqNorm (tensorSectorMem S n hu v), mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [norm_mul, mul_pow]
  rw [integral_prod_mul (fun k : Modes 1 => ‖modeProd u k‖ ^ 2)
    (fun p : Modes n => ‖S.wave n v p.1 p.2‖ ^ 2), sector_integral_sq (S.valid n v)]
  exact mul_le_mul_of_nonneg_left (fixedSector_mass_le S n v) (integral_nonneg fun _ => sq_nonneg _)

private theorem tensorSectorMap_exists (n : ℕ) {u : Amp} (hu : Amplitude u) :
    ∃ T : H.E →L[ℂ] Lp ℂ 2 ((dm 1).prod (dm n)), ∀ v,
      ⇑(T v) =ᵐ[(dm 1).prod (dm n)] fun p => modeProd u p.1 * S.wave n v p.2.1 p.2.2 := by
  refine fixedSectorCLM_aux _ (tensorSectorMem S n hu) ?_ ?_
    (C := Real.sqrt (∫ k : Modes 1, ‖modeProd u k‖ ^ 2 ∂dm 1)) (tensorSectorNorm_le S n hu)
  · intro v w
    have hv : ∀ᵐ p : Modes n ∂dm n, S.wave n (v+w) p.1 = (S.wave n v + S.wave n w) p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (S.wave_add n v w)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hv] with p hp
    simp only [hp, Pi.add_apply, mul_add]
  · intro c v
    have hv : ∀ᵐ p : Modes n ∂dm n, S.wave n (c • v) p.1 = (c • S.wave n v) p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (S.wave_smul n c v)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hv] with p hp
    simp only [hp, Pi.smul_apply, smul_eq_mul]
    ring

private def tensorSectorMap (n : ℕ) {u : Amp} (hu : Amplitude u) : H.E →L[ℂ] Lp ℂ 2 ((dm 1).prod (dm n)) :=
  (tensorSectorMap_exists S n hu).choose

private theorem tensorSectorMap_ae (n : ℕ) {u : Amp} (hu : Amplitude u) (v : H.E) :
    ⇑(tensorSectorMap S n hu v) =ᵐ[(dm 1).prod (dm n)] fun p => modeProd u p.1 * S.wave n v p.2.1 p.2.2 :=
  (tensorSectorMap_exists S n hu).choose_spec v

end QG.Scalar.Laboratory
