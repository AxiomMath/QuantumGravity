import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathMoments
import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBodyEffect

/-! Tensorization of the conditional square budgets on the original
finite stationary Haar tuple. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Evaporation.ScalarProductVariance

open QG.Scalar.Microscopic

variable {Level : Type*} {dim : Level → ℕ}

private theorem integrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {g : X → ℝ} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Average a real test over one independent original source mixer. -/
def average (i : Level) (f : MixerTuple dim → ℝ) (z : MixerTuple dim) : ℝ :=
  ∫ u, f (Function.update z i u) ∂levelMixerHaar (dim i)

private theorem average_continuous [Fintype Level] (i : Level) {f : MixerTuple dim → ℝ} (hf : Continuous f) :
    Continuous (average i f) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
  exact continuous_of_dominated
    (fun z => (hf.comp (continuous_const.update i continuous_id)).aestronglyMeasurable)
    (fun z => Filter.Eventually.of_forall fun u => hC (Set.mem_range_self (Function.update z i u)))
    (integrable_const C) (Filter.Eventually.of_forall fun u => hf.comp (continuous_id.update i continuous_const))

private theorem average_sub (i : Level) {f g : MixerTuple dim → ℝ}
    (hf : Continuous f) (hg : Continuous g) (z : MixerTuple dim) :
    average i (f - g) z = average i f z - average i g z := by
  exact integral_sub (integrable_continuous (hf.comp (continuous_const.update i continuous_id)))
    (integrable_continuous (hg.comp (continuous_const.update i continuous_id)))

private theorem average_update_self (i : Level) (f : MixerTuple dim → ℝ)
    (z : MixerTuple dim) (v : LevelMixer (dim i)) :
    average i f (Function.update z i v) = average i f z := by
  simp only [average, Function.update_idem]

private theorem average_comm {i j : Level} (hij : i ≠ j)
    {f : MixerTuple dim → ℝ} (hf : Continuous f) (z : MixerTuple dim) :
    average i (average j f) z = average j (average i f) z := by
  let g (p : LevelMixer (dim i) × LevelMixer (dim j)) :=
    f (Function.update (Function.update z i p.1) j p.2)
  have hg : Continuous g :=
    hf.comp (((continuous_const (y := z)).update i continuous_fst).update j continuous_snd)
  change (∫ u, ∫ v, g (u, v) ∂levelMixerHaar (dim j) ∂levelMixerHaar (dim i)) = _
  rw [← integral_prod g (integrable_continuous hg),
    integral_prod_symm g (integrable_continuous hg)]
  simp only [g, average, Function.update_comm hij]

private theorem average_mono (i : Level) {f g : MixerTuple dim → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, f z ≤ g z) (z : MixerTuple dim) :
    average i f z ≤ average i g z :=
  integral_mono (integrable_continuous (hf.comp (continuous_const.update i continuous_id)))
    (integrable_continuous (hg.comp (continuous_const.update i continuous_id))) (fun u => h (Function.update z i u))

private theorem average_const (i : Level) (c : ℝ) (z : MixerTuple dim) :
    average i (fun _ => c) z = c := by
  simp [average, probReal_univ]

/-- The conditional variance is computed at every fixed complement of the
redrawn source. -/
def slice (f : MixerTuple dim → ℝ) (i : Level) : MixerTuple dim → ℝ :=
  average i (fun z => (f z - average i f z) ^ 2)

private theorem centered_sq_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : X → ℝ} (hg : Continuous g) :
    (∫ u, (g u - ∫ w, g w ∂ν) ^ 2 ∂ν) =
      (∫ u, g u ^ 2 ∂ν) - (∫ w, g w ∂ν) ^ 2 := by
  let c := ∫ u, g u ∂ν
  let g₂ (u : X) := g u ^ 2
  let g₁ (u : X) := 2 * c * g u
  let g₀ : X → ℝ := fun _ => c ^ 2
  have h₂ : Integrable g₂ ν := integrable_continuous (hg.pow 2)
  have h₁ : Integrable g₁ ν := integrable_continuous (continuous_const.mul hg)
  change (∫ u, (g u - c) ^ 2 ∂ν) = _
  calc
    _ = ∫ u, (g₂ - g₁ + g₀) u ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => by simp only [Pi.add_apply, Pi.sub_apply, g₀, g₁, g₂]; ring
    _ = (∫ u, (g₂ - g₁) u ∂ν) + ∫ u, g₀ u ∂ν :=
      integral_add (h₂.sub h₁) (integrable_const _)
    _ = _ := by
      simp only [Pi.sub_apply]
      rw [integral_sub h₂ h₁]
      unfold g₁ g₀
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
      change _ - 2 * c * c + c ^ 2 = _ - c ^ 2
      ring

private theorem slice_eq (i : Level) {f : MixerTuple dim → ℝ} (hf : Continuous f)
    (z : MixerTuple dim) :
    slice f i z = average i (fun z => f z ^ 2) z - (average i f z) ^ 2 := by
  let g (u : LevelMixer (dim i)) := f (Function.update z i u)
  have hg : Continuous g := hf.comp (continuous_const.update i continuous_id)
  change (∫ u, (g u - average i f (Function.update z i u)) ^ 2 ∂levelMixerHaar (dim i)) = _
  simp only [average_update_self]
  exact centered_sq_eq hg

private theorem average_sq_le (i : Level) {f : MixerTuple dim → ℝ} (hf : Continuous f)
    (z : MixerTuple dim) :
    (average i f z) ^ 2 ≤ average i (fun z => f z ^ 2) z := by
  apply sub_nonneg.mp
  rw [← slice_eq i hf z]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem slice_average_le [Fintype Level] {i j : Level} (hij : i ≠ j)
    {f : MixerTuple dim → ℝ} (hf : Continuous f) (z : MixerTuple dim) :
    slice (average j f) i z ≤ average j (slice f i) z := by
  let g : MixerTuple dim → ℝ := f - average i f
  have hg : Continuous g := hf.sub (average_continuous i hf)
  have he (w : MixerTuple dim) :
      average j f w - average i (average j f) w = average j g w := by
    rw [average_comm hij hf w, average_sub j hf (average_continuous i hf)]
  unfold slice
  simp_rw [he]
  refine (average_mono i ((average_continuous j hg).pow 2)
    (average_continuous j (hg.pow 2)) (average_sq_le j hg) z).trans_eq ?_
  exact average_comm hij (hg.pow 2) z

variable [Fintype Level]

private def variance (f : MixerTuple dim → ℝ) : ℝ :=
  (∫ z, f z ^ 2 ∂mixerTupleHaar dim) - (∫ z, f z ∂mixerTupleHaar dim) ^ 2

private theorem variance_eq (i : Level) {f : MixerTuple dim → ℝ} (hf : Continuous f) :
    variance f = variance (average i f) + ∫ z, slice f i z ∂mixerTupleHaar dim := by
  let g := average i (fun z => f z ^ 2)
  let h (z : MixerTuple dim) := average i f z ^ 2
  have hg : Integrable g (mixerTupleHaar dim) :=
    integrable_continuous (average_continuous i (hf.pow 2))
  have hh : Integrable h (mixerTupleHaar dim) :=
    integrable_continuous ((average_continuous i hf).pow 2)
  have he : (∫ z, slice f i z ∂mixerTupleHaar dim) =
      (∫ z, g z ∂mixerTupleHaar dim) - ∫ z, h z ∂mixerTupleHaar dim := by
    calc
      _ = ∫ z, (g - h) z ∂mixerTupleHaar dim :=
        integral_congr_ae (Filter.Eventually.of_forall (slice_eq i hf))
      _ = _ := integral_sub hg hh
  rw [he]
  unfold variance g h
  rw [show (∫ z, average i f z ∂mixerTupleHaar dim) = (∫ z, f z ∂mixerTupleHaar dim) from
    (mixerTupleHaar_integral_update hf i).symm]
  rw [show (∫ z, average i (fun z => f z ^ 2) z ∂mixerTupleHaar dim) =
    (∫ z, f z ^ 2 ∂mixerTupleHaar dim) from (mixerTupleHaar_integral_update (hf.pow 2) i).symm]
  ring

private theorem eq_const_of_fixed {f : MixerTuple dim → ℝ}
    (h : ∀ i z u, f (Function.update z i u) = f z) (z w : MixerTuple dim) :
    f z = f w := by
  classical
  have hs : ∀ s : Finset Level, ∀ z,
      (∀ i ∉ s, z i = w i) → f z = f w := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      congr 1
      exact funext fun i => hz i (by simp)
    | @insert i s hi ih =>
      intro z hz
      rw [← h i z (w i)]
      apply ih
      intro j hj
      by_cases hj' : j = i
      · subst j; simp
      · exact (Function.update_of_ne hj' _ _).trans (hz j (by simp [hj, hj']))
  exact hs Finset.univ z (by simp)

private theorem variance_bound_of_fixed {f : MixerTuple dim → ℝ} {budget : Level → ℝ}
    (S : Finset Level) (hf : Continuous f)
    (hfixed : ∀ i ∉ S, ∀ z u, f (Function.update z i u) = f z)
    (hbudget : ∀ i ∈ S, ∀ z, slice f i z ≤ budget i) :
    variance f ≤ ∑ i ∈ S, budget i := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have h : ∀ i z u, f (Function.update z i u) = f z := fun i => hfixed i (by simp)
    let z₀ : MixerTuple dim := fun _ => 1
    have he : f = fun _ => f z₀ := funext fun z => eq_const_of_fixed h z z₀
    rw [he]
    simp [variance, probReal_univ]
  | @insert j S hj ih =>
    rw [variance_eq j hf, Finset.sum_insert hj]
    have hnext : variance (average j f) ≤ ∑ i ∈ S, budget i := by
      apply ih (average_continuous j hf)
      · intro i hi z u
        by_cases hij : i = j
        · subst i; exact average_update_self j f z u
        · have hi' : i ∉ insert j S := by simp [hi, hij]
          unfold average
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun v => by
            change f (Function.update (Function.update z i u) j v) = f (Function.update z j v)
            rw [Function.update_comm hij, hfixed i hi' _ _]
      · intro i hi z
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        refine (slice_average_le hij hf z).trans ?_
        have hc : Continuous (slice f i) :=
          average_continuous _ ((hf.sub (average_continuous i hf)).pow 2)
        exact (average_mono j hc continuous_const (hbudget i (Finset.mem_insert_of_mem hi)) z).trans_eq
          (average_const j (budget i) z)
    have hlast : (∫ z, slice f j z ∂mixerTupleHaar dim) ≤ budget j := by
      have hc : Continuous (slice f j) :=
        average_continuous _ ((hf.sub (average_continuous j hf)).pow 2)
      exact (integral_mono (integrable_continuous hc) (integrable_const (budget j))
        (hbudget j (Finset.mem_insert_self _ _))).trans_eq (by simp [probReal_univ])
    linarith

/-- A sum of uniform conditional square budgets controls the full variance
on the common finite Haar draw. -/
theorem integral_centered_sq_le {f : MixerTuple dim → ℝ} {budget : Level → ℝ}
    (hf : Continuous f) (hbudget : ∀ i z, slice f i z ≤ budget i) :
    (∫ z, (f z - ∫ u, f u ∂mixerTupleHaar dim) ^ 2 ∂mixerTupleHaar dim) ≤ ∑ i, budget i := by
  rw [centered_sq_eq hf]
  exact variance_bound_of_fixed Finset.univ hf (by simp) (fun i _ => hbudget i)

section Effect

open ScalarBypass (Body mix)
open private mix_continuous from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBodyEffect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A fixed-complement realization of the complete active and bypass
column at one source. The same outgoing operator measures both parts. -/
structure EffectSlice (i : Level) (column : MixerTuple dim → H) (z : MixerTuple dim) where
  spectator : QG.ScalarModel.Hilbert
  suffix : Body (dim i) spectator.E →L[ℂ] H
  active : Body (dim i) spectator.E
  bypass : H
  column_eq : ∀ u, column (Function.update z i u) = bypass + suffix (mix u active)

omit [Fintype Level] in
/-- The conditional variance of the real reading is bounded by that of
the full complex effect entry. -/
theorem EffectSlice.variance_le (i : Level) (z : MixerTuple dim)
    {column : MixerTuple dim → H} (C : EffectSlice i column z)
    (B : H →L[ℂ] H) (hn : 2 ≤ dim i) :
    slice (fun U => (⟪column U, B (column U)⟫_ℂ).re) i z ≤
      3 * ((dim i : ℝ) * ‖C.suffix.adjoint.comp (B.comp C.suffix)‖ ^ 2 * ‖C.active‖ ^ 4 /
        ((dim i : ℝ) ^ 2 - 1) + 2 * (‖B‖ ^ 2 * ‖C.suffix‖ ^ 2 * ‖C.bypass‖ ^ 2 *
          ‖C.active‖ ^ 2) / (dim i : ℝ)) := by
  let X (u : LevelMixer (dim i)) := C.bypass + C.suffix (mix u C.active)
  let f (u : LevelMixer (dim i)) := ⟪X u, B (X u)⟫_ℂ
  let ν := levelMixerHaar (dim i)
  have hX : Continuous X := continuous_const.add (C.suffix.continuous.comp
    (mix_continuous C.active))
  have hfc : Continuous f := hX.inner (B.continuous.comp hX)
  have hfi : Integrable f ν := hfc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hRe : (∫ u, (f u).re ∂ν) = (∫ u, f u ∂ν).re := integral_re hfi
  have hs : slice (fun U => (⟪column U, B (column U)⟫_ℂ).re) i z =
      ∫ u, ((f u).re - (∫ v, f v ∂ν).re) ^ 2 ∂ν := by
    change (∫ u, ((⟪column (Function.update z i u), B (column (Function.update z i u))⟫_ℂ).re -
      average i (fun U => (⟪column U, B (column U)⟫_ℂ).re) (Function.update z i u)) ^ 2 ∂ν) = _
    simp only [average, Function.update_idem, C.column_eq]
    exact congrArg (fun q : ℝ => ∫ u, ((f u).re - q) ^ 2 ∂ν) hRe
  rw [hs]
  refine le_trans ?_ (ScalarBodyEffect.affine_variance hn C.suffix B C.active C.bypass)
  apply integral_mono (integrable_continuous (((Complex.continuous_re.comp hfc).sub continuous_const).pow 2))
    (integrable_continuous ((hfc.sub continuous_const).norm.pow 2))
  intro u
  change ((f u).re - (∫ v, f v ∂ν).re) ^ 2 ≤ ‖f u - ∫ v, f v ∂ν‖ ^ 2
  rw [← Complex.sub_re, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The physical source cuts on the common grid provide the whole retained
effect variance. Each slice may have its own spectator Hilbert space. -/
theorem retained_effect_variance {column : MixerTuple dim → H} (hc : Continuous column)
    (B : H →L[ℂ] H) (Hcut : ∀ i z, EffectSlice i column z)
    (hn : ∀ i, 2 ≤ dim i) {budget : Level → ℝ}
    (hb : ∀ i z, let C := Hcut i z
      3 * ((dim i : ℝ) * ‖C.suffix.adjoint.comp (B.comp C.suffix)‖ ^ 2 * ‖C.active‖ ^ 4 /
        ((dim i : ℝ) ^ 2 - 1) + 2 * (‖B‖ ^ 2 * ‖C.suffix‖ ^ 2 * ‖C.bypass‖ ^ 2 *
          ‖C.active‖ ^ 2) / (dim i : ℝ)) ≤ budget i) :
    let f (z : MixerTuple dim) := (⟪column z, B (column z)⟫_ℂ).re
    (∫ z, (f z - ∫ u, f u ∂mixerTupleHaar dim) ^ 2 ∂mixerTupleHaar dim) ≤
      ∑ i, budget i :=
  integral_centered_sq_le (Complex.continuous_re.comp (hc.inner (B.continuous.comp hc))) fun i z =>
    ((Hcut i z).variance_le i z B (hn i)).trans (hb i z)

omit [Fintype Level] in
/-- The norm-one strict suffix, active column and bypass give a
dimension-explicit conditional budget. -/
theorem EffectSlice.variance_le_of_contractions (i : Level) (z : MixerTuple dim)
    {column : MixerTuple dim → H} (C : EffectSlice i column z)
    (B : H →L[ℂ] H) (hn : 2 ≤ dim i)
    (hT : ‖C.suffix‖ ≤ 1) (hv : ‖C.active‖ ≤ 1) (hb : ‖C.bypass‖ ≤ 1) :
    slice (fun U => (⟪column U, B (column U)⟫_ℂ).re) i z ≤ 12 * ‖B‖ ^ 2 / (dim i : ℝ) := by
  have hD : ‖C.suffix.adjoint.comp (B.comp C.suffix)‖ ≤ ‖B‖ := by
    refine (C.suffix.adjoint.opNorm_comp_le (B.comp C.suffix)).trans ?_
    rw [show ‖C.suffix.adjoint‖ = ‖C.suffix‖ from
      ContinuousLinearMap.adjoint.norm_map _]
    calc
      _ ≤ 1 * (‖B‖ * 1) := by
        gcongr
        exact (B.opNorm_comp_le C.suffix).trans
          (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
      _ = _ := by ring
  have hdim : (2 : ℝ) ≤ (dim i : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < dim i := by linarith
  have hden : 0 < ((dim i : ℝ) ^ 2 - 1) := by nlinarith
  have hratio : (dim i : ℝ) / ((dim i : ℝ) ^ 2 - 1) ≤ 2 / (dim i : ℝ) := by
    apply (div_le_div_iff₀ hden hpos).2
    nlinarith
  have hq : (dim i : ℝ) * ‖C.suffix.adjoint.comp (B.comp C.suffix)‖ ^ 2 * ‖C.active‖ ^ 4 /
      ((dim i : ℝ) ^ 2 - 1) ≤ (2 / (dim i : ℝ)) * ‖B‖ ^ 2 := by
    rw [mul_assoc, mul_div_right_comm]
    refine mul_le_mul hratio ?_ (by positivity) (by positivity)
    calc
      _ ≤ ‖B‖ ^ 2 * 1 ^ 4 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2)
          (pow_le_pow_left₀ (norm_nonneg _) hv 4) (by positivity) (by positivity)
      _ = _ := by simp
  have hr : 2 * (‖B‖ ^ 2 * ‖C.suffix‖ ^ 2 * ‖C.bypass‖ ^ 2 * ‖C.active‖ ^ 2) / (dim i : ℝ) ≤
      (2 / (dim i : ℝ)) * ‖B‖ ^ 2 := by
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ ‖B‖ ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 := by gcongr
      _ = _ := by simp
  exact (C.variance_le i z B hn).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hq hr) (by norm_num)).trans_eq (by ring))

omit [CompleteSpace H] in
private theorem read_sub_le (B : H →L[ℂ] H) (v w : H) :
    |(⟪v, B v⟫_ℂ).re - (⟪w, B w⟫_ℂ).re| ≤ ‖B‖ * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  rw [← Complex.sub_re]
  have he : ⟪v, B v⟫_ℂ - ⟪w, B w⟫_ℂ = ⟪v - w, B v⟫_ℂ + ⟪w, B (v - w)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    abel
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  calc
    _ ≤ ‖v - w‖ * (‖B‖ * ‖v‖) + ‖w‖ * (‖B‖ * ‖v - w‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (B.le_opNorm (v - w)) (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace H] in
/-- Pay for omitted histories in the squared error of the original
measurement, including their interference with the retained column. -/
theorem actual_effect_sq_le
    (actual kept : MixerTuple dim → H) (B : H →L[ℂ] H) {R target w η : ℝ}
    (ha : ∀ z, ‖actual z‖ ≤ R) (hk : ∀ z, ‖kept z‖ ≤ R)
    (hactual : Continuous actual) (hkept : Continuous kept)
    (homit : (∫ z, ‖actual z - kept z‖ ^ 2 ∂mixerTupleHaar dim) ≤ η)
    (hretained : (∫ z, ((⟪kept z, B (kept z)⟫_ℂ).re - target) ^ 2
      ∂mixerTupleHaar dim) ≤ w) :
    (∫ z, ((⟪actual z, B (actual z)⟫_ℂ).re - target) ^ 2 ∂mixerTupleHaar dim) ≤
      2 * w + 8 * (‖B‖ * R) ^ 2 * η := by
  let ν := mixerTupleHaar dim
  let f (z : MixerTuple dim) := (⟪actual z, B (actual z)⟫_ℂ).re
  let g (z : MixerTuple dim) := (⟪kept z, B (kept z)⟫_ℂ).re
  let δ (z : MixerTuple dim) := ‖actual z - kept z‖
  have hf : Continuous f := Complex.continuous_re.comp (hactual.inner (B.continuous.comp hactual))
  have hg : Continuous g := Complex.continuous_re.comp (hkept.inner (B.continuous.comp hkept))
  have hδ : Continuous δ := (hactual.sub hkept).norm
  have hfI : Integrable (fun z => (f z - target) ^ 2) ν :=
    integrable_continuous ((hf.sub continuous_const).pow 2)
  have hgI : Integrable (fun z => (g z - target) ^ 2) ν :=
    integrable_continuous ((hg.sub continuous_const).pow 2)
  have hδI : Integrable (fun z => δ z ^ 2) ν := integrable_continuous (hδ.pow 2)
  change (∫ z, (f z - target) ^ 2 ∂ν) ≤ _
  calc
    _ ≤ ∫ z, 2 * (g z - target) ^ 2 + (8 * (‖B‖ * R) ^ 2) * δ z ^ 2 ∂ν := by
      apply integral_mono hfI ((hgI.const_mul 2).add (hδI.const_mul _))
      intro z
      have h₁ : |f z - g z| ≤ (2 * ‖B‖ * R) * δ z := by
        refine (read_sub_le B (actual z) (kept z)).trans ?_
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [show 2 * ‖B‖ * R = ‖B‖ * (R + R) by ring]
        exact mul_le_mul_of_nonneg_left (add_le_add (ha z) (hk z)) (norm_nonneg _)
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      rw [sq_abs, mul_pow] at h₂
      change (f z - target) ^ 2 ≤ 2 * (g z - target) ^ 2 + 8 * (‖B‖ * R) ^ 2 * δ z ^ 2
      nlinarith [sq_nonneg (f z - g z - (g z - target))]
    _ = 2 * (∫ z, (g z - target) ^ 2 ∂ν) + (8 * (‖B‖ * R) ^ 2) *
        (∫ z, δ z ^ 2 ∂ν) := by
      rw [integral_add (hgI.const_mul 2) (hδI.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hretained (by norm_num))
      (mul_le_mul_of_nonneg_left homit (by positivity))


/-- The scalar input for the simultaneous menu on the original product
Haar measure. The finite strict-slice budget, deterministic mean error
and omitted coherent mass are all paid on that same law. -/
theorem actual_effect_menu_moment
    (actual kept : MixerTuple dim → H) (B : H →L[ℂ] H)
    (C : ∀ i z, EffectSlice i kept z) (hn : ∀ i, 2 ≤ dim i)
    (hsuffix : ∀ i z, ‖(C i z).suffix‖ ≤ 1)
    (hactive : ∀ i z, ‖(C i z).active‖ ≤ 1)
    (hbypass : ∀ i z, ‖(C i z).bypass‖ ≤ 1)
    {R target bias η : ℝ}
    (ha : ∀ z, ‖actual z‖ ≤ R) (hk : ∀ z, ‖kept z‖ ≤ R)
    (hactual : Continuous actual) (hkept : Continuous kept)
    (homit : (∫ z, ‖actual z - kept z‖ ^ 2 ∂mixerTupleHaar dim) ≤ η)
    (hmean : ((∫ z, (⟪kept z, B (kept z)⟫_ℂ).re ∂mixerTupleHaar dim) - target) ^ 2 ≤ bias) :
    (∫⁻ z, ENNReal.ofReal (((⟪actual z, B (actual z)⟫_ℂ).re - target) ^ 2)
      ∂mixerTupleHaar dim) ≤ ENNReal.ofReal
        (2 * ((∑ i, 12 * ‖B‖ ^ 2 / (dim i : ℝ)) + bias) + 8 * (‖B‖ * R) ^ 2 * η) := by
  let ν := mixerTupleHaar dim
  let g (z : MixerTuple dim) := (⟪kept z, B (kept z)⟫_ℂ).re
  let m : ℝ := ∫ z, g z ∂ν
  have hg : Continuous g := Complex.continuous_re.comp (hkept.inner (B.continuous.comp hkept))
  have hvar := integral_centered_sq_le hg (fun i z =>
    (C i z).variance_le_of_contractions i z B (hn i)
      (hsuffix i z) (hactive i z) (hbypass i z))
  have hshift := centered_sq_eq (ν := ν)
    (show Continuous (fun z => g z - target) from hg.sub continuous_const)
  have hm : (∫ z, g z - target ∂ν) = m - target := by
    rw [integral_sub (integrable_continuous hg) (integrable_const target)]
    simp [m, probReal_univ]
  rw [hm] at hshift
  have hcenter : (∫ z, (g z - target - (m - target)) ^ 2 ∂ν) =
      ∫ z, (g z - m) ^ 2 ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  rw [hcenter] at hshift
  have htarget : (∫ z, (g z - target) ^ 2 ∂ν) ≤
      (∑ i, 12 * ‖B‖ ^ 2 / (dim i : ℝ)) + bias := by
    change (∫ z, (g z - m) ^ 2 ∂ν) ≤ _ at hvar
    change (m - target) ^ 2 ≤ bias at hmean
    change (∫ z, (g z - m) ^ 2 ∂ν) = (∫ z, (g z - target) ^ 2 ∂ν) -
      (m - target) ^ 2 at hshift
    linarith
  have hactualSq : Integrable
      (fun z => ((⟪actual z, B (actual z)⟫_ℂ).re - target) ^ 2) ν :=
    integrable_continuous
      ((Complex.continuous_re.comp (hactual.inner (B.continuous.comp hactual))).sub continuous_const |>.pow 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hactualSq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (actual_effect_sq_le actual kept B ha hk hactual hkept homit htarget)


end Effect

end QG.Scalar.Evaporation.ScalarProductVariance
