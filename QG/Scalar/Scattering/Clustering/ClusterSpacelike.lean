import QG.Scalar.Scattering.Clustering.ClusterCoherentProduct
import QG.Scalar.Scattering.Clustering.ClusterProduct
import QG.Scalar.Scattering.DatedPackets.FieldLocalDecay
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Spacelike separation of coherent amplitudes and factorization of coherent pairings. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Topology FourierTransform

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private fieldLocal_cis_add from QG.Scalar.Scattering.DatedPackets.FieldLocalDecay

private theorem clusterSpacelike_cis_norm (x : ℝ) : ‖cis x‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

private def clusterSpacelike_integral (F : Space3 → ℂ) (t : ℝ) (b : Space3) : ℂ :=
  ∫ q, cis (-t * ‖q‖ + ⟪q,b⟫_ℝ) * F q

private def clusterSpacelike_timeCoeff (F : Space3 → ℂ) (t : ℝ) (q : Space3) : ℂ :=
  cis (-t * ‖q‖) * F q

private theorem clusterSpacelike_factor (F : Space3 → ℂ) (t : ℝ) (b : Space3) :
    clusterSpacelike_integral F t b =
      ∫ q, cis ⟪q,b⟫_ℝ * clusterSpacelike_timeCoeff F t q := by
  unfold clusterSpacelike_integral clusterSpacelike_timeCoeff
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [fieldLocal_cis_add]
  ring

private theorem clusterSpacelike_mul_integrable {F : Space3 → ℂ} (hF : Integrable F)
    {φ : Space3 → ℝ} (hφ : Continuous φ) : Integrable (fun q => cis (φ q) * F q) := by
  have h : Continuous (fun q => cis (φ q)) := by unfold cis; fun_prop
  exact hF.mono (h.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (.of_forall fun q => by simp only [norm_mul, clusterSpacelike_cis_norm, one_mul, le_refl])

private theorem clusterSpacelike_fixed_time (F : Space3 → ℂ) (t : ℝ) :
    Tendsto (clusterSpacelike_integral F t) (cocompact Space3) (𝓝 0) := by
  let a : ℝ := -(2 * Real.pi)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  let E := Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ Space3
  refine ((tendsto_integral_exp_inner_smul_cocompact (clusterSpacelike_timeCoeff F t)).comp
    E.toHomeomorph.toCocompactMap.cocompact_tendsto').congr fun b => ?_
  rw [clusterSpacelike_factor]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  change 𝐞 (-inner ℝ q (a • b)) • clusterSpacelike_timeCoeff F t q =
    cis ⟪q,b⟫_ℝ * clusterSpacelike_timeCoeff F t q
  rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
  have hScale : 2 * Real.pi * -(a * ⟪q,b⟫_ℝ) = ⟪q,b⟫_ℝ := by
    dsimp only [a]
    rw [neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  rw [hScale, cis, mul_comm Complex.I]
  rfl

private theorem clusterSpacelike_compact_time {F : Space3 → ℂ} (hF : Integrable F)
    {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in cocompact Space3, ∀ t ∈ K, ‖clusterSpacelike_integral F t b‖ < ε := by
  let A := clusterSpacelike_timeCoeff F
  let D (t s : ℝ) : ℝ := ∫ q, ‖A t q - A s q‖
  have hA (t : ℝ) : Integrable (A t) :=
    clusterSpacelike_mul_integrable hF (by fun_prop)
  have hD (s : ℝ) : Tendsto (fun t => D t s) (𝓝 s) (𝓝 0) := by
    rw [← integral_zero Space3 ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => 2 * ‖F q‖)
      (.of_forall fun t => ((hA t).sub (hA s)).norm.aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun q => ?_) (hF.norm.const_mul 2)
      (.of_forall fun q => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans_eq ?_
      simp only [A, clusterSpacelike_timeCoeff, norm_mul, clusterSpacelike_cis_norm, one_mul, two_mul]
    · have h : Continuous (fun t => ‖A t q - A s q‖) := by
        unfold A clusterSpacelike_timeCoeff cis
        fun_prop
      have hAt := h.continuousAt (x := s)
      change Tendsto (fun t => ‖A t q - A s q‖) (𝓝 s) (𝓝 ‖A s q - A s q‖) at hAt
      simpa only [sub_self, norm_zero] using hAt
  have hDiff (t s : ℝ) (b : Space3) :
      ‖clusterSpacelike_integral F t b - clusterSpacelike_integral F s b‖ ≤ D t s := by
    rw [clusterSpacelike_factor, clusterSpacelike_factor, ← integral_sub
      (clusterSpacelike_mul_integrable (hA t) (by fun_prop))
      (clusterSpacelike_mul_integrable (hA s) (by fun_prop))]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (.of_forall fun q => by
      change ‖cis ⟪q,b⟫_ℝ * A t q - cis ⟪q,b⟫_ℝ * A s q‖ = ‖A t q - A s q‖
      rw [← mul_sub, norm_mul, clusterSpacelike_cis_norm, one_mul])
  let U (s : ℝ) := {t | D t s < ε/2}
  have hU (s : ℝ) : U s ∈ 𝓝 s := (hD s).eventually (Iio_mem_nhds (half_pos hε))
  have hCover : K ⊆ ⋃ s : ℝ, interior (U s) := by
    intro s _
    exact mem_iUnion.mpr ⟨s, mem_interior_iff_mem_nhds.mpr (hU s)⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover (fun s => interior (U s))
    (fun _ => isOpen_interior) hCover
  have hSmall : ∀ᶠ b in cocompact Space3, ∀ s ∈ I, ‖clusterSpacelike_integral F s b‖ < ε/2 :=
    (eventually_all_finset I).mpr fun s _ => by
      simpa only [dist_zero_right] using
        (Metric.tendsto_nhds.mp (clusterSpacelike_fixed_time F s)) (ε/2) (half_pos hε)
  filter_upwards [hSmall] with b hb t ht
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hI ht)
  have hNear : t ∈ U s := interior_subset hts
  change D t s < ε/2 at hNear
  have h := norm_sub_le (clusterSpacelike_integral F t b - clusterSpacelike_integral F s b)
    (-clusterSpacelike_integral F s b)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  linarith [hDiff t s b, hb s hs]

private theorem clusterSpacelike_pair_integral (y z : Four) (f g : Amp) :
    pairAmp (translateAmp y f) (translateAmp z g) =
      clusterSpacelike_integral (fun q => ∑ i, conj (f q i) * g q i) (y-z).1 (y-z).2 := by
  unfold pairAmp clusterSpacelike_integral
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  have hPhase : conj (Complex.exp (-Complex.I * (minkowski y (nullVec q) : ℂ))) *
      Complex.exp (-Complex.I * (minkowski z (nullVec q) : ℂ)) =
      cis (-(y-z).1 * ‖q‖ + ⟪q,(y-z).2⟫_ℝ) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, cis]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
      Prod.fst_sub, Prod.snd_sub, minkowski, nullVec, inner_sub_right,
      real_inner_comm y.2 q, real_inner_comm z.2 q]
    push_cast
    ring
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hPhase]
  simp only [translateAmp, map_mul]
  ring

/-- At a common translation the amplitude pairing is exactly preserved. -/
theorem pairAmp_translateAmp_same (y : Four) (f g : Amp) :
    pairAmp (translateAmp y f) (translateAmp y g) = pairAmp f g := by
  rw [clusterSpacelike_pair_integral, sub_self]
  simp [clusterSpacelike_integral, pairAmp, cis]

/-- The pairing of translated amplitudes vanishes under the canonical
spacelike-square separation condition. -/
theorem pairAmp_translateAmp_tendsto_zero {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (y z : ℕ → Four)
    (hSep : Tendsto (fun m => minkowski (y m-z m) (y m-z m)) atTop atTop) :
    Tendsto (fun m => pairAmp (translateAmp (y m) f) (translateAmp (z m) g)) atTop (𝓝 0) := by
  let d (m : ℕ) := y m-z m
  let F (q : Space3) : ℂ := ∑ i, conj (f q i) * g q i
  have hF : Integrable F := amplitude_integrable hf hg
  have hSpace : Tendsto (fun m => (d m).2) atTop (cocompact Space3) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [tendsto_atTop.mp hSep (R^2+1)] with m hm
    have he : minkowski (d m) (d m) = ‖(d m).2‖^2 - (d m).1^2 := by
      rw [minkowski, real_inner_self_eq_norm_sq]
      ring
    change R^2+1 ≤ minkowski (d m) (d m) at hm
    rw [he] at hm
    change R ≤ ‖(d m).2‖
    by_contra! hlt
    have hR := (norm_nonneg (d m).2).trans hlt.le
    nlinarith only [hm, sq_nonneg (d m).1,
      (sq_le_sq₀ (norm_nonneg (d m).2) hR).mpr hlt.le]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := (mem_cocompact_iff_closedBall_compl_subset (0 : ℝ)).mp
    (fieldLocalDecay_uniform hF 0 (ε/2) (half_pos hε))
  have hBound := clusterSpacelike_compact_time hF (isCompact_closedBall (0 : ℝ) R) hε
  filter_upwards [hSpace.eventually hBound] with m hm
  rw [dist_zero_right, clusterSpacelike_pair_integral]
  by_cases ht : (d m).1 ∈ closedBall (0 : ℝ) R
  · exact hm (d m).1 ht
  · have hBig := hR ht (d m).2
    exact (by simpa only [clusterSpacelike_integral, add_zero] using hBig :
      ‖clusterSpacelike_integral F (d m).1 (d m).2‖ ≤ ε/2).trans_lt (half_lt_self hε)

private theorem clusterSpacelike_amplitude_pair_sum {ι : Type*} {f : ι → Amp}
    (hf : ∀ i, Amplitude (f i)) (s : Finset ι) :
    Amplitude (∑ i ∈ s, f i) ∧
      ∀ g : Amp, Amplitude g → pairAmp g (∑ i ∈ s, f i) = ∑ i ∈ s, pairAmp g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_amplitude, pairAmp]
  | insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    exact ⟨amplitude_add (hf i) hs.1, fun g hg => by
      rw [pair_add_right (hf i) hs.1 hg, hs.2 g hg]⟩

private theorem clusterSpacelike_pair_double_sum {k : ℕ} {f g : Fin k → Amp}
    (hf : ∀ i, Amplitude (f i)) (hg : ∀ i, Amplitude (g i)) :
    pairAmp (∑ i, f i) (∑ j, g j) = ∑ i, ∑ j, pairAmp (f i) (g j) := by
  rw [← pair_conj, (clusterSpacelike_amplitude_pair_sum hf Finset.univ).2 _
    (clusterSpacelike_amplitude_pair_sum hg Finset.univ).1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_conj, (clusterSpacelike_amplitude_pair_sum hg Finset.univ).2 _ (hf i)]

/-- The pairing of coherent products with common, pairwise spacelike-separated
sites tends to the product of the site pairings. -/
theorem tendsto_coherentProduct_inner_spacelike {H : Hilbert} (S : Sectors H)
    {k : ℕ} (f g : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) (hg : ∀ i, Amplitude (g i))
    (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun m =>
      minkowski (y m i-y m j) (y m i-y m j)) atTop atTop) :
    Tendsto (fun m =>
      ⟪S.expVec (∑ i, translateAmp (y m i) (f i)),
        S.expVec (∑ i, translateAmp (y m i) (g i))⟫_ℂ)
      atTop (𝓝 (∏ i, ⟪S.expVec (f i), S.expVec (g i)⟫_ℂ)) := by
  let F (m : ℕ) (i : Fin k) := translateAmp (y m i) (f i)
  let G (m : ℕ) (i : Fin k) := translateAmp (y m i) (g i)
  have hF (m i) : Amplitude (F m i) := translate_valid _ (hf i)
  have hG (m i) : Amplitude (G m i) := translate_valid _ (hg i)
  have hPair (i j : Fin k) : Tendsto (fun m => pairAmp (F m i) (G m j)) atTop
      (𝓝 (if i = j then pairAmp (f i) (g j) else 0)) := by
    by_cases hij : i = j
    · subst j
      simpa only [F, G, pairAmp_translateAmp_same, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => pairAmp (f i) (g i)) atTop
          (𝓝 (pairAmp (f i) (g i))))
    · simpa only [hij, ite_false] using
        pairAmp_translateAmp_tendsto_zero (hf i) (hg j) (fun m => y m i) (fun m => y m j)
          (hSep i j hij)
  have hSum : Tendsto (fun m => ∑ i, ∑ j, pairAmp (F m i) (G m j)) atTop
      (𝓝 (∑ i, ∑ j, if i = j then pairAmp (f i) (g j) else 0)) :=
    tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hPair i j
  have hDiag : (∑ i, ∑ j, if i = j then pairAmp (f i) (g j) else 0) =
      ∑ i, pairAmp (f i) (g i) := by simp
  rw [hDiag] at hSum
  have hInner (m : ℕ) : ⟪S.expVec (∑ i, F m i), S.expVec (∑ i, G m i)⟫_ℂ =
      Complex.exp (∑ i, ∑ j, pairAmp (F m i) (G m j)) := by
    rw [S.coherent_pair (clusterSpacelike_amplitude_pair_sum (hF m) Finset.univ).1
      (clusterSpacelike_amplitude_pair_sum (hG m) Finset.univ).1,
      clusterSpacelike_pair_double_sum (hF m) (hG m)]
  have hProd : (∏ i, ⟪S.expVec (f i), S.expVec (g i)⟫_ℂ) =
      Complex.exp (∑ i, pairAmp (f i) (g i)) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => S.coherent_pair (hf i) (hg i)
  change Tendsto (fun m => ⟪S.expVec (∑ i, F m i), S.expVec (∑ i, G m i)⟫_ℂ) atTop _
  simp only [hInner, hProd]
  exact Complex.continuous_exp.continuousAt.tendsto.comp hSum

/-- The pairing limit also holds for any witnesses of the canonical translated
coherent products. -/
theorem tendsto_bosonProduct_expVec_inner_spacelike {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (f g : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) (hg : ∀ i, Amplitude (g i))
    (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun m =>
      minkowski (y m i-y m j) (y m i-y m j)) atTop atTop)
    {w z : ℕ → x.H.E}
    (hw : ∀ m, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (S.expVec (f i))) (w m))
    (hz : ∀ m, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (S.expVec (g i))) (z m)) :
    Tendsto (fun m => ⟪w m, z m⟫_ℂ) atTop (𝓝 (∏ i, ⟪S.expVec (f i), S.expVec (g i)⟫_ℂ)) := by
  refine (tendsto_coherentProduct_inner_spacelike S f g hf hg y hSep).congr fun m => ?_
  rw [bosonProduct_unique S hF (hw m) (bosonProduct_freeTranslation_expVec S hF ho (y m) f hf),
    bosonProduct_unique S hF (hz m) (bosonProduct_freeTranslation_expVec S hF ho (y m) g hg)]

end QG.Scalar.Scattering
