import QG.Scalar.BlackHoles.Binding.Occupation.RadialTiles

/-! Orthogonal change of radial coordinates on every physical helicity component. -/

noncomputable section

open Filter MeasureTheory Set Function QG.ScalarModel QG.Boson
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.RadialTiles

set_option maxHeartbeats 800000

variable {ι : Type} (S T : ι → Set Space3) (L : ι → ℝ)

/-- The normalized three-dimensional dilation on each target annulus. -/
def paste (f : Amp) (k : Space3) : Fibre :=
  if h : ∃ i, k ∈ T i then dilate (L h.choose) f k else 0

theorem paste_of_mem (hd : Pairwise (Disjoint on T)) (f : Amp) {i : ι} {k : Space3}
    (hk : k ∈ T i) : paste T L f k = dilate (L i) f k := by
  have h : ∃ j, k ∈ T j := ⟨i, hk⟩
  have he : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) h.choose_spec hk
  rw [paste, dite_eq_left h, he]

theorem paste_of_notMem (f : Amp) {k : Space3} (hk : k ∉ ⋃ i, T i) :
    paste T L f k = 0 :=
  dite_eq_right (mt mem_iUnion.mpr hk)

private theorem scaled_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {l : ℝ} (hl : 0 < l) (hp : ∀ k : Space3, k ∈ t ↔ l • k ∈ s)
    (F G : Space3 → E) (h : ∀ k ∈ t, G k = (l^3) • F (l • k)) :
    ∫ k in t, G k = ∫ k in s, F k := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  have he : t.indicator G = fun k => (l^3) • s.indicator F (l • k) := by
    funext k
    by_cases hk : k ∈ t
    · rw [indicator_of_mem hk, h k hk, indicator_of_mem ((hp k).mp hk)]
    · rw [indicator_of_notMem hk, indicator_of_notMem (mt (hp k).mpr hk), smul_zero]
  rw [he, integral_smul, Measure.integral_comp_smul_of_nonneg volume (s.indicator F) l
      (hR := hl.le), finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hl.ne'),
    one_smul]

private theorem scale_sq {l : ℝ} (hl : 0 < l) : (l ^ (3 / 2 : ℝ)) ^ 2 = l ^ 3 := by
  rw [← Real.rpow_mul_natCast hl.le, show 3 / 2 * ((2 : ℕ) : ℝ) = 3 by norm_num]
  exact Real.rpow_natCast _ 3

variable [Countable ι]

theorem paste_valid (hp : ∀ i, 0 < L i) (hS : ∀ i, MeasurableSet (S i))
    (hT : ∀ i, MeasurableSet (T i)) (hdS : Pairwise (Disjoint on S))
    (hdT : Pairwise (Disjoint on T)) (hm : ∀ i (k : Space3), k ∈ T i ↔ L i • k ∈ S i)
    {f : Amp} (hf : Amplitude f) : Amplitude (paste T L f) := by
  refine ⟨fun a => ?_, ?_⟩
  · let g := fun k => paste T L f k a
    have hi (i : ι) : MemLp g 2 (volume.restrict (T i)) := by
      refine (((dilate_valid (hp i) hf).1 a).restrict (T i)).ae_eq ?_
      filter_upwards [ae_restrict_mem (hT i)] with k hk
      exact congrFun (paste_of_mem T L hdT f hk).symm a
    have hmask : (⋃ i, T i).indicator g = g := by
      funext k
      by_cases hk : k ∈ ⋃ i, T i
      · exact indicator_of_mem hk _
      · rw [indicator_of_notMem hk]
        exact congrFun (paste_of_notMem T L f hk).symm a
    change MemLp g 2 volume
    rw [← hmask, memLp_indicator_iff_restrict (MeasurableSet.iUnion hT).nullMeasurableSet]
    rw [memLp_two_iff_integrable_sq_norm
      (AEStronglyMeasurable.iUnion fun i => (hi i).aestronglyMeasurable)]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun i => (memLp_two_iff_integrable_sq_norm (hi i).aestronglyMeasurable).mp (hi i)) ?_
    have hint := (memLp_two_iff_integrable_sq_norm (hf.1 a).aestronglyMeasurable).mp (hf.1 a)
    apply (hasSum_integral_iUnion hS hdS hint.integrableOn).summable.congr
    intro i
    symm
    refine scaled_integral (hS i) (hT i) (hp i) (hm i) _ _ ?_
    intro k hk
    simp only [g, paste_of_mem T L hdT f hk, dilate, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hp i).le _), mul_pow, scale_sq (hp i),
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg (hp i).le 3), smul_eq_mul]
  · filter_upwards [ae_all_iff.mpr fun i => (dilate_valid (hp i) hf).2] with k hk
    by_cases h : k ∈ ⋃ i, T i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      rw [paste_of_mem T L hdT f hi]
      exact hk i
    · rw [paste_of_notMem T L f h]
      exact screen_zero _

variable {V : Set Space3} (D : RadialTiles ι V)

def move : Amp → Amp := paste D.target D.scale

def back : Amp → Amp := paste D.source (fun i => (D.scale i)⁻¹)

theorem valid {f : Amp} (hf : Amplitude f) : Amplitude (D.move f) :=
  paste_valid _ _ _ D.positive D.measurable_source D.measurable_target D.disjoint_source
    D.disjoint_target D.pullback hf

theorem back_valid {f : Amp} (hf : Amplitude f) : Amplitude (D.back f) := by
  refine paste_valid D.target _ _ (fun i => inv_pos.mpr (D.positive i)) D.measurable_target
    D.measurable_source D.disjoint_target D.disjoint_source (fun i k => ?_) hf
  rw [D.pullback, smul_inv_smul₀ (D.positive i).ne']

omit [Countable ι] in
theorem supported (f : Amp) : ∀ᵐ k ∂volume, k ∉ V → D.move f k = 0 := by
  filter_upwards [D.image] with k hk h
  exact paste_of_notMem _ _ _ (mt (hk.mpr ∘ mem_iUnion.mp) h)

omit [Countable ι] in
theorem move_back (f : Amp) : D.move (D.back f) =ᵐ[volume] V.indicator f := by
  filter_upwards [D.image, D.supported (D.back f)] with k hk h0
  by_cases h : k ∈ V
  · rw [indicator_of_mem h]
    obtain ⟨i, hi⟩ := hk.mp h
    rw [move, paste_of_mem _ _ D.disjoint_target _ hi]
    have hs := paste_of_mem _ (fun i => (D.scale i)⁻¹) D.disjoint_source f ((D.pullback i k).mp hi)
    have hi' := congrFun (dilate_inverse (D.positive i) f) k
    exact Eq.trans (by funext a; rw [dilate, dilate, back, hs]) hi'
  · rw [indicator_of_notMem h, h0 h]

private def density (f g : Amp) (k : Space3) := ∑ i, conj (f k i) * g k i

theorem pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (D.move f) (D.move g) = pairAmp f g := by
  have hzero : ∀ k ∉ ⋃ i, D.target i, density (D.move f) (D.move g) k = 0 := by
    intro k hk
    simp [density, move, paste_of_notMem _ _ _ hk]
  have hfull : (volume : Measure Space3).restrict (⋃ i, D.source i) = volume :=
    Measure.restrict_eq_self_of_ae_mem (D.covers.mono fun _ hk => mem_iUnion.mpr hk)
  calc
    _ = ∫ k in ⋃ i, D.target i, density (D.move f) (D.move g) k :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ k in ⋃ i, D.source i, density f g k := by
      unfold density
      rw [integral_iUnion D.measurable_target D.disjoint_target
        (amplitude_integrable (D.valid hf) (D.valid hg)).integrableOn,
        integral_iUnion D.measurable_source D.disjoint_source (amplitude_integrable hf hg).integrableOn]
      refine tsum_congr fun i => scaled_integral (D.measurable_source i) (D.measurable_target i)
        (D.positive i) (D.pullback i) _ _ (fun k hk => ?_)
      simp only [move, paste_of_mem _ _ D.disjoint_target _ hk, dilate,
        map_mul, Complex.conj_ofReal, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← scale_sq (D.positive i), Complex.ofReal_pow]
      ring
    _ = pairAmp f g := by rw [hfull]; rfl

end QG.Scalar.Binding.RadialTiles
