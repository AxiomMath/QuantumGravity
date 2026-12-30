import QG.ScalarModel.MetricRead
import QG.Boson.LabelDensity
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Annular orthonormal coordinate readings in the weighted amplitude space. -/

noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests InnerProductSpace

local instance basisRealInner : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

private theorem annular_zero : Annular (0 : Amp) :=
  ⟨zero_amplitude, fun _ _ => contDiff_const, 1, 2, by norm_num, by norm_num, fun _ _ => rfl⟩

private theorem annular_add {f g : Amp} (hf : Annular f) (hg : Annular g) : Annular (f + g) := by
  obtain ⟨hf₀, hf₁, a, b, ha, hab, hfab⟩ := hf
  obtain ⟨hg₀, hg₁, c, d, hc, hcd, hgcd⟩ := hg
  refine ⟨amplitude_add hf₀ hg₀, fun i m => (hf₁ i m).add (hg₁ i m),
    min a c, max b d, lt_min ha hc, (min_le_left a c).trans_lt (hab.trans_le (le_max_left b d)),
    fun k hk => ?_⟩
  have h'f : ‖k‖ ∉ Set.Icc a b := fun H =>
    hk ⟨(min_le_left a c).trans H.1, H.2.trans (le_max_left b d)⟩
  have h'g : ‖k‖ ∉ Set.Icc c d := fun H =>
    hk ⟨(min_le_right a c).trans H.1, H.2.trans (le_max_right b d)⟩
  change f k + g k = 0
  rw [hfab k h'f, hgcd k h'g, add_zero]

private theorem annular_const_smul (z : ℂ) {f : Amp} (hf : Annular f) : Annular (z • f) := by
  obtain ⟨hamp, hs, a, b, ha, hab, hbound⟩ := hf
  refine ⟨amplitude_smul z hamp, fun i m => ?_, a, b, ha, hab, fun k hk => ?_⟩
  · change ContDiff ℝ m (fun k => z • f k i)
    exact (contDiff_const (c := z)).smul (hs i m)
  · change z • f k = 0
    rw [hbound k hk, smul_zero]

private def annularSpace : Submodule ℝ RealFrameAmbient where
  carrier := {x | ∃ f, Annular f ∧ ampLp f = x}
  zero_mem' := ⟨0, annular_zero, ampLp_zero⟩
  add_mem' := by
    rintro x y ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, annular_add hf hg, ampLp_add hf.1 hg.1⟩
  smul_mem' := by
    rintro t _ ⟨f, hf, rfl⟩
    exact ⟨(t : ℂ) • f, annular_const_smul t hf, ampLp_smul _ hf.1⟩

private theorem annular_profile (a : Component) {b : Space3 → ℂ}
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b) :
    Annular (fun k => b k • screenCoordinate a k) := by
  let f : Amp := fun k => b k • screenCoordinate a k
  have hsm (i : Component) : ContDiff ℝ ∞ (fun k => f k i) := by
    apply contDiff_iff_contDiffAt.2
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
      simp [f, hx]
    · exact hs.contDiffAt.mul (contDiffAt_screenCoordinate a i hk)
  obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_norm).bddAbove
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.1 hz)
  refine ⟨?_, fun i m => contDiff_infty.mp (hsm i) m,
    ε, max R (ε + 1), hε, (lt_add_one ε).trans_le (le_max_right _ _), ?_⟩
  · refine ⟨fun i => (hsm i).continuous.memLp_of_hasCompactSupport (hc.mul_right
      (f' := fun k => screenCoordinate a k i)), ae_of_all _ fun k => ?_⟩
    exact screen_smul _ (screenCoordinate_screen a k)
  · intro k hk
    have hb : b k = 0 := by
      by_contra hne
      have hlo : ε ≤ ‖k‖ := le_of_not_gt fun h =>
        hne (heq (by simpa only [Metric.mem_ball, dist_zero_right] using h))
      have hup := hR ⟨k, subset_tsupport b hne, rfl⟩
      exact hk ⟨hlo, hup.trans (le_max_left _ _)⟩
    simp [hb]

private theorem projected_pair {f : Amp} (hf : Amplitude f) (a : Component) (b : Space3 → ℂ) :
    pairAmp (fun k => b k • screenCoordinate a k) f = ∫ k, conj (b k) * f k a := by
  apply integral_congr_ae
  filter_upwards [hf.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hsk hk
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
  rw [screenCoordinate_pair hk hsk]

private theorem one_leg_tests {g : Space3 → ℂ} (hg : MemLp g 2 volume)
    (h : ∀ b : Space3 → ℂ, HasCompactSupport b → ContDiff ℝ ∞ b →
      (∫ k, conj (b k) * g k) = 0) : g =ᵐ[volume] 0 := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he := volume_preserving_funUnique (Fin 1) Space3
  have heval (k : Shell 1) : e k = k 0 := rfl
  have hcomp (b : Fin 1 → Space3 → ℂ) :
      (∫ k : Shell 1, (∏ j, conj (b j (k j))) * g (e k)) =
        ∫ k, conj (b 0 k) * g k := by
    simp only [Fin.prod_univ_one, ← heval]
    exact he.integral_comp' (fun k : Space3 => conj (b 0 k) * g k)
  have htest := scalar_tests_extend (hg.comp_measurePreserving he)
    (fun b hb hs => (hcomp b).trans (h (b 0) (hb 0) (hs 0))) (b := fun _ => g) (fun _ => hg)
  have hself := (hcomp fun _ => g).symm.trans htest
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at hself
  have hz : (∫ k, ‖g k‖ ^ 2) = 0 := Complex.ofReal_injective (hself.trans Complex.ofReal_zero.symm)
  have ha := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg ‖g k‖)
    (hg.integrable_norm_pow (by decide))).mp hz
  filter_upwards [ha] with k hk
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

private theorem one_leg_annular_tests {g : Space3 → ℂ} (hg : MemLp g 2 volume)
    (h : ∀ b : Space3 → ℂ, HasCompactSupport b → ContDiff ℝ ∞ b →
      0 ∉ tsupport b → (∫ k, conj (b k) * g k) = 0) : g =ᵐ[volume] 0 := by
  let U (m : ℕ) : Set Space3 := {k | ((m : ℝ) + 1)⁻¹ < ‖k‖}
  have hU (m : ℕ) : IsOpen (U m) := isOpen_lt continuous_const continuous_norm
  choose χ hsupport hsmooth hrange using fun m => (hU m).exists_contDiff_support_eq (n := ⊤)
  have hχ (m : ℕ) : 0 ∉ tsupport (χ m) := by
    have hsub : tsupport (χ m) ⊆ {k | ((m : ℝ) + 1)⁻¹ ≤ ‖k‖} := by
      change closure (χ m).support ⊆ _
      rw [hsupport]
      exact closure_minimal (fun _ hk => (show ((m : ℝ) + 1)⁻¹ < ‖_‖ from hk).le)
        (isClosed_le continuous_const continuous_norm)
    intro hk
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ‖(0 : Space3)‖ := hsub hk
    rw [norm_zero] at hle
    exact (not_le_of_gt (by positivity)) hle
  let C (m : ℕ) (k : Space3) : ℂ := χ m k
  have hs (m : ℕ) : ContDiff ℝ ∞ (C m) := Complex.ofRealCLM.contDiff.comp (hsmooth m)
  have hC (m : ℕ) : 0 ∉ tsupport (C m) := by
    have he : tsupport (C m) = tsupport (χ m) := by
      unfold tsupport
      congr 1
      ext k
      simp [C]
    rw [he]
    exact hχ m
  have hz (m : ℕ) : (fun k => C m k * g k) =ᵐ[volume] 0 := by
    have hMem : MemLp (fun k => C m k * g k) 2 volume := by
      refine hg.mono ((hs m).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (ae_of_all _ fun k => ?_)
      obtain ⟨hlo, hhi⟩ := hrange m ⟨k, rfl⟩
      rw [norm_mul, show ‖C m k‖ = χ m k by
        simp only [C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo]]
      exact mul_le_of_le_one_left (norm_nonneg _) hhi
    apply one_leg_tests hMem
    intro b hb hbs
    have hsup : 0 ∉ tsupport (C m * b) := fun hk => hC m (tsupport_mul_subset_left hk)
    rw [← h (C m * b) hb.mul_left ((hs m).mul hbs) hsup]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp only [Pi.mul_apply, map_mul, C, Complex.conj_ofReal, mul_assoc, mul_left_comm]
  filter_upwards [ae_all_iff.2 hz, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk₀
  obtain ⟨m, hm⟩ := exists_nat_ge ‖k‖⁻¹
  have hk' : k ∈ (χ m).support := by
    rw [hsupport]
    change ((m : ℝ) + 1)⁻¹ < ‖k‖
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr hk₀))
      (hm.trans_lt (lt_add_one _))
  exact (mul_eq_zero.mp (hk m)).resolve_left (Complex.ofReal_ne_zero.mpr hk')

private theorem amp_zero_of_annular_tests {f : Amp} (hf : Amplitude f)
    (h : ∀ g, Annular g → (pairAmp g f).re = 0) : f =ᵐ[volume] 0 := by
  have hsingle (a : Component) : (fun k => f k a) =ᵐ[volume] 0 := by
    apply one_leg_annular_tests (hf.1 a)
    intro b hb hs hz
    let g : Amp := fun k => b k • screenCoordinate a k
    have hg : Annular g := annular_profile a hs hb hz
    have hRe := h g hg
    have hIm := h (Complex.I • g) (annular_const_smul _ hg)
    rw [pair_smul_left, Complex.conj_I] at hIm
    have hIm' : (pairAmp g f).im = 0 := by
      simpa only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg] using hIm
    rw [← projected_pair hf]
    exact Complex.ext (hRe.trans Complex.zero_re.symm) (hIm'.trans Complex.zero_im.symm)
  filter_upwards [ae_all_iff.2 hsingle] with k hk
  exact funext hk

private theorem annular_weight {f : Amp} (hf : Annular f) {w : Space3 → ℝ}
    (hw : ∀ m : ℕ, ContDiff ℝ m w) : Annular (weightedAmp f w) := by
  obtain ⟨hf₀, hs, a, b, ha, hab, hbound⟩ := hf
  let g := weightedAmp f w
  have hsm (i : Component) (m : ℕ) : ContDiff ℝ m (fun k => g k i) := by
    change ContDiff ℝ m (fun k => w k • f k i)
    exact (hw m).smul (hs i m)
  have hzero (k : Space3) (hk : ‖k‖ ∉ Set.Icc a b) : g k = 0 := by
    change w k • f k = 0
    rw [hbound k hk, smul_zero]
  refine ⟨⟨fun i => (hsm i 0).continuous.memLp_of_hasCompactSupport ?_, ?_⟩,
    hsm, a, b, ha, hab, hzero⟩
  · apply HasCompactSupport.intro (isCompact_closedBall 0 b)
    intro k hk
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hk
    exact congrFun (hzero k (fun h => hk.not_ge h.2)) i
  · exact hf₀.2.mono fun k hk => screen_smul (w k : ℂ) hk

private theorem bracket_pos (k : Space3) : 0 < bracket k := by
  unfold bracket
  positivity

private def undoWeight (f : Amp) : Amp := weightedAmp f fun k => (bracket k ^ 2)⁻¹

private theorem undoWeight_annular {f : Amp} (hf : Annular f) : Annular (undoWeight f) := by
  apply annular_weight hf
  intro m
  have hb : ContDiff ℝ m bracket :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun k => by positivity
  exact (hb.pow 2).inv fun k => pow_ne_zero _ (bracket_pos k).ne'

private theorem xWeight_undoWeight (f : Amp) : xWeight 2 (undoWeight f) = f := by
  funext k
  change (bracket k ^ 2) • ((bracket k ^ 2)⁻¹ • f k) = f k
  exact smul_inv_smul₀ (pow_ne_zero _ (bracket_pos k).ne') _

private theorem exists_independent_annular :
    ∃ v : ℕ → RealFrameAmbient, LinearIndependent ℝ v ∧
      Set.range v ⊆ (annularSpace : Set RealFrameAmbient) := by
  let U (n : ℕ) : Set Space3 := {k | (n : ℝ) + 1 < ‖k‖ ∧ ‖k‖ < (n : ℝ) + 2}
  have ho (n : ℕ) : IsOpen (U n) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  choose χ hχ hs _ using fun n => (ho n).exists_contDiff_support_eq (n := ⊤)
  let C (n : ℕ) (k : Space3) : ℂ := χ n k
  have hsup (n : ℕ) : (C n).support = U n := by
    rw [← hχ n]
    ext k
    simp [C]
  have hsub (n : ℕ) : tsupport (C n) ⊆ {k | (n : ℝ) + 1 ≤ ‖k‖ ∧ ‖k‖ ≤ (n : ℝ) + 2} := by
    change closure (C n).support ⊆ _
    rw [hsup]
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro k hk
    change (n : ℝ) + 1 < ‖k‖ ∧ ‖k‖ < (n : ℝ) + 2 at hk
    exact ⟨hk.1.le, hk.2.le⟩
  let f (n : ℕ) : Amp := fun k => C n k • screenCoordinate sc k
  have hf (n : ℕ) : Annular (f n) := by
    refine annular_profile sc (Complex.ofRealCLM.contDiff.comp (hs n)) ?_ ?_
    · exact (isCompact_closedBall (0 : Space3) ((n : ℝ) + 2)).of_isClosed_subset
        (isClosed_tsupport _) fun k hk => by
          simpa only [Metric.mem_closedBall, dist_zero_right] using (hsub n hk).2
    · intro hk
      have h := (hsub n hk).1
      rw [norm_zero] at h
      exact (not_le_of_gt (by positivity)) h
  let v (n : ℕ) : RealFrameAmbient := ampLp (f n)
  refine ⟨v, linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_, ?_⟩
  · intro n hn
    have he : f n =ᵐ[volume] 0 :=
      ((frameRep_ampLp (hf n).1).symm).trans (by
        change frameRep (v n) =ᵐ[volume] 0
        rw [hn]
        exact realFrame_rep_zero)
    have he' : (fun k => f n k sc) =ᵐ[volume] fun _ => (0 : ℂ) :=
      he.mono fun _ hk => congrFun hk sc
    have hzero : (fun k => f n k sc) = fun _ => (0 : ℂ) :=
      (((hf n).2.1 sc 0).continuous.ae_eq_iff_eq volume continuous_const).mp he'
    let k : Space3 := EuclideanSpace.single 0 ((n : ℝ) + 3 / 2)
    have hk : k ∈ U n := by
      change (n : ℝ) + 1 < ‖k‖ ∧ ‖k‖ < (n : ℝ) + 2
      rw [show ‖k‖ = (n : ℝ) + 3 / 2 by
        dsimp only [k]
        rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]]
      constructor <;> linarith
    have hk' : C n k ≠ 0 := by
      rw [← hsup n] at hk
      exact hk
    apply hk'
    simpa [f, screenCoordinate, sc] using congrFun hzero k
  · intro i j hij
    change (⟪ampLp (f i), ampLp (f j)⟫_ℂ).re = 0
    rw [ampLp_inner (hf i).1 (hf j).1]
    have hz : pairAmp (f i) (f j) = 0 := by
      unfold pairAmp
      rw [← integral_zero (μ := (volume : Measure Space3)) (G := ℂ)]
      apply integral_congr_ae
      refine ae_of_all _ fun k => ?_
      have hzero (n : ℕ) (hn : k ∉ U n) : f n k = 0 := by
        have hn' : k ∉ (C n).support := hsup n ▸ hn
        simp [f, Function.notMem_support.mp hn']
      by_cases hi : k ∈ U i
      · have hj : k ∉ U j := by
          intro hj
          change (i : ℝ) + 1 < ‖k‖ ∧ ‖k‖ < (i : ℝ) + 2 at hi
          change (j : ℝ) + 1 < ‖k‖ ∧ ‖k‖ < (j : ℝ) + 2 at hj
          rcases lt_or_gt_of_ne hij with hij | hji
          · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
            linarith [hi.2, hj.1]
          · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hji
            linarith [hi.1, hj.2]
        simp [hzero j hj]
      · simp [hzero i hi]
    rw [hz, Complex.zero_re]
  · rintro _ ⟨n, rfl⟩
    exact ⟨f n, hf n, rfl⟩

private theorem span_nonzero {g : ℕ → RealFrameAmbient} :
    Submodule.span ℝ (Set.range (fun i : {i | g i ≠ 0} => g i)) =
      Submodule.span ℝ (Set.range g) := by
  refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _)) (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  by_cases hn : g n = 0
  · simp [hn]
  · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩

private theorem exists_annular_orthonormal :
    ∃ a : ℕ → Amp, (∀ i, Annular (a i)) ∧
      Orthonormal ℝ (fun i => ampLp (a i)) ∧
      (annularSpace : Set RealFrameAmbient) ⊆
        closure (Submodule.span ℝ (Set.range (fun i => ampLp (a i))) : Set RealFrameAmbient) := by
  classical
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let : SeparableSpace annularSpace := Topology.IsEmbedding.subtypeVal.separableSpace
  let d := denseSeq annularSpace
  let f (n : ℕ) : RealFrameAmbient := d n
  let g := gramSchmidtNormed ℝ f
  let I := {i : ℕ | g i ≠ 0}
  let V := Submodule.span ℝ (Set.range (fun i : I => g i))
  have hspan : V = Submodule.span ℝ (Set.range f) :=
    (span_nonzero (g := g)).trans ((span_gramSchmidtNormed_range (𝕜 := ℝ) f).trans (span_gramSchmidt ℝ f))
  have hsub : V ≤ annularSpace := by
    rw [hspan, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact (d n).2
  have hd : (annularSpace : Set RealFrameAmbient) ⊆ closure (V : Set RealFrameAmbient) := by
    intro x hx
    have he := mem_closure_image (continuous_subtype_val.continuousAt (x := (⟨x, hx⟩ : annularSpace)))
      (denseRange_denseSeq annularSpace (⟨x, hx⟩ : annularSpace))
    apply closure_mono _ he
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [hspan]
    exact Submodule.subset_span ⟨n, rfl⟩
  have hI : Infinite I := by
    by_contra h
    let : Finite I := not_infinite_iff_finite.mp h
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    obtain ⟨v, hv, hv'⟩ := exists_independent_annular
    have he : closure (V : Set RealFrameAmbient) = V := V.closed_of_finiteDimensional.closure_eq
    rw [he] at hd
    have : Finite ℕ := hv.finite_of_le_span_finite v _ (hv'.trans hd)
    exact not_finite ℕ
  let : Infinite I := hI
  let e : ℕ ≃ I := nonempty_equiv_of_countable.some
  have hg (n : ℕ) : g (e n) ∈ annularSpace := hsub (Submodule.subset_span ⟨e n, rfl⟩)
  choose a ha he using hg
  have hr : Set.range (fun n => g (e n)) = Set.range (fun i : I => g i) := e.surjective.range_comp (fun i : I => g i)
  refine ⟨a, ha, ?_, ?_⟩
  · simpa only [he, Function.comp_def, g] using (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) f).comp e e.injective
  · simp_rw [he]
    rw [hr]
    exact hd

/-- The weighted physical screen has a countable orthonormal basis of annular amplitudes. -/
theorem exists_xBasis : ∃ b, XBasis b := by
  classical
  obtain ⟨a, ha, horth, hdense⟩ := exists_annular_orthonormal
  let b (n : ℕ) := undoWeight (a n)
  have he (n : ℕ) : xWeight 2 (b n) = a n := xWeight_undoWeight _
  refine ⟨b, fun n => undoWeight_annular (ha n), ?_, ?_⟩
  · intro i j
    rw [he, he, ← ampLp_inner (ha i).1 (ha j).1]
    have hh := orthonormal_iff_ite.mp horth i j
    change (⟪ampLp (a i), ampLp (a j)⟫_ℂ).re = _ at hh
    exact hh
  · intro y hy hort
    let x := ampLp (xWeight 2 y)
    let L := innerSL ℝ x
    have hr (n : ℕ) : ampLp (a n) ∈ L.ker := by
      change (⟪ampLp (xWeight 2 y), ampLp (a n)⟫_ℂ).re = 0
      rw [ampLp_inner hy (ha n).1]
      simpa only [he] using hort n
    have hker : (annularSpace : Set RealFrameAmbient) ⊆ L.ker :=
      hdense.trans (closure_minimal (Submodule.span_le.2 (Set.range_subset_iff.2 hr)) L.isClosed_ker)
    have htest (g : Amp) (hg : Annular g) : (pairAmp g (xWeight 2 y)).re = 0 := by
      have hh := hker (show ampLp g ∈ annularSpace from ⟨g, hg, rfl⟩)
      have hh' : L (ampLp g) = 0 := hh
      have hh'' := (innerSL_apply_apply ℝ x (ampLp g)).symm.trans hh'
      rw [real_inner_comm] at hh''
      change (⟪ampLp g, x⟫_ℂ).re = 0 at hh''
      rwa [ampLp_inner hg.1 hy] at hh''
    filter_upwards [amp_zero_of_annular_tests hy htest] with k hk
    change (bracket k ^ 2) • y k = 0 at hk
    exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (bracket_pos k).ne')

end QG.Scalar.Fields
