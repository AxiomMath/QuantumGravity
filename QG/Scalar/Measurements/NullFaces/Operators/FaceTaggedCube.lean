import QG.Boson.AmpSpace
import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The passive square partition in the physical momentum variable. Each target
summand has its own cube label and exactly three polarization coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition

/-- Geometric input from the compact window and polarization construction.
Completeness is the reconstruction identity on the physical screen. -/
structure TaggedCubes (ι : Type) where
  cube : ι → Set Space3
  measurableCube : ∀ Q, MeasurableSet (cube Q)
  window : ι → Space3 → ℝ
  smoothWindow : ∀ Q, ContDiff ℝ ∞ (window Q)
  compactWindow : ∀ Q, HasCompactSupport (window Q)
  supportWindow : ∀ Q, tsupport (window Q) ⊆ cube Q
  partition : ∀ᵐ k ∂volume, HasSum (fun Q => window Q k ^ 2) 1
  frame : ι → Space3 → Fin 3 → Component → ℝ
  measurableFrame : ∀ Q j a, Measurable (fun k => frame Q k j a)
  scalarFrame : ∀ Q k a, frame Q k 0 a = if a = sc then 1 else 0
  ttFrame : ∀ Q k, k ∈ cube Q → ∀ j : Fin 3, j ≠ 0 →
    frame Q k j sc = 0 ∧ Screen k (fun a => (frame Q k j a : ℂ))
  orthonormalFrame : ∀ Q k, k ∈ cube Q → ∀ i j : Fin 3,
    ∑ a, frame Q k i a * frame Q k j a = if i = j then 1 else 0
  completeFrame : ∀ Q k, k ∈ cube Q → ∀ v : Fibre, Screen k v → ∀ a,
    (∑ j, (frame Q k j a : ℂ) * ∑ b, (frame Q k j b : ℂ) * v b) = v a
  opposite : ι → ι
  oppositeInvolutive : Function.Involutive opposite
  reflectCube : ∀ Q k, -k ∈ cube (opposite Q) ↔ k ∈ cube Q
  reflectWindow : ∀ Q k, window (opposite Q) (-k) = window Q k
  reflectFrame : ∀ Q k, k ∈ cube Q → ∀ j a, frame (opposite Q) (-k) j a = frame Q k j a

namespace TaggedCubes

variable {ι : Type} (C : TaggedCubes ι)

abbrev CubeVector := EuclideanSpace ℂ (Fin 3)

abbrev CubeL2 (Q : ι) := Lp CubeVector 2 ((volume : Measure Space3).restrict (C.cube Q))

abbrev OneParticle := lp (fun Q => C.CubeL2 Q) 2

/-- On each tag the same original momentum is used in the window, frame and input. -/
def copy (f : Amp) (Q : ι) (k : Space3) (j : Fin 3) : ℂ :=
  (C.window Q k : ℂ) * ∑ a, (C.frame Q k j a : ℂ) * f k a

theorem copy_eq_zero (f : Amp) (Q : ι) {k : Space3} (hk : k ∉ C.cube Q) :
    C.copy f Q k = 0 := by
  have hz : C.window Q k = 0 := by
    by_contra h
    exact hk (C.supportWindow Q (subset_closure h))
  funext j
  simp [copy, hz]

theorem copy_tsupport (f : Amp) (Q : ι) (j : Fin 3) :
    tsupport (fun k => C.copy f Q k j) ⊆ tsupport (C.window Q) := by
  apply closure_mono
  intro k hk hzero
  exact hk (by simp [copy, show C.window Q k = 0 from hzero])

theorem copy_hasCompactSupport (f : Amp) (Q : ι) (j : Fin 3) :
    HasCompactSupport (fun k => C.copy f Q k j) :=
  (C.compactWindow Q).of_isClosed_subset isClosed_closure (C.copy_tsupport f Q j)

theorem copy_scalar (f : Amp) (Q : ι) (k : Space3) :
    C.copy f Q k 0 = (C.window Q k : ℂ) * f k sc := by
  simp [copy, C.scalarFrame, sc]

theorem copy_add (f g : Amp) (Q : ι) (k : Space3) (j : Fin 3) :
    C.copy (f + g) Q k j = C.copy f Q k j + C.copy g Q k j := by
  simp only [copy, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem copy_mul (z : Space3 → ℂ) (f : Amp) (Q : ι) (k : Space3) (j : Fin 3) :
    C.copy (fun p => z p • f p) Q k j = z k * C.copy f Q k j := by
  simp only [copy, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (z k), ← Finset.mul_sum]

/-- Reflection pairs the cube tags and the real polarization frames. -/
theorem copy_mate (f : Amp) (Q : ι) (k : Space3) (j : Fin 3) :
    C.copy (realMate f) Q k j = conj (C.copy f (C.opposite Q) (-k) j) := by
  by_cases hk : k ∈ C.cube Q
  · simp only [copy, realMate, map_mul, map_sum, Complex.conj_ofReal, C.reflectWindow,
      C.reflectFrame Q k hk]
  · rw [C.copy_eq_zero _ _ hk, C.copy_eq_zero _ _
      (fun h => hk ((C.reflectCube Q k).mp h))]
    simp

/-- The pullback of the original phase on each tagged momentum is pointwise exact. -/
theorem copy_phase (b : Space3 → ℝ) (t : ℝ) (f : Amp) (Q : ι) (k : Space3) (j : Fin 3) :
    C.copy (faceStepPhase b t f) Q k j = wave t (b k) * C.copy f Q k j :=
  C.copy_mul (fun p => wave t (b p)) f Q k j

theorem copy_aestronglyMeasurable {f : Amp} (hf : Amplitude f) (Q : ι) (j : Fin 3) :
    AEStronglyMeasurable (fun k => C.copy f Q k j) volume := by
  have hw : Measurable (fun k => (C.window Q k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (C.smoothWindow Q).continuous.measurable
  refine hw.aestronglyMeasurable.mul ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    ((Complex.continuous_ofReal.measurable.comp (C.measurableFrame Q j a)).aestronglyMeasurable).mul
      (hf.1 a).aestronglyMeasurable

def amplitudeDensity (f g : Amp) (k : Space3) : ℂ :=
  ∑ a, conj (f k a) * g k a

def copyDensity (f g : Amp) (Q : ι) (k : Space3) : ℂ :=
  ∑ j, conj (C.copy f Q k j) * C.copy g Q k j

theorem copy_pair_pointwise (f g : Amp) (Q : ι) (k : Space3) (hg : Screen k (g k)) :
    C.copyDensity f g Q k = (C.window Q k ^ 2 : ℝ) * amplitudeDensity f g k := by
  by_cases hk : k ∈ C.cube Q
  · have hexpand (j : Fin 3) :
        conj (C.copy f Q k j) * C.copy g Q k j =
        (C.window Q k ^ 2 : ℝ) *
          (∑ a, conj (f k a) * ((C.frame Q k j a : ℂ) *
            ∑ b, (C.frame Q k j b : ℂ) * g k b)) := by
      push_cast
      simp only [copy, map_mul, map_sum, Complex.conj_ofReal]
      let w : ℂ := C.window Q k
      let gsum := ∑ b, (C.frame Q k j b : ℂ) * g k b
      change (w * ∑ a, (C.frame Q k j a : ℂ) * conj (f k a)) * (w * gsum) =
        w ^ 2 * ∑ a, conj (f k a) * ((C.frame Q k j a : ℂ) * gsum)
      calc
        _ = w ^ 2 * ((∑ a, (C.frame Q k j a : ℂ) * conj (f k a)) * gsum) := by ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
    simp only [copyDensity, hexpand, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, C.completeFrame Q k hk (g k) hg, amplitudeDensity]
  · have hz : C.window Q k = 0 := by
      by_contra h
      exact hk (C.supportWindow Q (subset_closure h))
    simp [copyDensity, C.copy_eq_zero _ _ hk, hz]

theorem copy_norm_sq_pointwise (f : Amp) (Q : ι) (k : Space3) (hf : Screen k (f k)) :
    (∑ j, ‖C.copy f Q k j‖ ^ 2) = C.window Q k ^ 2 * ∑ a, ‖f k a‖ ^ 2 := by
  have h := congrArg Complex.re (C.copy_pair_pointwise f f Q k hf)
  simp only [copyDensity, amplitudeDensity, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h

private theorem window_sq_le_one {k : Space3}
    (h : HasSum (fun Q => C.window Q k ^ 2) 1) (Q : ι) : C.window Q k ^ 2 ≤ 1 := by
  rw [← h.tsum_eq]
  exact h.summable.le_tsum Q fun _ _ => sq_nonneg _

theorem copy_memLp {f : Amp} (hf : Amplitude f) (Q : ι) (j : Fin 3) :
    MemLp (fun k => C.copy f Q k j) 2 volume := by
  have hm := C.copy_aestronglyMeasurable hf Q j
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi : Integrable (fun k => ∑ a, ‖f k a‖ ^ 2) volume :=
    integrable_finsetSum _ fun a _ => (hf.1 a).integrable_norm_pow (by decide : 2 ≠ 0)
  apply hi.mono' (hm.norm.pow 2)
  filter_upwards [hf.2, C.partition] with k hscreen hpartition
  change ‖‖C.copy f Q k j‖ ^ 2‖ ≤ ∑ a, ‖f k a‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖C.copy f Q k j‖ ^ 2 ≤ ∑ i, ‖C.copy f Q k i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖C.copy f Q k i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = C.window Q k ^ 2 * ∑ a, ‖f k a‖ ^ 2 := C.copy_norm_sq_pointwise f Q k hscreen
    _ ≤ ∑ a, ‖f k a‖ ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => sq_nonneg _) (C.window_sq_le_one hpartition Q)

private def copyVector (f : Amp) (Q : ι) (k : Space3) : CubeVector :=
  WithLp.toLp 2 (C.copy f Q k)

private theorem copyVector_memLp {f : Amp} (hf : Amplitude f) (Q : ι) :
    MemLp (C.copyVector f Q) 2 ((volume : Measure Space3).restrict (C.cube Q)) :=
  ((EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval (C.copy_memLp hf Q))).restrict (C.cube Q)

/-- The amplitude in the individual cube's (L^2) summand. -/
def cubePart {f : Amp} (hf : Amplitude f) (Q : ι) : C.CubeL2 Q :=
  (C.copyVector_memLp hf Q).toLp (C.copyVector f Q)

theorem cubePart_rep {f : Amp} (hf : Amplitude f) (Q : ι) :
    (fun k => (C.cubePart hf Q k).ofLp) =ᵐ[(volume : Measure Space3).restrict (C.cube Q)] C.copy f Q := by
  filter_upwards [(C.copyVector_memLp hf Q).coeFn_toLp] with k hk
  exact congrArg WithLp.ofLp hk

theorem cubePart_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (Q : ι) :
    ⟪C.cubePart hf Q, C.cubePart hg Q⟫_ℂ = ∫ k, C.copyDensity f g Q k := by
  rw [L2.inner_def]
  calc
    _ = ∫ k in C.cube Q, C.copyDensity f g Q k := by
      apply integral_congr_ae
      filter_upwards [C.cubePart_rep hf Q, C.cubePart_rep hg Q] with k hfk hgk
      simp only [PiLp.inner_apply, RCLike.inner_apply', copyDensity, ← hfk, ← hgk]
    _ = _ := by
      rw [← integral_indicator (C.measurableCube Q)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro k
      by_cases hk : k ∈ C.cube Q
      · rw [Set.indicator_of_mem hk]
      · simp [Set.indicator_of_notMem hk, copyDensity, C.copy_eq_zero _ _ hk]

private theorem copyDensity_aestronglyMeasurable {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (Q : ι) : AEStronglyMeasurable (C.copyDensity f g Q) volume :=
  Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (C.copy_aestronglyMeasurable hf Q j).star.mul (C.copy_aestronglyMeasurable hg Q j)

private theorem copyDensity_hasSum {f g : Amp} {k : Space3} (hg : Screen k (g k))
    (hs : HasSum (fun Q => C.window Q k ^ 2) 1) :
    HasSum (fun Q => C.copyDensity f g Q k) (amplitudeDensity f g k) := by
  have hc := (Complex.hasSum_ofReal.mpr hs).mul_right (amplitudeDensity f g k)
  simp only [Complex.ofReal_one, one_mul] at hc
  exact hc.congr_fun fun Q => C.copy_pair_pointwise f g Q k hg

private theorem copyDensity_tsum_enorm {f g : Amp} {k : Space3} (hg : Screen k (g k))
    (hs : HasSum (fun Q => C.window Q k ^ 2) 1) :
    ∑' Q, ‖C.copyDensity f g Q k‖ₑ = ‖amplitudeDensity f g k‖ₑ := by
  have hn := hs.mul_right ‖amplitudeDensity f g k‖
  simp only [one_mul] at hn
  have he (Q : ι) : ‖C.copyDensity f g Q k‖ = C.window Q k ^ 2 * ‖amplitudeDensity f g k‖ := by
    rw [C.copy_pair_pointwise f g Q k hg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  simp only [← ofReal_norm, he, ← ENNReal.ofReal_tsum_of_nonneg
    (fun Q => mul_nonneg (sq_nonneg (C.window Q k)) (norm_nonneg _)) hn.summable, hn.tsum_eq]

variable [Countable ι]

/-- Countably many cubes preserve the full complex inner product. -/
theorem cubePart_hasSum_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    HasSum (fun Q => ⟪C.cubePart hf Q, C.cubePart hg Q⟫_ℂ) (pairAmp f g) := by
  have hm := C.copyDensity_aestronglyMeasurable hf hg
  have hfinite : (∑' Q, ∫⁻ k, ‖C.copyDensity f g Q k‖ₑ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun Q => (hm Q).enorm)]
    apply ne_of_lt
    convert (hasFiniteIntegral_iff_enorm.mp (amplitude_integrable hf hg).2) using 1
    apply lintegral_congr_ae
    filter_upwards [hg.2, C.partition] with k hgk hs
    exact C.copyDensity_tsum_enorm hgk hs
  have hi : Summable (fun Q => ∫ k, C.copyDensity f g Q k) := by
    apply Summable.of_norm
    exact summable_of_sum_le (c := (∑' Q, ∫⁻ k, ‖C.copyDensity f g Q k‖ₑ).toReal)
      (fun Q => norm_nonneg _) fun s => by
        calc
          ∑ Q ∈ s, ‖∫ k, C.copyDensity f g Q k‖
            ≤ ∑ Q ∈ s, (∫⁻ k, ‖C.copyDensity f g Q k‖ₑ).toReal :=
              Finset.sum_le_sum fun Q _ => by
                simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (C.copyDensity f g Q)
          _ = (∑ Q ∈ s, ∫⁻ k, ‖C.copyDensity f g Q k‖ₑ).toReal := by
            rw [ENNReal.toReal_sum]
            exact fun Q _ => ne_top_of_le_ne_top hfinite (ENNReal.le_tsum (f := fun Q => ∫⁻ k, ‖C.copyDensity f g Q k‖ₑ) Q)
          _ ≤ _ := ENNReal.toReal_mono hfinite (ENNReal.sum_le_tsum _)
  rw [show pairAmp f g = ∫ k, amplitudeDensity f g k from rfl, ← show
      (∫ k, ∑' Q, C.copyDensity f g Q k) = ∫ k, amplitudeDensity f g k from
        integral_congr_ae (by
          filter_upwards [hg.2, C.partition] with k hgk hs
          exact (C.copyDensity_hasSum hgk hs).tsum_eq),
    integral_tsum hm hfinite]
  exact hi.hasSum.congr_fun (fun Q => C.cubePart_inner hf hg Q)

/-- The literal Hilbert direct sum of the cube amplitudes. -/
def embed {f : Amp} (hf : Amplitude f) : C.OneParticle :=
  ⟨fun Q => C.cubePart hf Q, (memℓp_gen_iff (p := 2) (by simp)).mpr (by
    convert (Complex.hasSum_re (C.cubePart_hasSum_inner hf hf)).summable using 1
    funext Q
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _)⟩

theorem embed_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪C.embed hf, C.embed hg⟫_ℂ = pairAmp f g := by
  rw [lp.inner_eq_tsum]
  exact (C.cubePart_hasSum_inner hf hg).tsum_eq

theorem embed_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    C.embed (amplitude_add hf hg) = C.embed hf + C.embed hg := by
  apply lp.ext
  funext Q
  apply Lp.ext
  filter_upwards [C.cubePart_rep (amplitude_add hf hg) Q, C.cubePart_rep hf Q,
    C.cubePart_rep hg Q, Lp.coeFn_add (C.cubePart hf Q) (C.cubePart hg Q)]
    with k hfg hf' hg' hadd
  apply PiLp.ext
  intro j
  change C.cubePart (amplitude_add hf hg) Q k j = (C.cubePart hf Q + C.cubePart hg Q) k j
  rw [hadd]
  exact (congrFun hfg j).trans ((C.copy_add f g Q k j).trans
    (congrArg₂ (· + ·) (congrFun hf' j) (congrFun hg' j)).symm)

theorem embed_smul (z : ℂ) {f : Amp} (hf : Amplitude f) :
    C.embed (amplitude_smul z hf) = z • C.embed hf := by
  apply lp.ext
  funext Q
  apply Lp.ext
  filter_upwards [C.cubePart_rep (amplitude_smul z hf) Q, C.cubePart_rep hf Q,
    Lp.coeFn_smul z (C.cubePart hf Q)] with k hzf hf' hsmul
  apply PiLp.ext
  intro j
  change C.cubePart (amplitude_smul z hf) Q k j = (z • C.cubePart hf Q) k j
  rw [hsmul]
  exact (congrFun hzf j).trans ((C.copy_mul (fun _ => z) f Q k j).trans
    (congrArg (z * ·) (congrFun hf' j)).symm)


end TaggedCubes
end QG.Scalar.Laboratory
