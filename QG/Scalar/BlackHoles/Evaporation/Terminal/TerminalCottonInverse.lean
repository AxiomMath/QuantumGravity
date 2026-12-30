import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCompactLabels
import QG.Boson.Annulus.InverseSlice

/-! Real uncut terminal Cauchy tests from the actual Cartesian compact band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Evaporation.TerminalCottonInverse
open QG.ScalarModel QG.Boson QG.Boson.Labels
open TerminalCompactLabels (CauchyTests cottonTest cottonSymbol crossColumn fourier_cottonTest)
open TerminalOuterLocalization (cartesianPhase positionWave)

private def kCoord (k : Space3) : Axis → ℂ := fun i => (k i : ℂ)

private def tensorPart (v : Fibre) : Axis → Axis → ℂ := fun i j => v (tt i j)

private def tensorCurl (k : Space3) (v : Fibre) (i j : Axis) : ℂ :=
  crossColumn (kCoord k) (tensorPart v) i j

private theorem freq_sq (k : Space3) : ∑ a : Axis, kCoord k a ^ 2 = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  unfold kCoord
  norm_cast
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem curl_div (q : Axis → ℂ) (s : Axis → Axis → ℂ) (j : Axis) :
    ∑ a, q a * crossColumn q s a j = 0 := by
  simp [crossColumn, Fin.sum_univ_three]
  ring

private theorem curl_trace (q : Axis → ℂ) (s : Axis → Axis → ℂ)
    (hs : ∀ i j, s i j = s j i) : ∑ a, crossColumn q s a a = 0 := by
  simp [crossColumn, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  ring

private theorem curl_sym (q : Axis → ℂ) (s : Axis → Axis → ℂ)
    (hs : ∀ i j, s i j = s j i) (ht : ∑ a, s a a = 0) (hd : ∀ j, ∑ a, q a * s a j = 0)
    (i j : Axis) : crossColumn q s i j = crossColumn q s j i := by
  have h01 : crossColumn q s 0 1 = crossColumn q s 1 0 := by
    simp [crossColumn]
    have h := hd 2
    simp only [Fin.sum_univ_three] at h ht
    rw [hs 2 0, hs 2 1]
    linear_combination h - q 2 * ht
  have h02 : crossColumn q s 0 2 = crossColumn q s 2 0 := by
    simp [crossColumn]
    have h := hd 1
    simp only [Fin.sum_univ_three] at h ht
    rw [hs 2 1] at h
    rw [hs 1 0]
    linear_combination q 1 * ht - h
  have h12 : crossColumn q s 1 2 = crossColumn q s 2 1 := by
    simp [crossColumn]
    have h := hd 0
    simp only [Fin.sum_univ_three] at h ht
    rw [hs 2 0, hs 1 0] at h
    linear_combination h - q 0 * ht
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact h01
    | exact h01.symm
    | exact h02
    | exact h02.symm
    | exact h12
    | exact h12.symm

private theorem curl_curl (q : Axis → ℂ) (s : Axis → Axis → ℂ) (i j : Axis) :
    crossColumn q (crossColumn q s) i j =
      q i * (∑ a, q a * s a j) - (∑ a, q a ^ 2) * s i j := by
  fin_cases i <;> simp [crossColumn, Fin.sum_univ_three] <;> ring

private theorem curl_contract_zero (q : Axis → ℂ) (s : Axis → Axis → ℂ)
    (hs : ∀ i j, s i j = s j i) (hd : ∀ j, ∑ a, q a * s a j = 0) (i : Axis) :
    ∑ a, crossColumn q s i a * q a = 0 := by
  have hr (j : Axis) : (∑ a, s j a * q a) = 0 := by
    simpa only [mul_comm, hs j] using hd j
  fin_cases i <;> simp [crossColumn, Finset.sum_sub_distrib, sub_mul, mul_assoc, ← Finset.mul_sum, hr]

private theorem curl_smul (q : Axis → ℂ) (s : Axis → Axis → ℂ) (c : ℂ) (i j : Axis) :
    crossColumn q (fun a b => c * s a b) i j = c * crossColumn q s i j := by
  fin_cases i <;> simp [crossColumn] <;> ring

private theorem curl_add (q : Axis → ℂ) (s t : Axis → Axis → ℂ) (i j : Axis) :
    crossColumn q (fun a b => s a b + t a b) i j =
      crossColumn q s i j + crossColumn q t i j := by
  fin_cases i <;> simp [crossColumn] <;> ring

private theorem curl_reflect (k : Space3) (s : Axis → Axis → ℂ) (i j : Axis) :
    conj (crossColumn (kCoord (-k)) s i j) =
      -crossColumn (kCoord k) (fun a b => conj (s a b)) i j := by
  fin_cases i <;> simp [crossColumn, kCoord] <;> ring

private theorem cottonSymbol_on_screen {k : Space3} {v : Fibre} (hv : Screen k v) (i j : Axis) :
    cottonSymbol (kCoord k) (tensorPart v) i j = Complex.I * (‖k‖ ^ 2 : ℝ) * tensorCurl k v i j := by
  have h := curl_contract_zero (kCoord k) (tensorPart v) hv.1 hv.2.2
  have hs := curl_sym (kCoord k) (tensorPart v) hv.1 hv.2.1 hv.2.2
  simp only [cottonSymbol, h, zero_mul, sub_zero, freq_sq, hs j i, tensorCurl]
  ring

/-- The inverse Cotton symbol on tensor components, and the identity on
the scalar component. The inverse at the frequency origin is represented by
the zero tensor. -/
def inverseCotton (k : Space3) (v : Fibre) : Fibre :=
  Sum.elim (fun ij => (Complex.I / (‖k‖ ^ 4 : ℝ)) * tensorCurl k v ij.1 ij.2) (fun _ => v sc)

private theorem inverseCotton_tt (k : Space3) (v : Fibre) (i j : Axis) :
    inverseCotton k v (tt i j) = (Complex.I / (‖k‖ ^ 4 : ℝ)) * tensorCurl k v i j := rfl

@[simp] theorem inverseCotton_sc (k : Space3) (v : Fibre) : inverseCotton k v sc = v sc := rfl

theorem inverseCotton_screen {k : Space3} {v : Fibre} (hv : Screen k v) : Screen k (inverseCotton k v) := by
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · simp only [inverseCotton_tt, tensorCurl, curl_sym (kCoord k) (tensorPart v) hv.1 hv.2.1 hv.2.2 i j]
  · have htrace : ∑ i, crossColumn (kCoord k) (tensorPart v) i i = 0 :=
      curl_trace _ _ hv.1
    simp only [inverseCotton_tt, tensorCurl, ← Finset.mul_sum, htrace, mul_zero]
  · simp only [inverseCotton_tt, tensorCurl, ← mul_left_comm (Complex.I / _), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (curl_div (kCoord k) (tensorPart v) j)

theorem cottonSymbol_inverseCotton {k : Space3} (hk : k ≠ 0) {v : Fibre} (hv : Screen k v)
    (i j : Axis) : cottonSymbol (kCoord k) (tensorPart (inverseCotton k v)) i j = v (tt i j) := by
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  rw [cottonSymbol_on_screen (inverseCotton_screen hv)]
  change Complex.I * (‖k‖ ^ 2 : ℝ) *
    crossColumn (kCoord k) (fun a b => (Complex.I / (‖k‖ ^ 4 : ℝ)) *
      crossColumn (kCoord k) (tensorPart v) a b) i j = _
  have hdiv : ∑ a, kCoord k a * tensorPart v a j = 0 := hv.2.2 j
  rw [curl_smul, curl_curl, hdiv, mul_zero, zero_sub, freq_sq]
  simp only [tensorPart, Complex.ofReal_pow]
  field_simp [hn]
  ring_nf
  simp [Complex.I_sq]

/-- On the nonzero TT band the inverse is the Cotton symbol divided by
the sixth power of physical momentum length. -/
theorem inverseCotton_tt_eq_symbol_div {k : Space3} (hk : k ≠ 0) {v : Fibre} (hv : Screen k v)
    (i j : Axis) :
    inverseCotton k v (tt i j) = cottonSymbol (kCoord k) (tensorPart v) i j / (‖k‖ ^ 6 : ℝ) := by
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  rw [inverseCotton_tt, cottonSymbol_on_screen hv]
  simp only [Complex.ofReal_pow]
  field_simp [hn]

theorem inverseCotton_add (k : Space3) (v w : Fibre) :
    inverseCotton k (v + w) = inverseCotton k v + inverseCotton k w := by
  funext a
  rcases a with ⟨i, j⟩ | a
  · simp only [show (Sum.inl (i, j) : Component) = tt i j from rfl, inverseCotton_tt,
      Pi.add_apply, tensorCurl]
    rw [show tensorPart (v + w) = fun a b => tensorPart v a b + tensorPart w a b from rfl,
      curl_add, mul_add]
  · cases a
    rfl

theorem inverseCotton_smul (k : Space3) (c : ℂ) (v : Fibre) :
    inverseCotton k (c • v) = c • inverseCotton k v := by
  funext a
  rcases a with ⟨i, j⟩ | a
  · simp only [show (Sum.inl (i, j) : Component) = tt i j from rfl, inverseCotton_tt,
      Pi.smul_apply, smul_eq_mul, tensorCurl]
    rw [show tensorPart (c • v) = fun a b => c * tensorPart v a b from rfl, curl_smul]
    ring
  · cases a
    rfl

theorem inverseCotton_reflect (k : Space3) (v : Fibre) (a : Component) :
    conj (inverseCotton (-k) v a) = inverseCotton k (fun b => conj (v b)) a := by
  rcases a with ⟨i, j⟩ | a
  · simp only [show (Sum.inl (i, j) : Component) = tt i j from rfl, inverseCotton_tt,
      map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, norm_neg, tensorCurl, curl_reflect,
      neg_div, neg_mul_neg]
    rfl
  · cases a
    rfl


/-- A smooth compactly supported Fourier component whose closed support avoids zero. -/
structure CompactBandComponent (f : Space3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  away : (0 : Space3) ∉ tsupport f

/-- The compact-band hypothesis componentwise in the canonical fibre. -/
def CompactBand (A : Amp) : Prop := ∀ a, CompactBandComponent (fun k => A k a)

/-- A smooth compact-band representative of an a.e. screen-valued amplitude
satisfies the three screen identities at every frequency. -/
theorem CompactBand.screen_of_ae {A : Amp} (hA : CompactBand A)
    (hscreen : ∀ᵐ k ∂volume, Screen k (A k)) (k : Space3) : Screen k (A k) := by
  have hc (a : Component) : Continuous (fun k => A k a) := (hA a).smooth.continuous
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · exact congrFun (Measure.eq_of_ae_eq (hscreen.mono fun _ hs => hs.1 i j)
      (hc (tt i j)) (hc (tt j i))) k
  · exact congrFun (Measure.eq_of_ae_eq (hscreen.mono fun _ hs => hs.2.1)
      (continuous_finsetSum _ fun i _ => hc (tt i i)) continuous_const) k
  · have hcoord (i : Axis) : Continuous (fun k : Space3 => (k i : ℂ)) := by
      let P : Space3 →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Axis => ℝ) i
      exact Complex.ofRealCLM.continuous.comp P.continuous
    exact congrFun (Measure.eq_of_ae_eq (hscreen.mono fun _ hs => hs.2.2 j)
      (continuous_finsetSum _ fun i _ => (hcoord i).mul (hc (tt i j))) continuous_const) k

private theorem CompactBandComponent.mul_left {f g : Space3 → ℂ} (hg : CompactBandComponent g)
    (hf : ∀ k : Space3, k ≠ 0 → ContDiffAt ℝ ∞ f k) :
    CompactBandComponent (fun k => f k * g k) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun k => ?_, hg.compact.mul_left, fun h => hg.away ?_⟩
  · by_cases hk : k = 0
    · subst k
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hg.away] with k hk
      simp [hk]
    · exact (hf k hk).mul hg.smooth.contDiffAt
  · exact tsupport_mul_subset_right h

private theorem CompactBandComponent.sub {f g : Space3 → ℂ} (hf : CompactBandComponent f)
    (hg : CompactBandComponent g) : CompactBandComponent (fun k => f k - g k) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact,
    fun h => (tsupport_sub f g h).elim hf.away hg.away⟩

private theorem kCoord_smooth (a : Axis) : ContDiff ℝ ∞ (fun k : Space3 => kCoord k a) := by
  let P : Space3 →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Axis => ℝ) a
  exact Complex.ofRealCLM.contDiff.comp P.contDiff

private theorem tensorCurl_band {A : Amp} (hA : CompactBand A) (i j : Axis) :
    CompactBandComponent (fun k => tensorCurl k (A k) i j) := by
  have h (a b : Axis) : CompactBandComponent (fun k => kCoord k a * A k (tt b j)) :=
    (hA (tt b j)).mul_left fun _ _ => (kCoord_smooth a).contDiffAt
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

theorem inverseCotton_band {A : Amp} (hA : CompactBand A) :
    CompactBand (fun k => inverseCotton k (A k)) := by
  intro a
  rcases a with ⟨i, j⟩ | a
  · refine (tensorCurl_band hA i j).mul_left fun k hk => ?_
    have hnorm : ContDiffAt ℝ ∞ (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
    have hinv : ContDiffAt ℝ ∞ (fun x : Space3 => (‖x‖ ^ 4)⁻¹) k :=
      (hnorm.pow _).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))
    have hcast : ContDiffAt ℝ ∞ (fun x : Space3 => (((‖x‖ ^ 4)⁻¹ : ℝ) : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k hinv
    have hconst : ContDiffAt ℝ ∞ (fun _ : Space3 => Complex.I) k := contDiffAt_const
    simpa only [Complex.ofReal_inv, div_eq_mul_inv] using hconst.mul hcast
  · cases a
    exact hA sc

/-- Multiplier for the positive travelling Fourier branch of each canonical
Cauchy slot. The position slot divides by physical momentum length. -/
def slotWeight (h : ℝ) (momentum : Bool) (k : Space3) : ℝ :=
  if momentum then Real.sqrt (2 * h * ‖k‖) else Real.sqrt (2 * h * ‖k‖) / ‖k‖

theorem slotWeight_neg (h : ℝ) (b : Bool) (k : Space3) :
    slotWeight h b (-k) = slotWeight h b k := by simp [slotWeight]

private theorem slotWeight_contDiffAt {h : ℝ} (hh : 0 < h) (b : Bool) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => ((slotWeight h b x : ℝ) : ℂ)) k := by
  have hn : ContDiffAt ℝ ∞ (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
  have hr : ContDiffAt ℝ ∞ (fun x : Space3 => Real.sqrt (2 * h * ‖x‖)) k :=
    (contDiffAt_const.mul hn).sqrt (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hk))
  cases b
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp k (hr.div hn (norm_ne_zero_iff.mpr hk))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp k hr

/-- The unphased positive-branch symbol to feed to the spatial tail estimates.
The scalar component is left unchanged by the inverse Cotton multiplier. -/
def potentialSymbol (h : ℝ) (b : Bool) (A : Amp) : Amp :=
  fun k => (slotWeight h b k : ℂ) • inverseCotton k (A k)

theorem potentialSymbol_band {h : ℝ} (hh : 0 < h) (b : Bool) {A : Amp} (hA : CompactBand A) :
    CompactBand (potentialSymbol h b A) :=
  fun a => (inverseCotton_band hA a).mul_left fun _ hk => slotWeight_contDiffAt hh b hk

private def delayed (d : ℝ) (f : Space3 → ℂ) : Space3 → ℂ :=
  fun k => cis (-(d * ‖k‖)) * f k

private theorem delayed_band (d : ℝ) {f : Space3 → ℂ} (hf : CompactBandComponent f) :
    CompactBandComponent (delayed d f) := by
  apply hf.mul_left
  intro k hk
  have hn : ContDiffAt ℝ ∞ (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
  unfold cis
  exact (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp k (contDiffAt_const.mul hn).neg)).cexp

private theorem phase_eq_freeFlight (d : ℝ) (A : Amp) (k : Space3) (a : Component) :
    delayed d (fun p => A p a) k = freeFlight d A k a := by
  unfold delayed freeFlight cis
  push_cast
  ring_nf

private theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_conj (s : ℝ) : conj (cis s) = cis (-s) := by
  rw [cis, ← Complex.exp_conj, cis]
  simp [map_mul]

private theorem positionWave_delayed (f : Space3 → ℂ) (d : ℝ) (x : Space3) :
    positionWave (delayed d f) 0 x = positionWave f d x := by
  unfold positionWave
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    change cis (⟪x, k⟫_ℝ - 0 * ‖k‖) * (cis (-(d * ‖k‖)) * f k) =
      cis (⟪x, k⟫_ℝ - d * ‖k‖) * f k
    rw [zero_mul, sub_zero, sub_eq_add_neg, cis_add, mul_assoc]


open scoped FourierTransform
open private frequencyScale frequencyScale_pos fourierFactor fourierFactor_jacobian complexify
  transformSchwartz_formula from QG.Boson.Labels.Fourier

/-- The real Schwartz transform and the Cartesian inverse wave use exactly
the same physical frequency scale and Lebesgue normalization. -/
theorem positionWave_transform (f : Test) (x : Space3) :
    positionWave (transformSchwartz f) 0 x = (f x : ℂ) := by
  let g := complexify f
  let G : Space3 → ℂ := fun p => cis (frequencyScale * ⟪p, x⟫_ℝ) * (𝓕 g) p
  have hterm (k : Space3) : cis ⟪x, k⟫_ℝ * transformSchwartz f k =
      (fourierFactor : ℂ) * G (frequencyScale⁻¹ • k) := by
    rw [transformSchwartz_formula]
    change cis ⟪x, k⟫_ℝ * ((fourierFactor : ℂ) * (𝓕 g) (frequencyScale⁻¹ • k)) =
      (fourierFactor : ℂ) * (cis (frequencyScale * ⟪frequencyScale⁻¹ • k, x⟫_ℝ) *
        (𝓕 g) (frequencyScale⁻¹ • k))
    rw [real_inner_smul_left, ← mul_assoc frequencyScale,
      mul_inv_cancel₀ frequencyScale_pos.ne', one_mul, real_inner_comm x k, mul_left_comm]
  have hInv : (∫ k, G k) = g x := by
    calc
      _ = (𝓕⁻ (𝓕 g)) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by
          simp only [G, frequencyScale, cis, smul_eq_mul, mul_comm Complex.I]
      _ = _ := by rw [FourierTransform.fourierInv_fourier_eq]
  unfold positionWave
  simp only [cartesianPhase, zero_mul, sub_zero]
  change (fourierFactor : ℂ) * (∫ k, cis ⟪x, k⟫_ℝ * transformSchwartz f k) = _
  simp_rw [hterm]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume G frequencyScale_pos.le,
    finrank_euclideanSpace_fin, hInv]
  simp only [Complex.real_smul, g, complexify, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  have hJac : (fourierFactor : ℂ) ^ 2 * (frequencyScale : ℂ) ^ 3 = 1 := by
    exact_mod_cast fourierFactor_jacobian
  calc
    _ = ((fourierFactor : ℂ) ^ 2 * (frequencyScale : ℂ) ^ 3) * (f x : ℂ) := by push_cast; ring
    _ = _ := by rw [hJac, one_mul]

open QG.Boson.Annulus (fixedPart otherFixedPart fixedPart_reflect otherFixedPart_reflect)
open private reflectedProfile reflectedProfile_apply from QG.Boson.Annulus.InverseSlice

private def quadratureSchwartz (b : Bool) (f : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  if b then otherFixedPart f else fixedPart f

private theorem quadratureSchwartz_reflect (b : Bool) (f : 𝓢(Space3, ℂ)) (k : Space3) :
    conj (quadratureSchwartz b f (-k)) = quadratureSchwartz b f k := by
  cases b
  · exact fixedPart_reflect f k
  · exact otherFixedPart_reflect f k

private theorem phase_integrable (f : 𝓢(Space3, ℂ)) (x : Space3) :
    Integrable (fun k => cis ⟪x, k⟫_ℝ * f k) := by
  have hc : Continuous (fun k : Space3 => cis ⟪x, k⟫_ℝ) := by unfold cis; fun_prop
  refine (f.integrable (μ := volume)).mono ((hc.mul f.continuous).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun k => by
    rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem positionWave_zero_smul (f : 𝓢(Space3, ℂ)) (c : ℂ) (x : Space3) :
    positionWave (c • f : 𝓢(Space3, ℂ)) 0 x = c * positionWave f 0 x := by
  simp only [positionWave, cartesianPhase, zero_mul, sub_zero, smul_apply, smul_eq_mul, mul_left_comm (cis _)]
  rw [integral_const_mul]
  ring

private theorem positionWave_zero_add (f g : 𝓢(Space3, ℂ)) (x : Space3) :
    positionWave (f + g : 𝓢(Space3, ℂ)) 0 x = positionWave f 0 x + positionWave g 0 x := by
  simp only [positionWave, cartesianPhase, zero_mul, sub_zero, add_apply, mul_add]
  rw [integral_add (phase_integrable f x) (phase_integrable g x), mul_add]

private theorem positionWave_zero_sub (f g : 𝓢(Space3, ℂ)) (x : Space3) :
    positionWave (f - g : 𝓢(Space3, ℂ)) 0 x = positionWave f 0 x - positionWave g 0 x := by
  simp only [positionWave, cartesianPhase, zero_mul, sub_zero, sub_apply, mul_sub]
  rw [integral_sub (phase_integrable f x) (phase_integrable g x), mul_sub]

private theorem positionWave_zero_reflected (f : 𝓢(Space3, ℂ)) (x : Space3) :
    positionWave (reflectedProfile f) 0 x = conj (positionWave f 0 x) := by
  simp only [positionWave, cartesianPhase, zero_mul, sub_zero, map_mul, Complex.conj_ofReal,
    reflectedProfile_apply, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self (fun k => cis ⟪x, k⟫_ℝ * conj (f (-k))) volume]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by simp [cis_conj]

/-- The real physical quadrature maps, in position then momentum order. -/
def quadrature (b : Bool) : ℂ →L[ℝ] ℝ :=
  if b then Complex.imCLM else Complex.reCLM

private theorem quadratureSchwartz_invert (b : Bool) (f : 𝓢(Space3, ℂ)) (u : Test)
    (hu : transformSchwartz u = quadratureSchwartz b f) (x : Space3) :
    u x = quadrature b (positionWave f 0 x) := by
  have hinv := positionWave_transform u x
  rw [hu] at hinv
  apply_fun Complex.re at hinv
  rw [Complex.ofReal_re] at hinv
  rw [← hinv]
  cases b
  · simp only [quadratureSchwartz, quadrature, Bool.false_eq_true, ite_false, fixedPart,
      positionWave_zero_smul, positionWave_zero_add, positionWave_zero_reflected,
      Complex.reCLM_apply]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.conj_re]
    ring
  · simp only [quadratureSchwartz, quadrature, ite_true, otherFixedPart, positionWave_zero_smul,
      positionWave_zero_sub, positionWave_zero_reflected, Complex.imCLM_apply]
    rw [show Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.conj_im]
    ring


theorem quadrature_norm_le (b : Bool) : ‖quadrature b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  cases b
  · simpa only [quadrature, Bool.false_eq_true, ite_false, Complex.reCLM_apply,
      Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  · simpa only [quadrature, ite_true, Complex.imCLM_apply, Real.norm_eq_abs,
      one_mul] using Complex.abs_im_le_norm z

/-- The canonical real and imaginary parts formed by Fourier reflection. -/
def fibreQuadrature (b : Bool) (A : Amp) (k : Space3) : Fibre :=
  if b then (Complex.I / 2) • (realMate A k - A k)
  else (1 / 2 : ℂ) • (A k + realMate A k)

private theorem quadratureSchwartz_apply (b : Bool) (u : Component → 𝓢(Space3, ℂ)) (k : Space3) :
    (fun a => quadratureSchwartz b (u a) k) = fibreQuadrature b (fun k a => u a k) k := by
  funext a
  cases b <;>
    simp [quadratureSchwartz, fibreQuadrature, fixedPart, otherFixedPart, realMate,
      reflectedProfile_apply, smul_eq_mul, mul_add]

private theorem inverseCotton_sub (k : Space3) (v w : Fibre) :
    inverseCotton k (v - w) = inverseCotton k v - inverseCotton k w := by
  simp only [sub_eq_add_neg]
  rw [inverseCotton_add, ← neg_one_smul ℂ w, inverseCotton_smul, neg_one_smul]

private theorem inverseCotton_quadrature (b : Bool) (A : Amp) (k : Space3) :
    fibreQuadrature b (fun p => inverseCotton p (A p)) k = inverseCotton k (fibreQuadrature b A k) := by
  have hmate : realMate (fun p => inverseCotton p (A p)) k = inverseCotton k (realMate A k) :=
    funext fun a => inverseCotton_reflect k (A (-k)) a
  cases b <;> simp only [fibreQuadrature, Bool.false_eq_true, ite_false, ite_true, hmate,
    inverseCotton_smul, inverseCotton_add, inverseCotton_sub]

private theorem reflected_screen {A : Amp} (hA : ∀ k, Screen k (A k)) (k : Space3) :
    Screen k (realMate A k) := by
  obtain ⟨hs, ht, hp⟩ := hA (-k)
  simp only [Screen, realMate]
  refine ⟨fun i j => congrArg (starRingEnd ℂ) (hs i j), ?_, fun j => ?_⟩
  · rw [← map_sum, ht, map_zero]
  · have ht' : ∑ i, (k i : ℂ) * A (-k) (tt i j) = 0 := by
      simpa only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
        neg_eq_zero] using hp j
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg (starRingEnd ℂ) ht'

private theorem fibreQuadrature_screen (b : Bool) {A : Amp} (hA : ∀ k, Screen k (A k)) (k : Space3) :
    Screen k (fibreQuadrature b A k) := by
  cases b
  · exact screen_smul _ (screen_add (hA k) (reflected_screen hA k))
  · have hneg : Screen k (-A k) := by simpa only [neg_one_smul] using screen_smul (-1 : ℂ) (hA k)
    simpa only [fibreQuadrature, ite_true, sub_eq_add_neg] using
      screen_smul (Complex.I / 2) (screen_add (reflected_screen hA k) hneg)

/-- The complex travelling spectrum in the chosen Cauchy normalization. -/
def weightedSpectrum (h : ℝ) (b : Bool) (d : ℝ) (A : Amp) : Amp :=
  fun k => (slotWeight h b k : ℂ) • freeFlight d A k

private theorem weightedSpectrum_screen (h : ℝ) (b : Bool) (d : ℝ) {A : Amp}
    (hA : ∀ k, Screen k (A k)) (k : Space3) : Screen k (weightedSpectrum h b d A k) :=
  screen_smul _ (screen_smul _ (hA k))

private theorem delayed_potentialSymbol (h : ℝ) (b : Bool) (d : ℝ) (A : Amp) (k : Space3) :
    (fun a => delayed d (fun p => potentialSymbol h b A p a) k) =
      inverseCotton k (weightedSpectrum h b d A k) := by
  rw [weightedSpectrum, inverseCotton_smul]
  have hphase : freeFlight d A k = cis (-(d * ‖k‖)) • A k :=
    (funext fun a => phase_eq_freeFlight d A k a).symm
  rw [hphase, inverseCotton_smul]
  funext a
  simp only [delayed, potentialSymbol, Pi.smul_apply, smul_eq_mul]
  ring

private theorem weighted_quadrature (h : ℝ) (b : Bool) (d : ℝ) (A : Amp) (k : Space3) (a : Component) :
    fibreQuadrature b (weightedSpectrum h b d A) k a =
      (slotWeight h b k : ℂ) * fibreQuadrature b (freeFlight d A) k a := by
  cases b <;>
    simp only [fibreQuadrature, weightedSpectrum, Bool.false_eq_true, ite_false, ite_true, realMate,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, slotWeight_neg] <;> ring

private theorem weighted_quadrature_zero (h : ℝ) (b : Bool) (d : ℝ) (A : Amp) (a : Component) :
    fibreQuadrature b (weightedSpectrum h b d A) 0 a = 0 := by
  rw [weighted_quadrature]
  cases b <;> simp [slotWeight]

/-- Lift one reflected canonical Cauchy slot to real Schwartz scalar and tensor
potential tests. The tensor reconstruction uses the inverse Cotton multiplier,
and the pointwise spatial formulas use the unreflected travelling branch. -/
theorem exists_cauchySlot {h : ℝ} (hh : 0 < h) {A : Amp} (hA : CompactBand A)
    (hscreen : ∀ k, Screen k (A k)) (d : ℝ) (b : Bool) :
    ∃ u : CauchyTests,
      (∀ k a, fourierSlice u.slice k a = fibreQuadrature b (weightedSpectrum h b d A) k a) ∧
      (∀ x, u.scalar x = quadrature b (positionWave (fun k => potentialSymbol h b A k sc) d x)) ∧
      (∀ i j x, u.potential i j x =
        quadrature b (positionWave (fun k => potentialSymbol h b A k (tt i j)) d x)) := by
  let P (a : Component) := delayed d (fun k => potentialSymbol h b A k a)
  have hP (a : Component) : CompactBandComponent (P a) :=
    delayed_band d (potentialSymbol_band hh b hA a)
  let u (a : Component) := (hP a).compact.toSchwartzMap (hP a).smooth
  choose e he using fun a => transformSchwartz_preimage (quadratureSchwartz b (u a))
    (quadratureSchwartz_reflect b (u a))
  have hu (k : Space3) : (fun a => u a k) = inverseCotton k (weightedSpectrum h b d A k) :=
    delayed_potentialSymbol h b d A k
  let v := fibreQuadrature b (weightedSpectrum h b d A)
  have hv (k : Space3) : Screen k (v k) :=
    fibreQuadrature_screen b (weightedSpectrum_screen h b d hscreen) k
  have hFour (k : Space3) (a : Component) :
      transformSchwartz (e a) k = inverseCotton k (v k) a := by
    rw [he]
    change (fun a => quadratureSchwartz b (u a) k) a = _
    rw [quadratureSchwartz_apply, show (fun k a => u a k) =
      (fun k => inverseCotton k (weightedSpectrum h b d A k)) from funext hu,
      inverseCotton_quadrature]
  have hsym (i j : Axis) : e (tt i j) = e (tt j i) := by
    apply transformSchwartz_injective
    ext k
    simp only [hFour]
    exact (inverseCotton_screen (hv k)).1 i j
  let x : CauchyTests := ⟨e sc, fun i j => e (tt i j), hsym⟩
  have hspatial (a : Component) (r : Space3) :
      e a r = quadrature b (positionWave (fun k => potentialSymbol h b A k a) d r) := by
    rw [← positionWave_delayed]
    exact quadratureSchwartz_invert b (u a) (e a) (he a) r
  refine ⟨x, ?_, hspatial sc, fun i j => hspatial (tt i j)⟩
  intro k a
  rw [fourierSlice_component]
  rcases a with ⟨i, j⟩ | a
  · change transformSchwartz (cottonTest x.potential i j) k = v k (tt i j)
    rw [fourier_cottonTest, show (fun a b => transformSchwartz (x.potential a b) k) =
      tensorPart (inverseCotton k (v k)) from funext fun a => funext fun b => hFour k (tt a b)]
    by_cases hk : k = 0
    · subst k
      change cottonSymbol (kCoord 0) (tensorPart (inverseCotton 0 (v 0))) i j = _
      rw [cottonSymbol_on_screen (inverseCotton_screen (hv 0))]
      simp [v, weighted_quadrature_zero]
    · exact cottonSymbol_inverseCotton hk (hv k) i j
  · cases a
    exact (hFour k sc).trans (inverseCotton_sc k (v k))

/-- The uncut real Schwartz Cauchy pair has exactly the prescribed travelling
canonical amplitude and gives the real and imaginary quadratures of the
scalar and inverse Cotton waves. -/
theorem exists_cauchyLabel {h : ℝ} (hh : 0 < h) {A : Amp} (hA : CompactBand A)
    (hscreen : ∀ k, Screen k (A k)) (d : ℝ) :
    ∃ q p : CauchyTests, amplitude h (q.slice, p.slice) = freeFlight d A ∧
      (∀ x, q.scalar x = (positionWave (fun k => potentialSymbol h false A k sc) d x).re) ∧
      (∀ x, p.scalar x = (positionWave (fun k => potentialSymbol h true A k sc) d x).im) ∧
      (∀ i j x, q.potential i j x = (positionWave (fun k => potentialSymbol h false A k (tt i j)) d x).re) ∧
      (∀ i j x, p.potential i j x = (positionWave (fun k => potentialSymbol h true A k (tt i j)) d x).im) := by
  obtain ⟨q, hq, hqs, hqt⟩ := exists_cauchySlot hh hA hscreen d false
  obtain ⟨p, hp, hps, hpt⟩ := exists_cauchySlot hh hA hscreen d true
  refine ⟨q, p, ?_, hqs, hps, hqt, hpt⟩
  funext k a
  by_cases hk : k = 0
  · subst k
    change (_ / (Real.sqrt (2 * h * ‖(0 : Space3)‖) : ℂ)) = _
    have ha := image_eq_zero_of_notMem_tsupport (hA a).away
    simp [freeFlight, show A 0 a = 0 from ha]
  · have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have hroot : (Real.sqrt (2 * h * ‖k‖) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity [norm_pos_iff.mpr hk])).ne'
    change ((‖k‖ : ℂ) * fourierSlice q.slice k a + Complex.I * fourierSlice p.slice k a) /
      (Real.sqrt (2 * h * ‖k‖) : ℂ) = _
    rw [hq, hp, weighted_quadrature, weighted_quadrature]
    simp only [slotWeight, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_div,
      fibreQuadrature, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    let r : ℂ := ‖k‖
    let s : ℂ := Real.sqrt (2 * h * ‖k‖)
    let u := freeFlight d A k a
    let v := realMate (freeFlight d A) k a
    change (r * ((s / r) * ((1 / 2 : ℂ) * (u + v))) +
      Complex.I * (s * ((Complex.I / 2) * (v - u)))) / s = u
    have hcancel : r * (s / r) = s := by
      rw [div_eq_mul_inv, mul_left_comm r s, mul_inv_cancel₀ (show r ≠ 0 from hK), mul_one]
    rw [← mul_assoc r, hcancel]
    apply (div_eq_iff (show s ≠ 0 from hroot)).mpr
    ring_nf
    rw [Complex.I_sq]
    ring


open TerminalRadialWindow (Taper)
open TerminalOuterLocalization (cartesianSymbol cartesianSymbol_regular)

/-- The scalar taper and radial normalization applied inside the canonical
Cartesian physical symbol, simultaneously in every component. -/
def taperedBand (T : Taper) (physical : Amp) : Amp :=
  fun k => ((T.χ ‖k‖ : ℂ) / Real.sqrt (2 * Real.pi)) • physical k

theorem taperedBand_component (T : Taper) (physical : Amp) (a : Component) :
    (fun k => taperedBand T physical k a) =
      cartesianSymbol T (fun k => physical k a) (fun _ => 1) := by
  funext k
  simp only [taperedBand, cartesianSymbol, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

theorem taperedBand_screen (T : Taper) {physical : Amp}
    (hscreen : ∀ k, Screen k (physical k)) (k : Space3) : Screen k (taperedBand T physical k) :=
  screen_smul _ (hscreen k)

theorem taperedBand_compactBand {T : Taper} {physical : Amp} {lo hi : ℝ}
    (hlo : 0 < lo) (hBand : tsupport T.χ ⊆ Icc lo hi) (hT : ContDiff ℝ ∞ T.χ)
    (hphysical : ∀ k ≠ 0, ∀ a, ContDiffAt ℝ ∞ (fun x => physical x a) k) :
    CompactBand (taperedBand T physical) := by
  intro a
  rw [taperedBand_component]
  obtain ⟨hs, hc, hz⟩ := cartesianSymbol_regular hlo hBand hT (fun k hk => hphysical k hk a)
    (fun _ _ => contDiffAt_const)
  exact ⟨hs, hc, hz⟩

/-- The post-inverse Cotton component is a Cartesian symbol with the same
taper and radial normalization. The inverse acts on the entire TT fibre
before a tensor component is selected. -/
theorem potentialSymbol_taperedBand (h : ℝ) (b : Bool) (T : Taper) (physical : Amp) (a : Component) :
    (fun k => potentialSymbol h b (taperedBand T physical) k a) =
      cartesianSymbol T (fun k => potentialSymbol h b physical k a) (fun _ => 1) := by
  funext k
  simp only [potentialSymbol, taperedBand, inverseCotton_smul, Pi.smul_apply, smul_eq_mul,
    cartesianSymbol, mul_one]
  ring

/-- The retained travelling band determines both uncut real Cauchy tests.
The symbol in each spatial identity uses exactly the taper and Fourier
normalization of the retained band. -/
theorem exists_taperedCauchyLabel {h : ℝ} (hh : 0 < h) {T : Taper} {physical : Amp}
    {lo hi : ℝ} (hlo : 0 < lo) (hBand : tsupport T.χ ⊆ Icc lo hi)
    (hT : ContDiff ℝ ∞ T.χ)
    (hphysical : ∀ k ≠ 0, ∀ a, ContDiffAt ℝ ∞ (fun x => physical x a) k)
    (hscreen : ∀ᵐ k ∂volume, Screen k (physical k)) (d : ℝ) :
    ∃ q p : CauchyTests, amplitude h (q.slice, p.slice) = freeFlight d (taperedBand T physical) ∧
      ∀ b : Bool,
        let u := if b then p else q
        (∀ x, u.scalar x = quadrature b
          (positionWave (cartesianSymbol T (fun k => potentialSymbol h b physical k sc) (fun _ => 1)) d x)) ∧
        (∀ i j x, u.potential i j x = quadrature b
          (positionWave (cartesianSymbol T (fun k => potentialSymbol h b physical k (tt i j)) (fun _ => 1)) d x)) := by
  have hc := taperedBand_compactBand hlo hBand hT hphysical
  have hs := hc.screen_of_ae (hscreen.mono fun k hk => screen_smul _ hk)
  obtain ⟨q, p, hamp, hqS, hpS, hqT, hpT⟩ := exists_cauchyLabel hh hc hs d
  refine ⟨q, p, hamp, fun b => ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false, quadrature, Complex.reCLM_apply]
    exact ⟨fun x => by simpa only [potentialSymbol_taperedBand] using hqS x,
      fun i j x => by simpa only [potentialSymbol_taperedBand] using hqT i j x⟩
  · simp only [ite_true, quadrature, Complex.imCLM_apply]
    exact ⟨fun x => by simpa only [potentialSymbol_taperedBand] using hpS x,
      fun i j x => by simpa only [potentialSymbol_taperedBand] using hpT i j x⟩


open QG.ScalarModel.Null
open QG.ScalarModel.BH (mode)
open private kernel from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow

/-- The travelling angular mode at a retained distance uses exactly the
radial plane kernel, including its radial half-density and normalization. -/
theorem freeFlight_taperedMode (T : Taper) (H : Harmonics) (i : ModeIndex) (d : ℝ) :
    freeFlight d (taperedBand T (mode H i (fun _ => 1))) = mode H i (kernel T d) := by
  funext k a
  rw [← phase_eq_freeFlight]
  simp only [delayed, taperedBand, Pi.smul_apply, smul_eq_mul, mode, one_mul, kernel]
  rw [show -(d * ‖k‖) = -‖k‖ * d by ring]
  ring

end QG.Scalar.Evaporation.TerminalCottonInverse
