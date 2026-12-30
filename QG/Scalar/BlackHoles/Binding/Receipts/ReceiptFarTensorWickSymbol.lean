import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarWickSymbol

/-! The tensor-marked mixed Wick placement in the two retained scalar momentum coordinates. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarTensorWickSymbol

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Fields
open ReceiptFarWickSymbol (Cartesian markedPlane markedPlane_pair nonzeroPlane AnnularCut annuli
  dyadicFactor dyadicFactor_smoothOn JetBound)
open ReceiptFarSymbolSeries (cartesianPair)
open ReceiptFarKernelOperator (maskedKernel cut_cartesian_kernel_operator)
open ReceiptFarConvolution (WaveLp)
open ReceiptWickExteriorSlice (rawMixedPlacement screenedRatio white_mixedPlacement_screened orderedMixed_dilation)
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private firstLeg_apply from QG.Boson.Removal.Spin
open private markedPlane_smooth norm_markedPlane_smooth isOpen_nonzeroPlane mem_cartesian_cube
  tensorLeg_pair scalarLeg_pair from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarWickSymbol

abbrev TensorIndex := Axis × Axis

/-- The marked packet retains its original tensor entries at the marked momentum. -/
def tensorAmplitude (w : TensorIndex → Space3 → ℂ) : Amp :=
  fun p => Sum.elim (fun a => w a p) (fun _ => 0)

/-- Conjugate momentum reflection of the complete marked tensor packet. -/
def reflectedWave (w : TensorIndex → Space3 → ℂ) (a : TensorIndex) (p : Space3) : ℂ :=
  conj (w a (-p))

@[simp] theorem tensorAmplitude_reflected (w : TensorIndex → Space3 → ℂ) :
    tensorAmplitude (reflectedWave w) = realMate (tensorAmplitude w) := by
  funext p a
  cases a <;> simp [tensorAmplitude, reflectedWave, realMate]

/-- The literal screened coefficient of one tensor entry in the marked-first lab shell. -/
def markedLabCoefficient (c : Constants) (cut : ShearCut) (a : TensorIndex) (p : Shell 3) : ℂ :=
  (mixedNormalization c * cut.weight p * screenedRatio (p 1) (p 2) a.1 a.2 : ℝ)

/-- One tensor entry of the comoving first-leg contraction. Both retained legs are scalar. -/
def markedEntry (c : Constants) (cut : ShearCut) (L : ℝ) (a : TensorIndex) (w : Space3 → ℂ)
    (k l : Space3) : ℂ :=
  firstLeg (tt a.1 a.2) (rareReturn_dilatedShell L (markedLabCoefficient c cut a))
    (tensorAmplitude (fun _ => w)) (k, l)

/-- The sum of the actual tensor entries gives the tensor-marked mixed contraction. -/
def markedContraction (c : Constants) (cut : ShearCut) (L : ℝ) (w : TensorIndex → Space3 → ℂ)
    (k l : Space3) : ℂ :=
  ∑ a, markedEntry c cut L a (w a) k l

private theorem planeTriple_tensorMarked (k l : Space3) :
    planeTriple (-k-l,k) = markedPlane (cartesianPair k l) := by
  rw [markedPlane_pair]
  funext j
  fin_cases j
  · rfl
  · rfl
  · change -(-k-l)-k = l
    abel

/-- In lab variables the full tensor-entry sum is exactly the ordered raw mixed density
with the tensor marked and the two retained scalar amplitudes set to one. -/
theorem markedLabCoefficient_literal (c : Constants) (cut : ShearCut) (w : TensorIndex → Space3 → ℂ)
    (k l : Space3) (hw : Screen (-k-l) (tensorAmplitude w (-k-l))) :
    rawMixedPlacement c cut (white c.hbar (tensorAmplitude w))
      (white c.hbar (ReceiptFarWickSymbol.scalarAmplitude (fun _ => 1)))
      (white c.hbar (ReceiptFarWickSymbol.scalarAmplitude (fun _ => 1))) (-k-l,k) =
    ∑ a : TensorIndex, firstLeg (tt a.1 a.2) (markedLabCoefficient c cut a) (tensorAmplitude w) (k,l) := by
  rw [white_mixedPlacement_screened _ _ _ _ _ _ _ hw, planeTriple_tensorMarked, markedPlane_pair,
    Fintype.sum_prod_type]
  simp only [show -(-k-l)-k = l by abel]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [firstLeg_apply]
  simp [markedLabCoefficient, tensorAmplitude, ReceiptFarWickSymbol.scalarAmplitude, tt, sc]

/-- The screened mixed ratio of the two retained scalar momenta in the tensor entry `a`. -/
def screenedFactor (a : TensorIndex) (x : Cartesian) : ℂ :=
  (screenedRatio (markedPlane x 1) (markedPlane x 2) a.1 a.2 : ℝ)

/-- The comoving coefficient keeps the physical inverse length, the actual lab dyadic
weight, and the marked wave evaluated at the negative sum of the retained momenta. -/
theorem markedEntry_factor (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (a : TensorIndex) (w : Space3 → ℂ) (k l : Space3) :
    markedEntry c cut L a w k l =
      ((mixedNormalization c / L : ℝ) * w (-k-l)) *
        (screenedFactor a (cartesianPair k l) * dyadicFactor cut L (cartesianPair k l)) := by
  unfold markedEntry screenedFactor dyadicFactor
  rw [markedPlane_pair, firstLeg_apply]
  unfold rareReturn_dilatedShell markedLabCoefficient
  change (L ^ (-3/2 : ℝ) : ℝ) *
      (↑(mixedNormalization c * cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j) *
        screenedRatio (L⁻¹ • k) (L⁻¹ • l) a.1 a.2) : ℂ) * w (-k-l) =
    ↑(mixedNormalization c / L) * w (-k-l) *
      ((screenedRatio k l a.1 a.2 : ℂ) * ↑(cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j)))
  push_cast
  have hh := congrArg Complex.ofReal (orderedMixed_dilation c hL k l a.1 a.2)
  push_cast at hh
  calc
    _ = ((L ^ (-3/2 : ℝ) : ℝ) * ((mixedNormalization c : ℂ) *
        (screenedRatio (L⁻¹ • k) (L⁻¹ • l) a.1 a.2 : ℝ))) *
        (cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j) : ℝ) * w (-k-l) := by ring
    _ = _ := by rw [hh]; ring

/-- The reflected marked packet contributes the conjugate of the same tensor entry at
`k+l`. The scalar kernel amplitudes and physical dilation are unchanged. -/
theorem markedEntry_reflected (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (w : TensorIndex → Space3 → ℂ) (a : TensorIndex) (k l : Space3) :
    markedEntry c cut L a (reflectedWave w a) k l =
      ((mixedNormalization c / L : ℝ) * conj (w a (k+l))) *
        (screenedFactor a (cartesianPair k l) * dyadicFactor cut L (cartesianPair k l)) := by
  rw [markedEntry_factor c cut hL]
  rw [reflectedWave, show -(-k-l) = k+l by abel]

/-- Smoothness of the literal retained ratio away from the three zero sections. -/
theorem screenedFactor_smoothOn (a : TensorIndex) : ContDiffOn ℝ ∞ (screenedFactor a) nonzeroPlane := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hlast (y : Cartesian) : -markedPlane y 1 - markedPlane y 2 = markedPlane y 0 := rfl
  have hcoord (i : Axis) : ContDiffAt ℝ ∞ (fun y => markedPlane y 1 i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (markedPlane_smooth ∞ 1).contDiffAt
  have hpos (i : Fin 3) : 0 < ‖markedPlane x i‖ := norm_pos_iff.mpr (hx i)
  have hn := norm_markedPlane_smooth hx
  have hprod := mul_pos (mul_pos (hpos 1) (hpos 2)) (hpos 0)
  have hsum := add_pos (add_pos (hpos 1) (hpos 2)) (hpos 0)
  have hroot := (((hn 1).mul (hn 2)).mul (hn 0)).sqrt hprod.ne'
  have hden := hroot.mul (((hn 1).add (hn 2)).add (hn 0))
  unfold screenedFactor screenedRatio
  simp_rw [hlast]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (((hcoord a.1).mul (hcoord a.2)).neg.div hden (mul_pos (Real.sqrt_pos.2 hprod) hsum).ne')

/-- The retained two-scalar symbol for one tensor entry, with the annular cut included. -/
def cutSymbol {δ M P : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (L : ℝ) (a : TensorIndex) :
    Cartesian → ℂ := fun x => χ.cutoff x • (screenedFactor a x * dyadicFactor cut L x)

theorem cutSymbol_support {δ M P : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (L : ℝ)
    (a : TensorIndex) : tsupport (cutSymbol χ cut L a) ⊆ Metric.ball 0 (P / 2) :=
  fun _ hx => (χ.support_region (tsupport_smul_subset_left _ _ hx)).2

/-- Smoothness across the outer annular boundary and all excluded zero sections. -/
theorem cutSymbol_smooth {δ M P L : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (hL : 0 < L)
    (a : TensorIndex) : ContDiff ℝ ∞ (cutSymbol χ cut L a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ nonzeroPlane
  · have h := isOpen_nonzeroPlane.mem_nhds hx
    exact χ.smooth.contDiffAt.smul
      (((screenedFactor_smoothOn a).contDiffAt h).mul ((dyadicFactor_smoothOn cut hL).contDiffAt h))
  · have hout : x ∉ tsupport χ.cutoff := fun h => hx (χ.support_region h).1
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
    simp [cutSymbol, hy]

/-- A fixed design has uniform Cartesian Fréchet bounds through order seven on each
of the actual tensor entries. -/
theorem cutSymbol_boundedDerivatives {δ M P L : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (hL : 0 < L)
    (a : TensorIndex) : ∃ D : ℝ, 0 ≤ D ∧ JetBound (cutSymbol χ cut L a) (fun _ => D) := by
  have hs : HasCompactSupport (cutSymbol χ cut L a) :=
    (isCompact_closedBall (0 : Cartesian) (P / 2)).of_isClosed_subset isClosed_closure
      ((cutSymbol_support χ cut L a).trans Metric.ball_subset_closedBall)
  exact hs.exists_bound_iteratedFDeriv (cutSymbol_smooth χ cut hL a) 7

theorem markedEntry_cutSymbol {δ M P L : ℝ} (χ : AnnularCut δ M P) (c : Constants)
    (cut : ShearCut) (hL : 0 < L) (a : TensorIndex) (w : Space3 → ℂ) (k l : Space3)
    (hkl : w (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) :
    markedEntry c cut L a w k l =
      ((mixedNormalization c / L : ℝ) * w (-k-l)) * cutSymbol χ cut L a (cartesianPair k l) := by
  rw [markedEntry_factor c cut hL]
  by_cases hw : w (-k-l) = 0
  · simp only [hw, mul_zero, zero_mul]
  · rw [cutSymbol, χ.one_on _ (hkl hw), one_smul]

/-- The componentwise realization of the marked contraction uses one physical marked tensor. -/
theorem markedContraction_firstLeg (c : Constants) (cut : ShearCut) (L : ℝ)
    (w : TensorIndex → Space3 → ℂ) (k l : Space3) :
    markedContraction c cut L w k l =
      ∑ a : TensorIndex, firstLeg (tt a.1 a.2)
        (rareReturn_dilatedShell L (markedLabCoefficient c cut a)) (tensorAmplitude w) (k,l) := by
  unfold markedContraction markedEntry
  apply Finset.sum_congr rfl
  intro a _
  simp only [firstLeg_apply]
  rfl

/-- The conjugate momentum reflection preserves the Schwartz class. -/
def reflectedSchwartz (w : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := Space3)) w).postcompCLM
    Complex.conjCLE.toContinuousLinearMap

@[simp] theorem reflectedSchwartz_apply (w : 𝓢(Space3, ℂ)) (p : Space3) :
    reflectedSchwartz w p = conj (w (-p)) := rfl

/-- The spatial Fourier norm is identical for the packet and its conjugate momentum reflection. -/
theorem reflectedSchwartz_fourier (w : 𝓢(Space3, ℂ)) (x : Space3) :
    (𝓕 (reflectedSchwartz w)) x = conj ((𝓕 w) x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  let f (k : Space3) := conj (Complex.exp (↑(-2 * Real.pi * ⟪k, x⟫) * Complex.I) • w k)
  change _ = ∫ k, f k
  rw [← integral_neg_eq_self f volume]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  simp only [f, reflectedSchwartz_apply,
    smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- A finite collection of component kernels acts by the sum of its literal masked
Lebesgue operators. Each component keeps its own Fourier and scaled derivative budgets. -/
theorem sum_cut_cartesian_kernel_operator {ι : Type*} [Fintype ι] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {P : ℝ}, 0 < P → ∀ (F : ι → Cartesian → ℂ),
      (∀ a, ContDiff ℝ 7 (F a)) → (∀ a, tsupport (F a) ⊆ Metric.ball 0 (P / 2)) →
      ∀ (B : ι → ℝ), (∀ a j, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j (F a) x‖ ≤ B a) →
      ∀ (w : ι → 𝓢(Space3, ℂ)) (C : ι → ℝ), (∀ a, 0 < C a) →
      (∀ a x, ‖(𝓕 (w a)) x‖ ≤ C a) →
      ∀ (K : ι → Space3 → Space3 → ℂ) (scale : ι → ℂ) (U V : Set Space3),
      MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ∀ l ∈ V, cartesianPair k l ∈ Metric.ball 0 (P / 2)) →
      (∀ a, ∀ k ∈ U, ∀ l ∈ V, K a k l = (scale a * w a (-k-l)) * F a (cartesianPair k l)) →
      ∃ T : WaveLp →L[ℂ] WaveLp,
        ‖T‖ ≤ ∑ a, (‖scale a‖ * C a) * (A * B a) ∧
        ∀ v : WaveLp,
          (∀ k, Integrable (fun l => maskedKernel (fun p q => ∑ a, K a p q) U V k l * v l)
            (volume : Measure Space3)) ∧
          ⇑(T v) =ᵐ[volume] fun k => ∫ l, maskedKernel (fun p q => ∑ a, K a p q) U V k l * v l := by
  obtain ⟨A, hA, hOperator⟩ := cut_cartesian_kernel_operator
  refine ⟨A, hA, ?_⟩
  intro P hP F hF hSupport B hB w C hC hw K scale U V hU hV hBands hK
  have hzero (a : ι) (x : Cartesian) : ‖F a x‖ ≤ B a := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hB a 0 (by decide) x
  have hseven (a : ι) (x : Cartesian) : ‖iteratedFDeriv ℝ 7 (F a) x‖ ≤ B a / P ^ 7 :=
    (le_div_iff₀ (pow_pos hP 7)).mpr (by simpa only [mul_comm] using hB a 7 le_rfl x)
  choose S hS hIntegral using fun a => hOperator hP (F a) (hF a) (hSupport a) (hzero a) (hseven a)
    (w a) (hC a) (hw a) (K a) (scale a) U V hU hV hBands (hK a)
  refine ⟨∑ a, S a, (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_), ?_⟩
  · have he (a : ι) : P ^ 7 * (B a / P ^ 7) = B a := mul_div_cancel₀ _ (pow_ne_zero _ hP.ne')
    simpa only [he, max_self] using hS a
  · intro v
    have hInt (a : ι) (k : Space3) := (hIntegral a v).1 k
    have he (k l : Space3) : maskedKernel (fun p q => ∑ a, K a p q) U V k l * v l =
        ∑ a, maskedKernel (K a) U V k l * v l := by
      by_cases h : k ∈ U ∧ l ∈ V <;> simp [maskedKernel, h, Finset.sum_mul]
    refine ⟨fun k => ?_, ?_⟩
    · simpa only [he] using integrable_finsetSum Finset.univ (fun a _ => hInt a k)
    · have hAE : ∀ᵐ k ∂volume, ∀ a, S a v k = ∫ l, maskedKernel (K a) U V k l * v l :=
        ae_all_iff.mpr (fun a => (hIntegral a v).2)
      simp only [sum_apply]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun a => S a v), hAE] with k hk hka
      rw [hk, show (fun l => maskedKernel (fun p q => ∑ a, K a p q) U V k l * v l) =
        (fun l => ∑ a, maskedKernel (K a) U V k l * v l) from funext (he k),
        integral_finsetSum _ (fun a _ => hInt a k)]
      exact Finset.sum_congr rfl (fun a _ => hka a)

/-- The actual two-scalar Lebesgue operator for the tensor-marked mixed placement.
The Cartesian derivative costs and the Fourier bound apply entry by entry to the physical wave. -/
theorem markedContraction_operator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {δ M P L : ℝ}, 0 < P → M < P / 2 → 0 < L →
      ∀ (χ : AnnularCut δ M P) (c : Constants) (cut : ShearCut) (B : TensorIndex → ℝ),
      (∀ a j, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j (cutSymbol χ cut L a) x‖ ≤ B a) →
      ∀ (w : TensorIndex → 𝓢(Space3, ℂ)) (C : TensorIndex → ℝ), (∀ a, 0 < C a) →
      (∀ a x, ‖(𝓕 (w a)) x‖ ≤ C a) →
      ∀ (U V : Set Space3), MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ‖k‖ ≤ M) → (∀ l ∈ V, ‖l‖ ≤ M) →
      (∀ a, ∀ k ∈ U, ∀ l ∈ V, w a (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) →
      ∃ T : WaveLp →L[ℂ] WaveLp,
        ‖T‖ ≤ ∑ a, (‖(mixedNormalization c / L : ℝ)‖ * C a) * (A * B a) ∧
        ∀ v : WaveLp,
          (∀ k, Integrable (fun l => maskedKernel (markedContraction c cut L (fun a => w a)) U V k l * v l)
            (volume : Measure Space3)) ∧
          ⇑(T v) =ᵐ[volume] fun k => ∫ l, maskedKernel (markedContraction c cut L (fun a => w a)) U V k l * v l := by
  obtain ⟨A, hA, hOperator⟩ := sum_cut_cartesian_kernel_operator (ι := TensorIndex)
  refine ⟨A, hA, ?_⟩
  intro δ M P L hP hMP hL χ c cut B hB w C hC hw U V hU hV hUpperU hUpperV hRetained
  have hBands (k : Space3) (hk : k ∈ U) (l : Space3) (hl : l ∈ V) :
      cartesianPair k l ∈ Metric.ball 0 (P / 2) :=
    mem_cartesian_cube hP hMP (by simpa only [tensorLeg_pair] using hUpperU k hk)
      (by simpa only [scalarLeg_pair] using hUpperV l hl)
  obtain ⟨T, hT, hIntegral⟩ := hOperator hP (cutSymbol χ cut L)
    (fun a => (cutSymbol_smooth χ cut hL a).of_le (by simp)) (cutSymbol_support χ cut L) B hB w C hC hw
    (fun a => markedEntry c cut L a (w a)) (fun _ => (mixedNormalization c / L : ℝ)) U V hU hV hBands
    (fun a k hk l hl => markedEntry_cutSymbol χ c cut hL a (w a) k l (hRetained a k hk l hl))
  exact ⟨T, by simpa only [Complex.norm_real] using hT, hIntegral⟩

end QG.Scalar.Binding.ReceiptFarTensorWickSymbol
