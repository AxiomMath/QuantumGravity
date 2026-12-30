import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCompactReadout
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickRealProductReadout

/-! Identify the sampled band with the actual attained compact spectrum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ContDiff InnerProductSpace Topology
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

open private wick_cis_norm from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase
open private maskedPair_integrable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCompactReadout
open private weighted_screen from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyReadout
open QG.Boson.TensorTests (screenCoordinate_screen)
open QG.Scalar.Evaporation.TerminalCottonInverse (inverseCotton_screen)
open QG.Scalar.Evaporation.TerminalCompactLabels (CauchyTests)
open QG.Scalar.Evaporation.TerminalContractedShellMembership (whiteTestSpectrum)

private theorem wickPhase_mul_integrable {M : Plane → ℂ} (hM : Integrable M whiteWickPlaneVolume)
    (x : Plane) : Integrable (fun q : Plane => cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ) * M q)
      whiteWickPlaneVolume := by
  have hC : Continuous (fun q : Plane => cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ)) := by
    unfold cis
    fun_prop
  exact hM.norm.mono' (hC.aestronglyMeasurable.mul hM.aestronglyMeasurable)
    (ae_of_all _ fun q => by rw [norm_mul, wick_cis_norm, one_mul])

private theorem whiteWickPlanePosition_sum {ι : Type*} (s : Finset ι) (M : ι → Plane → ℂ)
    (hM : ∀ i ∈ s, Integrable (M i) whiteWickPlaneVolume) (x : Plane) :
    whiteWickPlanePosition (fun p => ∑ i ∈ s, M i p) x = ∑ i ∈ s, whiteWickPlanePosition (M i) x := by
  simp only [whiteWickPlanePosition, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi => wickPhase_mul_integrable (hM i hi) x), Finset.smul_sum]

/-- Each original attained compact component is the same two-mask cut of
one integrable symbol supported in the fixed physical momentum ball. -/
theorem whiteWickAttainedCompactSpectrum_hasBand (c : Constants) (cut : ShearCut)
    (u : ℝ) (hu : 0 ≤ u) {c₀ c₁ ν R : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν) :
    ∀ᶠ K : ℝ in atTop, ∀ {ℓ L : ℝ},
      c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) → ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
      ∀ (g : ComponentSpace Component),
      (∀ t, MemLp (g t : Space3 → ℂ) 2 volume) →
      (∀ t, ∀ᵐ z ∂volume, R < ‖z‖ → g t z = 0) →
      ∀ (χ : Test), HasCompactSupport (χ : Space3 → ℝ) →
      ∀ r s : Component, ∃ M : Plane → ℂ,
        Integrable M whiteWickPlaneVolume ∧
        (∀ᵐ p ∂whiteWickPlaneVolume, p ∉ Metric.closedBall (0 : Plane) 2 → M p = 0) ∧
        (fun q => whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q r s) =
          whiteWickPlaneMomentum (fun x =>
            (χ x.1 : ℂ) * (χ x.2 : ℂ) * whiteWickPlanePosition M x) := by
  classical
  obtain ⟨_, _, _, _, hScale⟩ := whiteWickAttained_powers hc₀ hc₁ hν
  filter_upwards [hScale] with K hK
  intro ℓ L hLo hHi hL hL₁ g hg hgR χ hχ r s
  obtain ⟨hℓ, hL₀, hU, _⟩ := hK.2 hLo hHi hL hL₁
  let ι := Spins 3 × Component
  let B (t : ι) := whiteWickCauchyPair_actualGateSymbol c cut t.1 r s t.2 u L K ℓ
  let D (t : ι) := whiteWickSumInput (-ℓ) (B t) (g t.2)
  let M (p : Plane) := ∑ t : ι, D t p
  have hB (t : ι) : Continuous (B t) ∧ tsupport (B t) ⊆ Metric.closedBall 0 2 := by
    obtain ⟨_, _, hG⟩ := whiteWickCauchyPair_normalizedGate_fderiv_le c cut t.1 r s t.2 u hu
    obtain ⟨hBc, hBs, _⟩ := hG (zero_lt_one.trans_le hℓ) (zero_lt_one.trans_le hK.1) hL₀ hL₁ hU
    exact ⟨hBc.continuous, hBs⟩
  have hD (t : ι) : Continuous (D t) :=
    whiteWickSumInput_continuous (hB t).1 _ (whiteWickCompactLift_l1 R (hg t.2) (hgR t.2)).1
  have hDc (t : ι) : HasCompactSupport (D t) :=
    whiteWickSumInput_hasCompactSupport ((isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) (hB t).2) _ _
  have hDI (t : ι) : Integrable (D t) whiteWickPlaneVolume :=
    (hD t).integrable_of_hasCompactSupport (hDc t)
  refine ⟨M, integrable_finsetSum _ (fun t _ => hDI t), ae_of_all _ (fun p hp => ?_), ?_⟩
  · exact Finset.sum_eq_zero fun t _ => by
      have h0 := image_eq_zero_of_notMem_tsupport (fun ht => hp ((hB t).2 ht))
      simp [D, whiteWickSumInput, h0]
  funext q
  let U (t : ι) := whiteWickPlanePosition (D t)
  let A (t : ι) (x : Plane) := (χ x.1 : ℂ) * (χ x.2 : ℂ) * U t x
  have hA (t : ι) : Integrable (A t) whiteWickPlaneVolume :=
    maskedPair_integrable χ hχ (whiteWickPlanePosition_contDiff (hD t) (hDc t)).continuous
  change (∑ t : ι, whiteWickPlaneMomentum (A t) q) = _
  have hPos : whiteWickPlanePosition M = fun x => ∑ t : ι, U t x :=
    funext (whiteWickPlanePosition_sum Finset.univ D (fun t _ => hDI t))
  rw [hPos]
  have hEq (x : Plane) : (χ x.1 : ℂ) * (χ x.2 : ℂ) * (∑ t : ι, U t x) = ∑ t : ι, A t x :=
    Finset.mul_sum ..
  rw [show (fun x => (χ x.1 : ℂ) * (χ x.2 : ℂ) *
      (∑ t : ι, whiteWickPlanePosition (D t) x)) = (fun x => ∑ t : ι, A t x) from funext hEq]
  exact (whiteWickPlanePosition_sum Finset.univ A (fun t _ => hA t) (-q)).symm

/-- Use one Cartesian coordinate for the two orders of a tensor index pair. -/
def whiteWickOrderedComponent : Component → Component :=
  Sum.elim (fun ij => tt (min ij.1 ij.2) (max ij.1 ij.2)) (fun _ => sc)

private theorem inverseEntry_ordered (h : ℝ) (r t : Component) (k : Space3) :
    whiteWickCauchyInverseEntry h (whiteWickOrderedComponent r) t k =
      whiteWickCauchyInverseEntry h r t k := by
  rcases r with ⟨i,j⟩ | ⟨⟩
  · change whiteWickCauchyInverseEntry h (tt (min i j) (max i j)) t k =
      whiteWickCauchyInverseEntry h (tt i j) t k
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji]
      exact (inverseCotton_screen (weighted_screen h (screenCoordinate_screen t k))).1 j i
  · rfl

private theorem compactSpectrum_ordered (c : Constants) (cut : ShearCut)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) (χ : Test) (q : Plane) (r s : Component) :
    whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q
      (whiteWickOrderedComponent r) (whiteWickOrderedComponent s) =
    whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q r s := by
  have h (t : Spins 3 × Component) :
      whiteWickCauchyPair_actualGateSymbol c cut t.1 (whiteWickOrderedComponent r)
        (whiteWickOrderedComponent s) t.2 u L K ℓ =
      whiteWickCauchyPair_actualGateSymbol c cut t.1 r s t.2 u L K ℓ := by
    funext p
    simp only [whiteWickCauchyPair_actualGateSymbol, inverseEntry_ordered]
  simp only [whiteWickAttainedCompactSpectrum, whiteWickCauchyPair_actualGatePosition, h]

/-- A single real test in a scalar or symmetric Cartesian potential coordinate. -/
def whiteWickCoordinateTest (a : Component) (f : Test) : CauchyTests where
  scalar := if a = sc then f else 0
  potential i j := if a = whiteWickOrderedComponent (tt i j) then f else 0
  symmetric i j := by
    have h : whiteWickOrderedComponent (tt i j) = whiteWickOrderedComponent (tt j i) := by
      simp [whiteWickOrderedComponent, tt, min_comm i j, max_comm i j]
    rw [h]

private theorem coordinateTest_transform (a r : Component) (f : Test) (q : Space3) :
    Sum.elim (fun ij : Axis × Axis => transformSchwartz ((whiteWickCoordinateTest a f).potential
      ij.1 ij.2) q) (fun _ => transformSchwartz (whiteWickCoordinateTest a f).scalar q) r =
      if a = whiteWickOrderedComponent r then transformSchwartz f q else 0 := by
  rcases r with ⟨i,j⟩ | ⟨⟩
  · change transformSchwartz (if a = whiteWickOrderedComponent (tt i j) then f else 0) q =
      (if a = whiteWickOrderedComponent (tt i j) then transformSchwartz f q else 0)
    by_cases h : a = whiteWickOrderedComponent (tt i j)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_apply]
  · change transformSchwartz (if a = sc then f else 0) q =
      (if a = sc then transformSchwartz f q else 0)
    by_cases h : a = sc
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_apply]

/-- The two exact readouts on a separated pair are the product of the two
actual white multiplication spectra. -/
theorem whiteWickBilateralReadout_whiteTestProduct (h : ℝ) (q : Plane)
    (X Y : CauchyTests) (i j : Component) :
    let A (u : CauchyTests) (k : Space3) : Fibre := Sum.elim
      (fun uv : Axis × Axis => transformSchwartz (u.potential uv.1 uv.2) k)
      (fun _ => transformSchwartz u.scalar k)
    whiteWickBilateralReadout h q (fun r s => A X q.1 r * A Y q.2 s) i j =
      whiteTestSpectrum h X q.1 i * whiteTestSpectrum h Y q.2 j := by
  intro A
  have hY (r : Component) : whiteWickCauchyReadout h q.2 (fun s => A X q.1 r * A Y q.2 s) j =
      A X q.1 r * whiteTestSpectrum h Y q.2 j := by
    change whiteWickCauchyReadout h q.2 (A X q.1 r • A Y q.2) j = _
    rw [map_smul, whiteWickCauchyReadout_whiteTestSpectrum]
    rfl
  simp only [whiteWickBilateralReadout, hY]
  have hSwap : (fun r => A X q.1 r * whiteTestSpectrum h Y q.2 j) =
      whiteTestSpectrum h Y q.2 j • A X q.1 := by
    funext r
    exact mul_comm _ _
  rw [hSwap, map_smul, whiteWickCauchyReadout_whiteTestSpectrum]
  exact mul_comm _ _

/-- The real Fourier combination of the four pairs of masked branches. -/
def whiteWickMaskRealSample (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    (p : Plane) (z : ℂ) (q : Plane) : ℂ :=
  let X (b : Bool) := transformSchwartz (whiteWickMaskBranch χ hχ p.1 b) q.1
  let Y (b : Bool) := transformSchwartz (whiteWickMaskBranch χ hχ p.2 b) q.2
  (z.re : ℂ) * (X false * Y false - X true * Y true) -
    (z.im : ℂ) * (X false * Y true + X true * Y false)

private theorem maskRealSample_continuous (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    (p : Plane) (z : ℂ) : Continuous (whiteWickMaskRealSample χ hχ p z) := by
  have hX (b : Bool) : Continuous (fun q : Plane =>
      transformSchwartz (whiteWickMaskBranch χ hχ p.1 b) q.1) :=
    (transformSchwartz (whiteWickMaskBranch χ hχ p.1 b)).continuous.comp continuous_fst
  have hY (b : Bool) : Continuous (fun q : Plane =>
      transformSchwartz (whiteWickMaskBranch χ hχ p.2 b) q.2) :=
    (transformSchwartz (whiteWickMaskBranch χ hχ p.2 b)).continuous.comp continuous_snd
  exact (((hX false).mul (hY false)).sub ((hX true).mul (hY true))).const_mul _ |>.sub
    ((((hX false).mul (hY true)).add ((hX true).mul (hY false))).const_mul _)

/-- On the attained shell, the same masks and the same two readouts give
weighted convergence of the real samples. Symmetric potential index pairs
share the very same sample on each leg. -/
theorem whiteWickAttainedCompact_realProduct_readout (c : Constants) (cut : ShearCut)
    (u : ℝ) (hu : 0 ≤ u) {c₀ c₁ ν R : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν)
    (d e : ℕ) :
    ∀ᶠ K : ℝ in atTop, ∀ {ℓ L : ℝ},
      c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) → ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
      ∀ (g : ComponentSpace Component),
      (∀ t, MemLp (g t : Space3 → ℂ) 2 volume) →
      (∀ t, ∀ᵐ z ∂volume, R < ‖z‖ → g t z = 0) →
      ∀ (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ)),
      ∃ (s : Component → Component → ℕ → Finset Plane)
        (z : Component → Component → ℕ → Plane → ℂ),
      (∀ r t n, (s r t n : Set Plane) ⊆ Metric.closedBall (0 : Plane) 2) ∧
      let A (n : ℕ) (q : Plane) (r t : Component) :=
        let r' := whiteWickOrderedComponent r
        let t' := whiteWickOrderedComponent t
        ∑ p ∈ s r' t' n, whiteWickMaskRealSample χ hχ p (z r' t' n p) q
      let T (q : Plane) (r t : Component) := whiteWickJointReal
        (fun p => whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ p r t) q
      ∀ i j : Component,
      let E (n : ℕ) (q : Plane) := (max 1 ‖q.1‖ ^ d * max 1 ‖q.2‖ ^ e)^2 *
        ‖whiteWickBilateralReadout c.hbar q (A n q - T q) i j‖ ^ 2
      (∀ n, Integrable (E n) whiteWickPlaneVolume) ∧
        Tendsto (fun n => ∫ q, E n q ∂whiteWickPlaneVolume) atTop (𝓝 0) := by
  classical
  filter_upwards [whiteWickAttainedCompactSpectrum_hasBand c cut u hu hc₀ hc₁ hν (R := R)]
    with K hK
  intro ℓ L hLo hHi hL hL₁ g hg hgR χ hχ
  choose M hM hMS hEq using hK hLo hHi hL hL₁ g hg hgR χ hχ
  have hExists (r t : Component) :=
    whiteWickPlaneMomentum_mask_real_product_weights χ χ hχ hχ (hM r t) (hMS r t) d e
  choose s z hs hPoint hI hLim using hExists
  let A' (r t : Component) (n : ℕ) (q : Plane) :=
    ∑ p ∈ s r t n, whiteWickMaskRealSample χ hχ p (z r t n p) q
  let T' (r t : Component) (q : Plane) := whiteWickJointReal
    (fun p => whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ p r t) q
  have hAc (r t : Component) (n : ℕ) : Continuous (A' r t n) :=
    continuous_finsetSum _ fun p _ => maskRealSample_continuous χ hχ p _
  have hP (r t : Component) (q : Plane) :
      Tendsto (fun n => A' r t n q) atTop (𝓝 (T' r t q)) := by
    simpa only [A', whiteWickMaskRealSample, T', hEq r t] using hPoint r t q
  have hTm (r t : Component) : Measurable (T' r t) :=
    measurable_of_tendsto_metrizable (fun n => (hAc r t n).measurable) (tendsto_pi_nhds.mpr (hP r t))
  have hTord (r t : Component) (q : Plane) :
      T' (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) q = T' r t q := by
    simp only [T', whiteWickJointReal, compactSpectrum_ordered]
  let V (n : ℕ) (q : Plane) (r t : Component) :=
    A' (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) n q - T' r t q
  have hVi (n : ℕ) (r t : Component) :
      Integrable (fun q => whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 *
        ‖V n q r t‖ ^ 2) whiteWickPlaneVolume := by
    simpa only [V, A', whiteWickMaskRealSample, ← hTord r t, T', hEq (whiteWickOrderedComponent r) (whiteWickOrderedComponent t)]
      using hI (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) n
  have hVl (r t : Component) :
      Tendsto (fun n => ∫ q, whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 *
        ‖V n q r t‖ ^ 2 ∂whiteWickPlaneVolume) atTop (𝓝 0) := by
    simpa only [V, A', whiteWickMaskRealSample, ← hTord r t, T', hEq (whiteWickOrderedComponent r) (whiteWickOrderedComponent t)]
      using hLim (whiteWickOrderedComponent r) (whiteWickOrderedComponent t)
  refine ⟨s, z, hs, fun i j => ?_⟩
  exact whiteWickBilateralReadout_weighted_tendsto d e c.hbar V
    (fun n r t => (hAc _ _ n).measurable.sub (hTm r t)) hVi hVl i j

/-- Each coordinate test uses the original mask's support in its scalar
potential and every tensor potential component. -/
theorem whiteWickCoordinateTest_mask_support (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    (p : Space3) (b : Bool) (a : Component) :
    let u := whiteWickCoordinateTest a (whiteWickMaskBranch χ hχ p b)
    tsupport (u.scalar : Space3 → ℝ) ⊆ tsupport (χ : Space3 → ℝ) ∧
      ∀ i j, tsupport (u.potential i j : Space3 → ℝ) ⊆ tsupport (χ : Space3 → ℝ) := by
  dsimp only [whiteWickCoordinateTest]
  constructor
  · split_ifs
    · exact whiteWickMaskBranch_support χ hχ p b
    · simp [tsupport]
  · intro i j
    split_ifs
    · exact whiteWickMaskBranch_support χ hχ p b
    · simp [tsupport]

/-- Real coefficients of the cosine and sine pairs from one complex sample. -/
def whiteWickSampleCoefficient (z : ℂ) (b₁ b₂ : Bool) : ℝ :=
  if b₁ = b₂ then (if b₁ then -z.re else z.re) else -z.im

/-- Pre-Cotton Fourier spectrum of a scalar test and symmetric tensor potential. -/
def whiteWickCauchyPotentialSpectrum (u : CauchyTests) (k : Space3) : Fibre :=
  Sum.elim (fun ij : Axis × Axis => transformSchwartz (u.potential ij.1 ij.2) k)
    (fun _ => transformSchwartz u.scalar k)

/-- The arrays used by the attained convergence theorem are finite sums of
products of the real symmetric Cauchy tests, including all off-diagonal
Cartesian coordinates with their original multiplicities. -/
theorem whiteWickMaskRealSamples_testProducts (χ : Test)
    (hχ : HasCompactSupport (χ : Space3 → ℝ)) (s : Component → Component → Finset Plane)
    (z : Component → Component → Plane → ℂ) (q : Plane) (r t : Component) :
    let u (a : Component) (p : Space3) (b : Bool) :=
      whiteWickCoordinateTest a (whiteWickMaskBranch χ hχ p b)
    (∑ p ∈ s (whiteWickOrderedComponent r) (whiteWickOrderedComponent t),
      whiteWickMaskRealSample χ hχ p (z (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) p) q) =
      ∑ a : Component, ∑ b : Component, ∑ p ∈ s a b, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (whiteWickSampleCoefficient (z a b p) b₁ b₂ : ℂ) *
          (whiteWickCauchyPotentialSpectrum (u a p.1 b₁) q.1 r *
            whiteWickCauchyPotentialSpectrum (u b p.2 b₂) q.2 t) := by
  classical
  intro u
  simp only [whiteWickCauchyPotentialSpectrum, u, coordinateTest_transform]
  rw [Finset.sum_eq_single (whiteWickOrderedComponent r)]
  · rw [Finset.sum_eq_single (whiteWickOrderedComponent t)]
    · apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_bool, whiteWickSampleCoefficient, whiteWickMaskRealSample]
      simp
      ring
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    simp [ha]
  · simp

open private bilateralReadout_add from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCompactReadout

private def bilateralReadoutLinear (h : ℝ) (q : Plane) (i j : Component) :
    (Component → Fibre) →ₗ[ℂ] ℂ where
  toFun V := whiteWickBilateralReadout h q V i j
  map_add' V W := bilateralReadout_add h q V W i j
  map_smul' z V := by
    dsimp [whiteWickBilateralReadout]
    have hEq : (fun r => whiteWickCauchyReadout h q.2 (z • V r) j) =
        z • (fun r => whiteWickCauchyReadout h q.2 (V r) j) := by
      funext r
      rw [map_smul]
      rfl
    rw [hEq, map_smul]
    rfl

/-- The finite real samples become exactly the products of the physical
Cotton and white multiplication spectra after both readouts. -/
theorem whiteWickMaskRealSamples_whiteTestProducts (χ : Test)
    (hχ : HasCompactSupport (χ : Space3 → ℝ)) (s : Component → Component → Finset Plane)
    (z : Component → Component → Plane → ℂ) (h : ℝ) (q : Plane) (i j : Component) :
    let u (a : Component) (p : Space3) (b : Bool) :=
      whiteWickCoordinateTest a (whiteWickMaskBranch χ hχ p b)
    whiteWickBilateralReadout h q (fun r t =>
      ∑ p ∈ s (whiteWickOrderedComponent r) (whiteWickOrderedComponent t),
        whiteWickMaskRealSample χ hχ p (z (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) p) q)
      i j =
      ∑ a : Component, ∑ b : Component, ∑ p ∈ s a b, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (whiteWickSampleCoefficient (z a b p) b₁ b₂ : ℂ) *
          (whiteTestSpectrum h (u a p.1 b₁) q.1 i * whiteTestSpectrum h (u b p.2 b₂) q.2 j) := by
  intro u
  let F (a b : Component) (p : Plane) (b₁ b₂ : Bool) : Component → Fibre :=
    fun r t => whiteWickCauchyPotentialSpectrum (u a p.1 b₁) q.1 r *
      whiteWickCauchyPotentialSpectrum (u b p.2 b₂) q.2 t
  let A := ∑ a : Component, ∑ b : Component, ∑ p ∈ s a b, ∑ b₁ : Bool, ∑ b₂ : Bool,
    (whiteWickSampleCoefficient (z a b p) b₁ b₂ : ℂ) • F a b p b₁ b₂
  have hA (r t : Component) :
      (∑ p ∈ s (whiteWickOrderedComponent r) (whiteWickOrderedComponent t),
        whiteWickMaskRealSample χ hχ p (z (whiteWickOrderedComponent r) (whiteWickOrderedComponent t) p) q) =
      A r t := by
    simpa only [A, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      whiteWickMaskRealSamples_testProducts χ hχ s z q r t
  simp_rw [hA]
  change bilateralReadoutLinear h q i j A = _
  simp only [A, map_sum, map_smul, smul_eq_mul]
  have hF (a b : Component) (p : Plane) (b₁ b₂ : Bool) :
      bilateralReadoutLinear h q i j (F a b p b₁ b₂) =
        whiteTestSpectrum h (u a p.1 b₁) q.1 i * whiteTestSpectrum h (u b p.2 b₂) q.2 j :=
    whiteWickBilateralReadout_whiteTestProduct h q _ _ i j
  simp only [hF]

open QG.Scalar.Evaporation.TerminalCompactLabels (cottonTest_support)
open QG.Scalar.Evaporation.TerminalContractedShellMembership
  (whiteTestRow whiteTestRow_rep multiplicationTest multiplicationSpace)
open private multiplicationTest_zero rotate_multiplicationTest
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership

/-- Each sampled factor is an actual zero-shift multiplication label in
any region containing the topological support of the original mask. -/
theorem whiteWickCoordinateTest_mask_mem (c : Constants) (χ : Test)
    (hχ : HasCompactSupport (χ : Space3 → ℝ)) (p : Space3) (b : Bool) (a : Component)
    {region : Set Space3} (hregion : tsupport (χ : Space3 → ℝ) ⊆ region) :
    whiteTestRow c (whiteWickCoordinateTest a (whiteWickMaskBranch χ hχ p b)) ∈
      multiplicationSpace c region := by
  let v := whiteWickCoordinateTest a (whiteWickMaskBranch χ hχ p b)
  obtain ⟨hs, hS⟩ := whiteWickCoordinateTest_mask_support χ hχ p b a
  have ht (i j : Axis) : tsupport (v.slice.1.val i j) ⊆ region :=
    cottonTest_support (fun i j => (hS i j).trans hregion) i j
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨multiplicationTest v, ⟨by simp [multiplicationTest], ht⟩, ⟨?_, by simp [multiplicationTest]⟩,
    multiplicationTest_zero c v, ?_⟩
  · change tsupport (-(v.scalar : Space3 → ℝ)) ⊆ region
    rw [tsupport_neg]
    exact hs.trans hregion
  · apply (undo_congr (whiteTestRow_rep c v)).trans
    exact EventuallyEq.of_eq (by rw [← rotate_multiplicationTest c v, undo_rotate])

end QG.Scalar.Laboratory
