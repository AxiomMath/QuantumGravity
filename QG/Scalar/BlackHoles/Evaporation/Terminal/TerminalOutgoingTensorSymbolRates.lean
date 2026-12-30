import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarUniformMargins

/-! The literal outgoing tensor pre-Cotton symbol and its signed distance
branches. The angular amplitude retains screening, inverse Cotton and the
tensor white weight before taking its first-slot Cartesian jets. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.ScalarModel.BH (angularFiber)
open QG.Scalar.Barriers (modes)
open QG.Boson.TensorTests (screenCoordinate contDiffAt_screenCoordinate)

namespace QG.Scalar.Evaporation.TerminalOutgoingTensorSymbolRates

open TerminalActualShearIntegratedJets TerminalActualShearSymbol TerminalAngularJetBounds
open TerminalAngularSupNorm TerminalAngularTranslation TerminalCauchySymbolBounds
open TerminalContractedPhase TerminalContractedPotentials TerminalContractedShell
open TerminalContractedShellMembership TerminalCottonInverse TerminalModePotentials
open TerminalOutgoingScalarSymbolRates TerminalOuterLocalization TerminalOuterSymbolBudget
open TerminalRadialWindow (Taper)
open TerminalCompactLabels (crossColumn)

open private outgoingCutWindow outgoingCutWindow_bounds outgoingCutWindow_floor_pos
  outgoingCutWindow_closed actualContractedMode_joint_contDiffAt
  retainedAngularDensity jet_add_const jet_neg_add_const jet_conj jet_sum
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
open private scalarRotation from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private tensorPart from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open private homogeneous_sub from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCauchySymbolBounds
open private plane momentumSquare tensorCoeff from QG.Boson.TensorTests.Screen
open private directionalJet_mul_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private log_two_add_scale_ge_one from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets
open private outgoingAngularDensity outgoingAngularDensity_smoothAt outgoingAngularDensity_homogeneous
  whiteRaw_jet_le scalarAngularTerm_data scalarWhite_smoothAt scalarAngularBudget_nonneg
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarSymbolRates
open private angularRow_norm angleCut_size density_eq_extension
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOutgoingScalarUniformMargins
open private symbolCoefficient from QG.Boson.Symbol

set_option maxHeartbeats 950000

/-- Each tensor coefficient applies the TT screen and inverse Cotton to a
Cartesian coordinate vector. The reciprocal radius converts the scalar
inverse white weight used by the common shear estimate to the physical
tensor inverse white weight. -/
def tensorSurvivingCoefficient (a : Component) (i l : Axis) (k : Space3) : ℂ :=
  (‖k‖⁻¹ : ℝ) * inverseCotton k (screenCoordinate a k) (tt i l)

private theorem screenCoordinate_scale (a b : Component) (k : Space3) {r : ℝ}
    (hr : r ≠ 0) (hk : k ≠ 0) : screenCoordinate a (r • k) b = screenCoordinate a k b := by
  have hM : momentumSquare (r • k) = r ^ 2 * momentumSquare k := by
    unfold momentumSquare
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have h (x y : Axis) : plane (r • k) x y = plane k x y := by
    have hsq : momentumSquare k = ‖k‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq k).symm
    unfold plane
    simp only [PiLp.smul_apply, smul_eq_mul, hM]
    field_simp [hr, hsq, norm_ne_zero_iff.mpr hk]
  rcases a with ⟨x,y⟩ | a <;> rcases b with ⟨i,j⟩ | b
  · simp [screenCoordinate, smul_ne_zero hr hk, hk, tensorCoeff, h]
  all_goals rfl

private theorem tensorSurvivingCoefficient_smooth (a : Component) (i l : Axis) {k : Space3}
    (hk : k ≠ 0) : ContDiffAt ℝ ∞ (tensorSurvivingCoefficient a i l) k := by
  have hInv : ContDiffAt ℝ ∞ (fun k : Space3 => ((‖k‖⁻¹ : ℝ) : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((contDiffAt_norm ℝ hk).inv (norm_ne_zero_iff.mpr hk))
  have h (b d : Axis) : ContDiffAt ℝ ∞
      (fun x : Space3 => inverseCottonCoeff b x * screenCoordinate a x (tt d l)) k :=
    (inverseCottonCoeff_smooth b hk).mul (contDiffAt_screenCoordinate a (tt d l) hk)
  change ContDiffAt ℝ ∞ (fun x : Space3 =>
    (‖x‖⁻¹ : ℝ) * inverseCotton x (screenCoordinate a x) (tt i l)) k
  simp_rw [inverseCotton_tt_coeff]
  apply hInv.mul
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

theorem tensorSurvivingCoefficient_homogeneous (a : Component) (i l : Axis) :
    Homogeneous (-4) (tensorSurvivingCoefficient a i l) := by
  have hInv : Homogeneous (-1) (fun k : Space3 => ((‖k‖⁻¹ : ℝ) : ℂ)) := by
    intro r hr k _
    simp [norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, Real.rpow_neg_one,
      Complex.real_smul, mul_comm]
  have hScreen (b : Axis) : Homogeneous 0 (fun k => screenCoordinate a k (tt b l)) := by
    intro r hr k hk
    simpa only [Real.rpow_zero, one_smul] using screenCoordinate_scale a (tt b l) k hr.ne' hk
  have h (b d : Axis) : Homogeneous (-3) (fun k => inverseCottonCoeff b k * screenCoordinate a k (tt d l)) :=
    by simpa only [add_zero] using homogeneous_mul (inverseCottonCoeff_homogeneous b) (hScreen d)
  rw [show (-4 : ℝ) = -1 + (-3) by norm_num]
  change Homogeneous (-1 + (-3)) (fun k : Space3 =>
    (‖k‖⁻¹ : ℝ) * inverseCotton k (screenCoordinate a k) (tt i l))
  simp_rw [inverseCotton_tt_coeff]
  apply homogeneous_mul hInv
  fin_cases i
  · exact homogeneous_sub (h 1 2) (h 2 1)
  · exact homogeneous_sub (h 2 0) (h 0 2)
  · exact homogeneous_sub (h 0 1) (h 1 0)

private theorem inverseCotton_sum_smul {ι : Type*} (s : Finset ι) (k : Space3)
    (g : ι → ℂ) (v : ι → Fibre) :
    inverseCotton k (∑ b ∈ s, g b • v b) = ∑ b ∈ s, g b • inverseCotton k (v b) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, zero_smul] using inverseCotton_smul k 0 (0 : Fibre)
  | @insert b s hb ih => rw [Finset.sum_insert hb, inverseCotton_add, inverseCotton_smul,
      ih, Finset.sum_insert hb]

private theorem preCottonTensor_eq_scalarWeight (h : ℝ) (v : Fibre) (k : Space3) (i l : Axis) :
    inverseCotton k (fun a => inverseWhiteFactor h a k * v a) (tt i l) =
      inverseWhiteFactor h sc k * ((‖k‖⁻¹ : ℝ) * inverseCotton k v (tt i l)) := by
  simp_rw [inverseCotton_tt_coeff]
  fin_cases i <;> simp [crossColumn, tensorPart, inverseWhiteFactor, slotWeight, tt, sc,
    div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_mul] <;> ring

private theorem tensorPreCottonColumn_sum (h : ℝ) (F : SpinPair → Plane → ℂ)
    (q : Plane) (j : Component) (i l : Axis) :
    preCottonSpectrum h (column (screenFirst F) q.2 j) q.1 (tt i l) =
      ∑ a, tensorSurvivingCoefficient a i l q.1 * (inverseWhiteFactor h sc q.1 * F (a,j) q) := by
  unfold preCottonSpectrum
  rw [preCottonTensor_eq_scalarWeight]
  have hScreen : column (screenFirst F) q.2 j q.1 =
      ∑ a : Component, F (a,j) q • screenCoordinate a q.1 := by
    funext b
    simp [column, screenFirst, Finset.sum_apply, smul_eq_mul]
  rw [hScreen, inverseCotton_sum_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold tensorSurvivingCoefficient
  ring

private def commonWhiteAngular {c : Constants} (A : Shear c) (H : Harmonics) (m : ModeIndex)
    (a j : Component) (q : Plane) : ℂ :=
  conj (∑ b : Spins 3, if (b 1,b 2) = (a,j) then
    (inverseWhiteFactor c.hbar sc q.1 * A.K (translatedTriple (q.1 + q.2, q.2)) b) *
      outgoingAngularDensity H m (b 0) (-(q.1 + q.2)) else 0)

/-- The literal first surviving tensor potential before spatial
localization, with spectator `j` and output tensor entry `(i,l)`. -/
def tensorOutgoingSpectrum {c : Constants} (A : Shear c) (T : Taper) (s : Set ℝ)
    (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool) (j : Component) (i l : Axis)
    (q : Plane) : ℂ :=
  preCottonSpectrum c.hbar
    (column (screenFirst (outgoingModeRepresentative A T s H m a imaginary)) q.2 j) q.1 (tt i l)

/-- The outgoing tensor angular symbol, before the common Cartesian
taper and the two signed distance integrals. -/
def tensorOutgoingAngularSymbol {c : Constants} (A : Shear c) (H : Harmonics) (m : ModeIndex)
    (j : Component) (i l : Axis) (q : Plane) : ℂ :=
  ∑ a : Component, tensorSurvivingCoefficient a i l q.1 * commonWhiteAngular A H m a j q

/-- The same angular symbol with the literal taper at `k+p`. -/
def tensorOutgoingSymbol {c : Constants} (A : Shear c) (T : Taper) (H : Harmonics) (m : ModeIndex)
    (j : Component) (i l : Axis) (q : Plane) : ℂ :=
  tensorOutgoingAngularSymbol A H m j i l q * cartesianTaper T (q.1 + q.2)

/-- A single signed branch retains its original distance phase and
source coefficient at the translated momentum length. -/
def tensorOutgoingBranch {c : Constants} (A : Shear c) (T : Taper) (s : Set ℝ)
    (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary reflected : Bool)
    (j : Component) (i l : Axis) (q : Plane) : ℂ :=
  tensorOutgoingSymbol A T H m j i l q * distanceSpectrum s m imaginary reflected a ‖q.1 + q.2‖

private theorem commonWhiteAngular_mul_taper {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (b j : Component) (q : Plane) :
    inverseWhiteFactor c.hbar sc q.1 * contractedModeSymbol A T H m (b,j) (q.1 + q.2, q.2) =
      commonWhiteAngular A H m b j q * cartesianTaper T (q.1 + q.2) := by
  let U := inverseWhiteFactor c.hbar sc q.1
  let Y := q.1 + q.2
  let P := cartesianTaper T Y
  have hU : conj U = U := Complex.conj_ofReal (slotWeight c.hbar true q.1)
  have hP : conj P = P := by simp [P, cartesianTaper]
  have hNorm : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hFactor (d : Component) : retainedFactor T H m (-Y) d =
      outgoingAngularDensity H m d (-Y) * P := by
    simp only [P, outgoingAngularDensity, retainedAngularDensity, retainedFactor,
      cartesianTaper, norm_neg]
    field_simp [hNorm]
  change U * conj (∑ d : Spins 3, if (d 1,d 2) = (b,j) then
    A.K (translatedTriple (Y,q.2)) d * retainedFactor T H m (-Y) (d 0) else 0) =
      commonWhiteAngular A H m b j q * P
  unfold commonWhiteAngular
  rw [← hU, ← hP, ← map_mul, ← map_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : (d 1,d 2) = (b,j)
  · simp only [hd, ite_true, hFactor]
    ring
  · simp [hd]

private theorem commonWhiteAngular_factor {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool)
    (b j : Component) (q : Plane) :
    inverseWhiteFactor c.hbar sc q.1 * outgoingModeRepresentative A T s H m a imaginary (b,j) q =
      (commonWhiteAngular A H m b j q * cartesianTaper T (q.1 + q.2)) *
        (distanceSpectrum s m imaginary false a ‖q.1 + q.2‖ +
          distanceSpectrum s m imaginary true a ‖q.1 + q.2‖) := by
  rw [outgoingModeRepresentative, ← mul_assoc, commonWhiteAngular_mul_taper]

private theorem tensorOutgoingSymbol_eq_sum_contracted {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (j : Component) (i l : Axis) (q : Plane) :
    tensorOutgoingSymbol A T H m j i l q =
      ∑ b : Component, tensorSurvivingCoefficient b i l q.1 *
        (inverseWhiteFactor c.hbar sc q.1 * contractedModeSymbol A T H m (b,j) (q.1 + q.2, q.2)) := by
  simp_rw [tensorOutgoingSymbol, tensorOutgoingAngularSymbol, Finset.sum_mul,
    commonWhiteAngular_mul_taper, mul_assoc]

theorem tensorOutgoingSpectrum_eq_branches {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool)
    (j : Component) (i l : Axis) (q : Plane) :
    tensorOutgoingSpectrum A T s H m a imaginary j i l q =
      tensorOutgoingBranch A T s H m a imaginary false j i l q +
        tensorOutgoingBranch A T s H m a imaginary true j i l q := by
  unfold tensorOutgoingSpectrum
  simp_rw [tensorPreCottonColumn_sum, commonWhiteAngular_factor]
  rw [tensorOutgoingBranch, tensorOutgoingBranch, tensorOutgoingSymbol, ← mul_add,
    tensorOutgoingAngularSymbol, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tensorOutgoingBranch_eq_integral {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary reflected : Bool)
    (j : Component) (i l : Axis) (q : Plane) :
    tensorOutgoingBranch A T s H m a imaginary reflected j i l q =
      ∫ d in s, tensorOutgoingSymbol A T H m j i l q *
        (conj (signedRadialCoefficient m imaginary reflected (a d)) *
          conj (signedRadialPhase reflected ‖q.1 + q.2‖ d)) := by
  rw [tensorOutgoingBranch, distanceSpectrum, integral_const_mul]

theorem tensorOutgoingBranch_eq_modeTerm {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary reflected : Bool)
    (j : Component) (i l : Axis) (q : Plane) :
    tensorOutgoingBranch A T s H m a imaginary reflected j i l q =
      ∫ d in s, conj (signedRadialCoefficient m imaginary reflected (a d)) *
        contractedModeTerm (fun y => tensorOutgoingSymbol A T H m j i l (y.1-y.2,y.2))
          reflected d q := by
  rw [tensorOutgoingBranch_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [contractedModeTerm, add_sub_cancel_right]
  ring

private abbrev tensorRow (m : ModeIndex) (x : Angle) (b : Component) : ℂ :=
  (angularFiber modes m x.val b : ℂ)

private theorem tensorRow_mem {m : ModeIndex} {L : ℕ} (hm : m.type ≠ .scalar)
    (hd : m.degree ≤ L) : tensorRow m ∈ tensorCutSpan L :=
  Submodule.subset_span ⟨⟨m, hm, hd⟩, rfl⟩

private theorem canonicalTensorExtension_jet_le :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ (m : ModeIndex), m.type ≠ .scalar → m.degree ≤ angularCut R →
        ∀ (b : Component) (n : ℕ) (u k : Space3), ‖u‖ = 1 → ‖k‖ = 1 →
          ‖directionalJet u n (angularExtension (fun x => tensorRow m x b)) k‖ ≤
            (B n * R) * (R ^ (1 / 3 : ℝ)) ^ n := by
  obtain ⟨P, hP, hSup⟩ := canonicalCut_pointwise_le
  choose D hD hJet using angularDegree_jet_le
  refine ⟨fun n => D n * P * 4 ^ (n + 3),
    fun n => mul_nonneg (mul_nonneg (hD n) hP) (by positivity), ?_⟩
  intro R hR m hm hd b n u k hu hk
  let d := angularCut R
  have hf : tensorRow m ∈ tensorCutSpan d := tensorRow_mem hm hd
  have hNorm : solidL2Norm (packedAngular (tensorRow m)) = 1 := angularRow_norm m
  have hPt (x : Angle) : ‖tensorRow m x b‖ ≤ P * ((d : ℝ) + 3) ^ 2 := by
    simpa only [zero_add, hNorm, mul_one] using hSup (Submodule.zero_mem (scalarModeCutSpan d)) hf x b
  have hR₀ := zero_lt_one.trans_le hR
  calc
    _ ≤ D n * (P * ((d : ℝ) + 3) ^ 2) * (((d + 2 : ℕ) : ℝ) + 1) ^ (n + 1) :=
      hJet n (tensorCutSpan_angularDegree hf b) hPt u k hu hk
    _ = D n * P * ((d : ℝ) + 3) ^ (n + 3) := by
      push_cast
      rw [show (d : ℝ) + 2 + 1 = (d : ℝ) + 3 by ring, show n + 3 = 2 + (n + 1) by omega, pow_add]
      ring
    _ ≤ D n * P * (4 * R ^ (1 / 3 : ℝ)) ^ (n + 3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (angleCut_size hR) _)
        (mul_nonneg (hD n) hP)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hR₀.le, show (1 / 3 : ℝ) * (↑(n + 3) : ℝ) =
        1 + (1 / 3 : ℝ) * (n : ℝ) by push_cast; ring,
        Real.rpow_add hR₀, Real.rpow_one, Real.rpow_mul_natCast hR₀.le]
      ring

private theorem canonicalTensorDensity_jet_le :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ (m : ModeIndex), m.type ≠ .scalar → m.degree ≤ angularCut R →
        ∀ (b : Component) (n : ℕ) (u k : Space3), ‖u‖ = 1 → k ≠ 0 →
          ‖directionalJet u n (outgoingAngularDensity modes m b) k‖ ≤
            ((B n * R) * (R ^ (1 / 3 : ℝ)) ^ n) * ‖k‖ ^ (-1 - (n : ℝ)) := by
  let w (b : Component) (k : Space3) : ℂ := scalarRotation b * (‖k‖⁻¹ : ℝ)
  have hW (b : Component) (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ (w b) k :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((contDiffAt_norm ℝ hk).inv (norm_ne_zero_iff.mpr hk)))
  have hHom (b : Component) : Homogeneous (-1) (w b) := by
    intro r hr k hk
    simp [w, norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, Real.rpow_neg_one,
      Complex.real_smul, mul_comm, mul_left_comm]
  obtain ⟨D, hD, hAng⟩ := canonicalTensorExtension_jet_le
  choose C hC hWJ using fun (b : Component) (j : ℕ) => homogeneous_jet_le (-1) (hW b) (hHom b) j
  let E (n : ℕ) := ∑ b, C b n
  have hE (n : ℕ) : 0 ≤ E n := Finset.sum_nonneg fun b _ => hC b n
  refine ⟨leibnizConstant E D, leibnizConstant_nonneg hE hD, ?_⟩
  intro R hR m hm hd b n u k hu hk
  apply homogeneous_jet_le_of_sphere (fun _ => outgoingAngularDensity_smoothAt modes m b)
    (outgoingAngularDensity_homogeneous modes m b) n _ hu hk
  intro v y hv hy
  let S := R ^ (1 / 3 : ℝ)
  have hS : 1 ≤ S := Real.one_le_rpow hR (by norm_num)
  have hy₀ := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  let F := angularExtension (fun x => tensorRow m x b)
  have hF : ContDiffAt ℝ ∞ F y :=
    angularExtension_smooth (tensorCutSpan_angularDegree (tensorRow_mem hm hd) b) hy₀
  have hw (j : ℕ) : ‖directionalJet v j (w b) y‖ ≤ E j * S ^ j := by
    have hb : ‖directionalJet v j (w b) y‖ ≤ C b j := by
      simpa only [hy, Real.one_rpow, mul_one] using hWJ b j v y hv hy₀
    exact hb.trans ((Finset.single_le_sum (fun c _ => hC c j) (Finset.mem_univ b)).trans
      (le_mul_of_one_le_right (hE j) (one_le_pow₀ hS)))
  have hf (j : ℕ) : ‖directionalJet v j F y‖ ≤ (D j * R) * S ^ j :=
    hAng hR m hm hd b j v y hv hy
  rw [density_eq_extension]
  refine (directionalJet_mul_le v y n (hW b y hy₀) hF (zero_le_one.trans hS) hE hw hf).trans_eq ?_
  simp only [leibnizConstant, Finset.sum_mul, S]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem cutWindow_scale {t : ℝ} (ht : 0 < t) {k p : Space3}
    (hk : (k,p) ∈ outgoingCutWindow t) :
    1 ≤ Real.log (2 + 2 / t) ∧ t⁻¹ ≤ scalarSymbolScale t ∧ ‖k‖⁻¹ ≤ scalarSymbolScale t := by
  have hRad := (outgoingCutWindow_bounds hk).2.2
  have hQ : 1 ≤ Real.log (2 + 2 / t) := log_two_add_scale_ge_one
    ((le_div_iff₀ ht).mpr (by simpa only [one_mul] using hRad.1.trans hRad.2))
  have hl : 1 ≤ Real.sqrt (Real.log (2 + 2 / t)) :=
    (Real.le_sqrt zero_le_one (zero_le_one.trans hQ)).mpr (by simpa only [one_pow] using hQ)
  have hTwo : t⁻¹ ≤ 2 / t := by rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr ht.le]
  refine ⟨hQ, hTwo.trans (le_mul_of_one_le_right (by positivity) hl), ?_⟩
  refine (inv_anti₀ (outgoingCutWindow_floor_pos ht) (outgoingCutWindow_bounds hk).1.1).trans_eq ?_
  unfold scalarSymbolScale
  rw [inv_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

private theorem commonWhiteAngular_smoothAt {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) {k p : Space3} (hk : (k,p) ∈ outgoingCutWindow t) (a j : Component) :
    ContDiffAt ℝ ∞ (fun l => commonWhiteAngular A H m a j (l,p)) k := by
  obtain ⟨hRaw, hAng⟩ := scalarAngularTerm_data hK H m ht hk
  let f := fun (b : Spins 3) (l : Space3) => if (b 1,b 2) = (a,j) then
    (inverseWhiteFactor c.hbar sc l * A.K (translatedTriple (l+p,p)) b) *
      outgoingAngularDensity H m (b 0) (-(l+p)) else 0
  have hf (b : Spins 3) : ContDiffAt ℝ ∞ (f b) k := by
    by_cases hb : (b 1,b 2) = (a,j)
    · simpa only [f, hb, ite_true] using (hRaw b).mul (hAng b)
    · simpa only [f, hb, ite_false] using
        (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  change ContDiffAt ℝ ∞ (fun x => conj (∑ b, f b x)) k
  exact RCLike.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k
    (ContDiffAt.sum fun b _ => hf b)

theorem tensorOutgoingAngularSymbol_smoothAt {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) {k p : Space3} (hk : (k,p) ∈ outgoingCutWindow t)
    (j : Component) (i l : Axis) :
    ContDiffAt ℝ ∞ (fun x => tensorOutgoingAngularSymbol A H m j i l (x,p)) k := by
  have hk₀ := norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le
    (outgoingCutWindow_bounds hk).1.1)
  exact ContDiffAt.sum fun a _ => (tensorSurvivingCoefficient_smooth a i l hk₀).mul
    (commonWhiteAngular_smoothAt hK H m ht hk a j)

private theorem canonicalTensorCommon_jet_le {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (m : ModeIndex), m.type ≠ .scalar → m.degree ≤ angularCut R →
        ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (a j : Component) (n : ℕ),
          (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
          ‖directionalJet u n (fun l => commonWhiteAngular A modes m a j (l,p)) k‖ ≤
            B n * (R * t⁻¹ * Real.log (2 + 2 / t)) *
              (scalarSymbolScale t * R ^ (1 / 3 : ℝ)) ^ n := by
  obtain ⟨B, hB, hRaw⟩ := whiteRaw_jet_le c A.cut
  obtain ⟨D, hD, hDen⟩ := canonicalTensorDensity_jet_le
  let J n := ∑ _ : Spins 3, leibnizConstant B D n
  have hJ n : 0 ≤ J n := Finset.sum_nonneg fun _ _ => leibnizConstant_nonneg hB hD n
  refine ⟨J, hJ, ?_⟩
  intro R hR m hm hd t ht k p u a j n hk hu
  let Z := scalarSymbolScale t
  let Q := Real.log (2 + 2 / t)
  let S := R ^ (1 / 3 : ℝ)
  have hR₀ := zero_lt_one.trans_le hR
  have hS : 1 ≤ S := Real.one_le_rpow hR (by norm_num)
  have hS₀ := zero_le_one.trans hS
  have hRad := (outgoingCutWindow_bounds hk).2.2
  have hRet := neg_ne_zero.mpr (norm_pos_iff.mp (ht.trans_le hRad.1))
  obtain ⟨hQ, hInv, _⟩ := cutWindow_scale ht hk
  have hQ₀ := zero_le_one.trans hQ
  have hZ : 0 ≤ Z := (inv_nonneg.mpr ht.le).trans hInv
  have hZS : Z ≤ Z * S := le_mul_of_one_le_right hZ hS
  let Raw := fun (b : Spins 3) (l : Space3) =>
    inverseWhiteFactor c.hbar sc l * A.K (translatedTriple (l+p,p)) b
  let Ang := fun (b : Spins 3) (l : Space3) => outgoingAngularDensity modes m (b 0) (-(l+p))
  obtain ⟨hRawAt, hAngAt⟩ := scalarAngularTerm_data hK modes m ht hk
  have hLeg (i : Fin 3) : translatedTriple (k+p,p) i ≠ 0 :=
    norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hk.2 i).1)
  have hRawJ (b : Spins 3) (i : ℕ) : ‖directionalJet u i (Raw b) k‖ ≤ (B i * Q) * (Z*S) ^ i := by
    have h := hRaw ht k p u i b hRad.1 hLeg hu
    rw [← hK] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ hZS i) (mul_nonneg (hB i) hQ₀))
  have hAngJ (b : Spins 3) (i : ℕ) : ‖directionalJet u i (Ang b) k‖ ≤
      (D i * R * t⁻¹) * (Z*S) ^ i := by
    change ‖directionalJet u i (fun l => outgoingAngularDensity modes m (b 0) (-(l+p))) k‖ ≤ _
    rw [jet_neg_add_const u k p i (outgoingAngularDensity_smoothAt modes m (b 0) hRet)]
    have hb := hDen hR m hm hd (b 0) i (-u) (-(k+p)) (by simpa only [norm_neg] using hu) hRet
    rw [show -1 - (i : ℝ) = -((i + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← inv_pow, norm_neg, pow_succ] at hb
    have hr := inv_anti₀ ht hRad.1
    have hr₀ := inv_nonneg.mpr (norm_nonneg (k+p))
    refine hb.trans ?_
    calc
      _ = (D i * R * ‖k+p‖⁻¹) * (‖k+p‖⁻¹ * S) ^ i := by rw [mul_pow]; dsimp [S]; ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hr (mul_nonneg (hD i) hR₀.le))
        (pow_le_pow_left₀ (mul_nonneg hr₀ hS₀) (mul_le_mul_of_nonneg_right (hr.trans hInv) hS₀) i)
        (pow_nonneg (mul_nonneg hr₀ hS₀) _) (mul_nonneg (mul_nonneg (hD i) hR₀.le) (inv_nonneg.mpr ht.le))
  let f := fun (b : Spins 3) (l : Space3) => if (b 1,b 2) = (a,j) then Raw b l * Ang b l else 0
  have hf (b : Spins 3) : ContDiffAt ℝ ∞ (f b) k := by
    by_cases hb : (b 1,b 2) = (a,j)
    · simpa only [f, hb, ite_true] using (hRawAt b).mul (hAngAt b)
    · simpa only [f, hb, ite_false] using
        (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  have hj (b : Spins 3) : ‖directionalJet u n (f b) k‖ ≤
      leibnizConstant B D n * (R * t⁻¹ * Q) * (Z*S) ^ n := by
    by_cases hb : (b 1,b 2) = (a,j)
    · simp only [f, hb, ite_true]
      refine (directionalJet_mul_le u k n (hRawAt b) (hAngAt b) (mul_nonneg hZ hS₀)
        (fun i => mul_nonneg (hB i) hQ₀) (hRawJ b) (hAngJ b)).trans_eq ?_
      simp only [leibnizConstant, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have hz : directionalJet u n (fun _ : Space3 => (0 : ℂ)) k = 0 := by
        rw [directionalJet_eq_iteratedDeriv _ _ _ contDiffAt_const]
        cases n <;> simp
      simp only [f, hb, ite_false, hz, norm_zero]
      positivity [leibnizConstant_nonneg hB hD n]
  change ‖directionalJet u n (fun l => conj (∑ b, f b l)) k‖ ≤ _
  rw [jet_conj u k n (ContDiffAt.sum fun b _ => hf b),
    Complex.norm_conj, jet_sum Finset.univ u k n (fun b _ => hf b)]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hj b)).trans_eq
    (by simp only [J, Z, Q, S, Finset.sum_mul])

/-- Four additional fixed inverse-frequency powers come from the inverse
Cotton degree `-3` and the relative tensor white weight of degree `-1`.
The common derivative scale remains that of the translated shear and
the growing angular degree. -/
def tensorAngularBudget (B : ℕ → ℝ) (R t : ℝ) (n : ℕ) : ℝ :=
  let Z := scalarSymbolScale t
  B n * (R * t⁻¹ * Real.log (2 + 2 / t) * Z ^ 4) * (Z * R ^ (1 / 3 : ℝ)) ^ n

/-- A single order-dependent sequence, fixed by the physical constants
and shear, bounds the actual tensor angular symbol for both normalized
tensor species. The window keeps the lower radii of all three translated
legs. -/
theorem canonicalTensor_angularBudget {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (m : ModeIndex), m.type ≠ .scalar → m.degree ≤ angularCut R →
        ∀ {t : ℝ}, 0 < t → ∀ (k p u : Space3) (j : Component) (i l : Axis) (n : ℕ),
          (k,p) ∈ outgoingCutWindow t → ‖u‖ = 1 →
          ‖directionalJet u n (fun x => tensorOutgoingAngularSymbol A modes m j i l (x,p)) k‖ ≤
            tensorAngularBudget B R t n := by
  obtain ⟨B, hB, hCommon⟩ := canonicalTensorCommon_jet_le hK
  choose D hD hCoeff using fun (a : Component) (i l : Axis) (n : ℕ) =>
    homogeneous_jet_le (-4) (fun _ => tensorSurvivingCoefficient_smooth a i l)
      (tensorSurvivingCoefficient_homogeneous a i l) n
  let E n := ∑ a : Component, ∑ i : Axis, ∑ l : Axis, D a i l n
  have hE n : 0 ≤ E n := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hD a i l n
  let J n := ∑ _ : Component, leibnizConstant E B n
  have hJ n : 0 ≤ J n := Finset.sum_nonneg fun _ _ => leibnizConstant_nonneg hE hB n
  refine ⟨J, hJ, ?_⟩
  intro R hR m hm hd t ht k p u j i l n hk hu
  let Z := scalarSymbolScale t
  let M := R * t⁻¹ * Real.log (2 + 2 / t)
  let S := Z * R ^ (1 / 3 : ℝ)
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨hLog, hLow, hKInv⟩ := cutWindow_scale ht hk
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg hR₀.le (inv_nonneg.mpr ht.le)) (zero_le_one.trans hLog)
  have hZ : 0 ≤ Z := (inv_nonneg.mpr ht.le).trans hLow
  have hS₁ : Z ≤ S := le_mul_of_one_le_right hZ (Real.one_le_rpow hR (by norm_num))
  have hS : 0 ≤ S := hZ.trans hS₁
  have hk₀ := norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le
    (outgoingCutWindow_bounds hk).1.1)
  have hCoeffJ (a : Component) (b : ℕ) : ‖directionalJet u b (tensorSurvivingCoefficient a i l) k‖ ≤
      (E b * Z ^ 4) * S ^ b := by
    have hDle : D a i l b ≤ E b :=
      (Finset.single_le_sum (fun q _ => hD a i q b) (Finset.mem_univ l)).trans
        ((Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun q _ => hD a r q b)
          (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun a _ =>
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hD a i l b) (Finset.mem_univ a)))
    have hb := hCoeff a i l b u k hu hk₀
    rw [show -4 - (b : ℝ) = -((4 + b : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← inv_pow, pow_add, ← mul_assoc] at hb
    have hq := inv_nonneg.mpr (norm_nonneg k)
    exact hb.trans (mul_le_mul
      (mul_le_mul hDle (pow_le_pow_left₀ hq hKInv _) (pow_nonneg hq _) (hE b))
      (pow_le_pow_left₀ hq (hKInv.trans hS₁) _) (pow_nonneg hq _)
      (mul_nonneg (hE b) (pow_nonneg hZ _)))
  let f (a : Component) (x : Space3) := tensorSurvivingCoefficient a i l x *
    commonWhiteAngular A modes m a j (x,p)
  have hf (a : Component) : ContDiffAt ℝ ∞ (f a) k :=
    (tensorSurvivingCoefficient_smooth a i l hk₀).mul (commonWhiteAngular_smoothAt hK modes m ht hk a j)
  have hTerm (a : Component) : ‖directionalJet u n (f a) k‖ ≤
      leibnizConstant E B n * (M * Z ^ 4) * S ^ n := by
    refine (directionalJet_mul_le u k n (tensorSurvivingCoefficient_smooth a i l hk₀)
      (commonWhiteAngular_smoothAt hK modes m ht hk a j) hS
      (fun b => mul_nonneg (hE b) (pow_nonneg hZ _)) (hCoeffJ a)
      (fun b => hCommon hR m hm hd ht k p u a j b hk hu)).trans_eq ?_
    simp only [leibnizConstant, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change ‖directionalJet u n (fun x => ∑ a, f a x) k‖ ≤ _
  rw [jet_sum Finset.univ u k n (fun a _ => hf a)]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hTerm a)).trans_eq
    (by simp only [tensorAngularBudget, J, Z, M, S, Finset.sum_mul])

private theorem tensorOutgoingSymbol_mem_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t)
    (j : Component) (i l : Axis) {q : Plane} (hq : tensorOutgoingSymbol A T H m j i l q ≠ 0) :
    q ∈ outgoingCutWindow t := by
  obtain ⟨b, hb⟩ : ∃ b : Component, contractedModeSymbol A T H m (b,j) (q.1 + q.2, q.2) ≠ 0 := by
    by_contra! hz
    apply hq
    rw [tensorOutgoingSymbol_eq_sum_contracted]
    simp [hz]
  have hχ : T.χ ‖q.1 + q.2‖ ≠ 0 := fun hz => hb (by
    rw [contractedModeSymbol]
    simp only [retainedFactor, norm_neg, hz, Complex.ofReal_zero, mul_zero, zero_div,
      ite_self, Finset.sum_const_zero, map_zero])
  exact ⟨hBand (subset_tsupport _ (Function.mem_support.mpr hχ)), fun leg =>
    contractedModeSymbol_support_band A T H m (b,j) q.2 (symbolCoefficient c)
      hK ht hBand leg (subset_tsupport _ (Function.mem_support.mpr hb))⟩

theorem tensorOutgoingSymbol_support_window {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t) (j : Component) (i l : Axis) :
    tsupport (tensorOutgoingSymbol A T H m j i l) ⊆ outgoingCutWindow t :=
  closure_minimal (fun _ h => tensorOutgoingSymbol_mem_window hK T H m ht hBand j i l
    (Function.mem_support.mp h)) (outgoingCutWindow_closed t)

theorem tensorOutgoingSymbol_hasCompactSupport {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t) (j : Component) (i l : Axis) :
    HasCompactSupport (tensorOutgoingSymbol A T H m j i l) := by
  refine ((isCompact_closedBall (0 : Space3) 2).prod
    (isCompact_closedBall (0 : Space3) 2)).of_isClosed_subset isClosed_closure ?_
  intro q hq
  obtain ⟨hFirst, hSecond, _⟩ := outgoingCutWindow_bounds
    (tensorOutgoingSymbol_support_window hK T H m ht hBand j i l hq)
  exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hFirst.2,
    by simpa only [mem_closedBall, dist_zero_right] using hSecond⟩

theorem tensorOutgoingSymbol_contDiff {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) (T : Taper) (hT : ContDiff ℝ ∞ T.χ) (H : Harmonics) (m : ModeIndex)
    {t : ℝ} (ht : 0 < t) (hBand : tsupport T.χ ⊆ Ici t) (j : Component) (i l : Axis) :
    ContDiff ℝ ∞ (tensorOutgoingSymbol A T H m j i l) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ outgoingCutWindow t
  · obtain ⟨hFirst, _, hRet⟩ := outgoingCutWindow_bounds hq
    have hk₀ := norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le hFirst.1)
    have hq₀ := norm_pos_iff.mp (ht.trans_le hRet.1)
    have hLeg (b : Fin 3) : translatedTriple (q.1 + q.2, q.2) b ≠ 0 :=
      norm_pos_iff.mp ((outgoingCutWindow_floor_pos ht).trans_le (hq.2 b).1)
    have hPair : ContDiffAt ℝ ∞ (fun x : Plane => (x.1 + x.2, x.2)) q :=
      (contDiffAt_fst.add contDiffAt_snd).prodMk contDiffAt_snd
    have hCoeff (b : Component) : ContDiffAt ℝ ∞
        (fun x : Plane => tensorSurvivingCoefficient b i l x.1) q :=
      (tensorSurvivingCoefficient_smooth b i l hk₀).comp q contDiffAt_fst
    have hWhite : ContDiffAt ℝ ∞ (fun x : Plane => inverseWhiteFactor c.hbar sc x.1) q :=
      (scalarWhite_smoothAt c hk₀).comp q contDiffAt_fst
    have hMode (b : Component) : ContDiffAt ℝ ∞
        (fun x : Plane => contractedModeSymbol A T H m (b,j) (x.1 + x.2, x.2)) q :=
      ContDiffAt.comp (g := contractedModeSymbol A T H m (b,j)) q
        (actualContractedMode_joint_contDiffAt hK T hT H m (b,j) hq₀ hLeg) hPair
    rw [show tensorOutgoingSymbol A T H m j i l = (fun x =>
      ∑ b : Component, tensorSurvivingCoefficient b i l x.1 *
        (inverseWhiteFactor c.hbar sc x.1 * contractedModeSymbol A T H m (b,j) (x.1 + x.2, x.2)))
      from funext (tensorOutgoingSymbol_eq_sum_contracted A T H m j i l)]
    exact ContDiffAt.sum fun b _ => (hCoeff b).mul (hWhite.mul (hMode b))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(outgoingCutWindow_closed t).isOpen_compl.mem_nhds hq] with x hx
    exact not_ne_iff.mp fun h => hx (tensorOutgoingSymbol_mem_window hK T H m ht hBand j i l h)

private theorem tensorAngularBudget_nonneg {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) {B : ℕ → ℝ}
    (hB : ∀ n, 0 ≤ B n) (n : ℕ) : 0 ≤ tensorAngularBudget B R t n := by
  have hQ : 0 ≤ Real.log (2 + 2 / t) := Real.log_nonneg (by
    linarith [show 0 ≤ 2 / t from div_nonneg (by norm_num) ht.le])
  have hZ : 0 ≤ scalarSymbolScale t := by unfold scalarSymbolScale; positivity
  exact mul_nonneg (mul_nonneg (hB n)
    (mul_nonneg (mul_nonneg (mul_nonneg hR (inv_nonneg.mpr ht.le)) hQ) (pow_nonneg hZ _)))
    (pow_nonneg (mul_nonneg hZ (Real.rpow_nonneg hR _)) _)

/-- The angular rate feeds the same Cartesian taper jet allowance on the
literal cut. Outside the window the full directional jet is zero. -/
theorem canonicalTensor_taperedJetBudget {c : Constants} {A : Shear c}
    (hK : A.K = actualSymbol c A.cut) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (m : ModeIndex), m.type ≠ .scalar → m.degree ≤ angularCut R →
        ∀ (T : Taper), ContDiff ℝ ∞ T.χ → ∀ {t : ℝ}, 0 < t → tsupport T.χ ⊆ Ici t →
          ∀ (P : ℕ → ℝ), ScalarTaperJetBudget T t P →
            ∀ (k p u : Space3) (j : Component) (i l : Axis) (n : ℕ), ‖u‖ = 1 →
              ‖directionalJet u n (fun x => tensorOutgoingSymbol A T modes m j i l (x,p)) k‖ ≤
                leibnizConstant (tensorAngularBudget B R t) P n := by
  obtain ⟨B, hB, hAng⟩ := canonicalTensor_angularBudget hK
  refine ⟨B, hB, ?_⟩
  intro R hR m hm hd T hT t ht hBand P hP k p u j i l n hu
  have hA (n : ℕ) := tensorAngularBudget_nonneg (zero_le_one.trans hR) ht hB n
  by_cases hk : (k,p) ∈ outgoingCutWindow t
  · have hRad := (outgoingCutWindow_bounds hk).2.2
    have hRet := norm_pos_iff.mp (ht.trans_le hRad.1)
    let G := cartesianTaper T
    have hG : ContDiffAt ℝ ∞ G (k+p) :=
      ((Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp (k+p) (contDiffAt_norm ℝ hRet)).div_const _
    have hGT : ContDiffAt ℝ ∞ (fun x : Space3 => G (x+p)) k :=
      hG.comp k (contDiffAt_id.add (contDiffAt_const (c := p)))
    have hGJ (b : ℕ) : ‖directionalJet u b (fun x => G (x+p)) k‖ ≤ P b := by
      rw [jet_add_const u k p b hG]
      exact hP.2 (k+p) u b hRad hu
    change ‖directionalJet u n (fun x =>
      tensorOutgoingAngularSymbol A modes m j i l (x,p) * G (x+p)) k‖ ≤ _
    simpa only [one_pow, mul_one] using directionalJet_mul_le u k n
      (tensorOutgoingAngularSymbol_smoothAt hK modes m ht hk j i l) hGT zero_le_one hA
      (fun b => by simpa only [one_pow, mul_one] using hAng hR m hm hd ht k p u j i l b hk hu)
      (fun b => by simpa only [one_pow, mul_one] using hGJ b)
  · have hClosed : IsClosed ((fun x : Space3 => (x,p)) ⁻¹' outgoingCutWindow t) :=
      (outgoingCutWindow_closed t).preimage (continuous_id.prodMk continuous_const)
    have hSupp : tsupport (fun x => tensorOutgoingSymbol A T modes m j i l (x,p)) ⊆
        (fun x : Space3 => (x,p)) ⁻¹' outgoingCutWindow t :=
      closure_minimal (fun _ h =>
        tensorOutgoingSymbol_mem_window hK T modes m ht hBand j i l (Function.mem_support.mp h))
        hClosed
    have hz : directionalJet u n (fun x => tensorOutgoingSymbol A T modes m j i l (x,p)) k = 0 :=
      Function.notMem_support.mp
        (fun h => hk (hSupp (directionalJet_support u n _ (subset_tsupport _ h))))
    simpa only [hz, norm_zero] using leibnizConstant_nonneg hA hP.1 n

end QG.Scalar.Evaporation.TerminalOutgoingTensorSymbolRates
