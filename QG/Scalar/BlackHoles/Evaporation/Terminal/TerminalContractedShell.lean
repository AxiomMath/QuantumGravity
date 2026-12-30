import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedKernel
import QG.Geometry.Constraints.SignMultiplier
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization

/-! The Cartesian first contraction of the installed white shear, and its spatial tail. -/

noncomputable section

set_option maxHeartbeats 650000

open Filter MeasureTheory InnerProductSpace
open scoped Classical ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Topology

open private SpinPlane spinTensor spinTensor_inner tensor tensor_mem
  firstLeg_mem_bound spinTriple_inner_of_firstLeg from QG.Boson.PlaneSquare

namespace QG.Scalar.Evaporation.TerminalContractedShell

open QG.ScalarModel QG.Boson QG.Recognition
open TerminalMarkedProjection TerminalMarkedKernel

abbrev Plane := Space3 × Space3
abbrev SpinPair := Component × Component
abbrev CartesianKernel := PiLp 2 (fun _ : SpinPair => Lp ℂ 2 (volume : Measure Plane))

private theorem cartesian_inner_real (F G : CartesianKernel) :
    ⟪F, G⟫_ℝ = (⟪F, G⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change (∑ i, ⟪F i, G i⟫_ℝ) = Complex.reCLM (∑ i, ⟪F i, G i⟫_ℂ)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪F i, G i⟫_ℝ = (⟪F i, G i⟫_ℂ).re
  rw [L2.inner_def, L2.inner_def]
  change (∫ q, ⟪F i q, G i q⟫_ℝ) = RCLike.re (∫ q, ⟪F i q, G i q⟫_ℂ)
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) (F i) (G i))

/-- Cartesian product of two real white-frame rows. -/
def spinProduct (y z : realFrameSpace) : CartesianKernel :=
  spinTensor (frameRep y) (frameRep z)

private theorem spinProduct_inner (y z y' z' : realFrameSpace) :
    ⟪spinProduct y z, spinProduct y' z'⟫_ℂ =
      (⟪y, y'⟫_ℝ : ℂ) * (⟪z, z'⟫_ℝ : ℂ) := by
  rw [spinProduct, spinProduct, spinTensor_inner (frameRep_real y).1 (frameRep_real z).1
    (frameRep_real y').1 (frameRep_real z').1, realFrame_pair_rep, realFrame_pair_rep]

private theorem spinProduct_orthonormal (b : WhiteBasis) :
    Orthonormal ℝ (fun i : ℕ × ℕ => spinProduct (b i.1) (b i.2)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [cartesian_inner_real, spinProduct_inner, ← Complex.ofReal_mul, Complex.ofReal_re,
    orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp b.orthonormal]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

/-- Embed the physical ordered pair space into the Cartesian ambient pair space. -/
def cartesianEmbedding (b : WhiteBasis) : Tensor2 realFrameSpace →ₗᵢ[ℝ] CartesianKernel :=
  (spinProduct_orthonormal b).orthogonalFamily.linearIsometry.comp (productHilbertBasis b).repr.toLinearIsometry

theorem cartesianEmbedding_basis (b : WhiteBasis) (i : ℕ × ℕ) :
    cartesianEmbedding b (pure2 (b i.1) (b i.2)) = spinProduct (b i.1) (b i.2) := by
  calc
    _ = cartesianEmbedding b (productHilbertBasis b i) :=
      congrArg (fun v : Tensor2 realFrameSpace => cartesianEmbedding b v)
        (productHilbertBasis_apply b i).symm
    _ = _ := by
      change (spinProduct_orthonormal b).orthogonalFamily.linearIsometry
        ((productHilbertBasis b).repr (productHilbertBasis b i)) = _
      rw [HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single,
        LinearIsometry.toSpanSingleton_apply, one_smul]

/-- Restrict a Cartesian pair kernel to the physical real white pair space. -/
def physicalKernel (b : WhiteBasis) : CartesianKernel →L[ℝ] Tensor2 realFrameSpace :=
  (cartesianEmbedding b).toContinuousLinearMap.adjoint

theorem physicalKernel_norm_le (b : WhiteBasis) (T : CartesianKernel) :
    ‖physicalKernel b T‖ ≤ ‖T‖ := by
  let U : Tensor2 realFrameSpace := physicalKernel b T
  have h : ‖U‖ ^ 2 ≤ ‖T‖ * ‖U‖ := calc
    _ = ⟪U, U⟫_ℝ := (real_inner_self_eq_norm_sq U).symm
    _ = ⟪T, cartesianEmbedding b U⟫_ℝ :=
      (cartesianEmbedding b).toContinuousLinearMap.adjoint_inner_left U T
    _ ≤ ‖T‖ * ‖cartesianEmbedding b U‖ :=
      real_inner_le_norm T (cartesianEmbedding b U)
    _ = _ := congrArg (fun r : ℝ => ‖T‖ * r) ((cartesianEmbedding b).norm_map U)
  change ‖U‖ ≤ ‖T‖
  exact le_of_not_gt fun hlt => (not_lt_of_ge h) (by
    simpa only [pow_two] using mul_lt_mul_of_pos_right hlt ((norm_nonneg T).trans_lt hlt))

/-- The momentum representative, with the two uncontracted momenta in Cartesian order.
Complex conjugation puts the contraction in the first argument of the Hilbert pairing. -/
def contractedMomentum {c : Constants} (A : Shear c) (x : realFrameSpace)
    (i : SpinPair) (q : Plane) : ℂ :=
  conj (∑ a : Spins 3, if (a 1, a 2) = i then
    firstLeg (a 0) (fun k => A.K k a) (frameRep x) q else 0)

private theorem spinLeg_memLp {c : Constants} (A : Shear c) (x : realFrameSpace)
    (a : Spins 3) :
    MemLp (firstLeg (a 0) (fun k => A.K k a) (frameRep x)) 2 volume :=
  (firstLeg_mem_bound (a 0) (A.measurable a) ((shellMajorant_mem A.cut.first).const_mul A.C)
    (fun k => A.bound k a 1) (frameRep_real x).1).1

theorem contractedMomentum_memLp {c : Constants} (A : Shear c) (x : realFrameSpace)
    (i : SpinPair) : MemLp (contractedMomentum A x i) 2 volume := by
  have h := memLp_finsetSum Finset.univ fun a (_ : a ∈ (Finset.univ : Finset (Spins 3))) =>
    show MemLp (fun q : Plane => if (a 1, a 2) = i then
      firstLeg (a 0) (fun k => A.K k a) (frameRep x) q else 0) 2 volume by
      split_ifs
      · exact spinLeg_memLp A x a
      · exact MemLp.zero
  exact h.star

def packKernel (F : SpinPair → Plane → ℂ) : CartesianKernel :=
  WithLp.toLp 2 fun i => sqRep volume (F i)

theorem packKernel_norm_sq {F : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 volume) :
    ‖packKernel F‖ ^ 2 = ∑ i, ∫ q, ‖F i q‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.inner_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪sqRep volume (F i), sqRep volume (F i)⟫_ℂ).re = _
  calc
    _ = ‖sqRep volume (F i)‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    _ = _ := sqNorm (hF i)

private theorem contractedMomentum_pair {c : Constants} (A : Shear c)
    (x y z : realFrameSpace) :
    ⟪packKernel (contractedMomentum A x), spinProduct y z⟫_ℝ = A.A x y z := by
  rw [cartesian_inner_real, PiLp.inner_apply, A.eval]
  apply congrArg Complex.re
  let G (i : SpinPair) := tensor (fun k => frameRep y k i.1) (fun p => frameRep z p i.2)
  have hG (i : SpinPair) : MemLp (G i) 2 volume :=
    tensor_mem ((frameRep_real y).1.1 i.1) ((frameRep_real z).1.1 i.2)
  have hterm (a : Spins 3) (i : SpinPair) :
      Integrable (fun q => (if (a 1, a 2) = i then
        firstLeg (a 0) (fun k => A.K k a) (frameRep x) q else 0) * G i q) := by
    by_cases h : (a 1, a 2) = i
    · simpa only [ite_eq_left h] using (show Integrable (fun q => firstLeg (a 0) (fun k => A.K k a) (frameRep x) q * G i q) from
        (spinLeg_memLp A x a).integrable_mul (hG i))
    · simp [h]
  have he (i : SpinPair) :
      ⟪packKernel (contractedMomentum A x) i, spinProduct y z i⟫_ℂ =
        ∑ a : Spins 3, ∫ q, (if (a 1, a 2) = i then
          firstLeg (a 0) (fun k => A.K k a) (frameRep x) q else 0) * G i q := by
    change ⟪sqRep volume (contractedMomentum A x i), sqRep volume (G i)⟫_ℂ = _
    rw [sqInner (contractedMomentum_memLp A x i) (hG i), ← integral_finsetSum _ (fun a _ => hterm a i)]
    apply integral_congr_ae
    exact ae_of_all _ (fun q => by simp only [contractedMomentum, starRingEnd_self_apply, Finset.sum_mul])
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (a 1, a 2)]
  · have h := spinTriple_inner_of_firstLeg (a 0) (a 1) (a 2) (spinLeg_memLp A x a)
      (frameRep_real y).1 (frameRep_real z).1
    rw [sqInner (spinLeg_memLp A x a).star (hG (a 1, a 2))] at h
    simpa only [Pi.star_apply, Complex.star_def, starRingEnd_self_apply, G, ite_true] using h.symm
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The Cartesian momentum formula restricts to the exact contracted shear. -/
theorem physicalKernel_contractedMomentum {c : Constants} (A : Shear c) (b : WhiteBasis)
    (x : realFrameSpace) :
    physicalKernel b (packKernel (contractedMomentum A x)) = shearKernel A b x := by
  apply shearKernel_unique A b x
  apply pairing_eq_of_basis b _ (A.A x)
  intro i j
  let T := packKernel (contractedMomentum A x)
  calc
    _ = ⟪T, cartesianEmbedding b (pure2 (b i) (b j))⟫_ℝ :=
      (cartesianEmbedding b).toContinuousLinearMap.adjoint_inner_left _ T
    _ = ⟪T, spinProduct (b i) (b j)⟫_ℝ :=
      congrArg (fun K : CartesianKernel => ⟪T, K⟫_ℝ) (cartesianEmbedding_basis b (i, j))
    _ = _ := contractedMomentum_pair A x (b i) (b j)


private def angularUnit : ℝ := 2 * Real.pi

private theorem angularUnit_pos : 0 < angularUnit := by
  unfold angularUnit
  positivity

private def angularFactor : ℝ := angularUnit ^ (-3 / 2 : ℝ)

private theorem angularFactor_sq : angularFactor ^ 2 * angularUnit ^ 3 = 1 := by
  unfold angularFactor
  rw [← Real.rpow_mul_natCast angularUnit_pos.le,
    show (-3 / 2 : ℝ) * ↑(2 : ℕ) = -↑(3 : ℕ) by norm_num,
    Real.rpow_neg angularUnit_pos.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ angularUnit_pos.ne')]

/-- Transform the first surviving momentum with the normalization. The second surviving
momentum remains a parameter. -/
def partialPosition (F : Plane → ℂ) (q : Plane) : ℂ :=
  angularFactor • (𝓕⁻ (fun k => F (k, q.2))) (angularUnit⁻¹ • q.1)

theorem partialPosition_integral (F : Plane → ℂ) (x p : Space3) :
    partialPosition F (x, p) = ((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) •
      ∫ k, Complex.exp (↑⟪k, x⟫_ℝ * Complex.I) * F (k, p) := by
  unfold partialPosition
  rw [Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only
    rw [real_inner_smul_right, show 2 * Real.pi = angularUnit from rfl,
      ← mul_assoc, mul_inv_cancel₀ angularUnit_pos.ne', one_mul, smul_eq_mul]

theorem partialPosition_measurable {F : Plane → ℂ} (hF : Measurable F) :
    Measurable (partialPosition F) := by
  have hphase : Continuous (fun q : Plane × Space3 =>
      Complex.exp (↑⟪q.2, q.1.1⟫_ℝ * Complex.I)) := by fun_prop
  have h : Measurable (fun q : Plane × Space3 =>
      Complex.exp (↑⟪q.2, q.1.1⟫_ℝ * Complex.I) * F (q.2, q.1.2)) :=
    hphase.measurable.mul (hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hm := (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space3))).measurable
  rw [show partialPosition F = angularFactor • (fun q =>
    ∫ k, Complex.exp (↑⟪k, q.1⟫_ℝ * Complex.I) * F (k, q.2)) from
      funext fun q => partialPosition_integral F q.1 q.2]
  exact hm.const_smul angularFactor

/-- The oscillation on the contracted leg uses the actual physical length
`‖k+p‖`. Translating the first momentum turns it into a standard radial
phase and introduces only a unit-modulus spatial factor. -/
theorem partialPosition_shiftedPhase (B : Plane → ℂ) (d : ℝ) (x p : Space3) :
    partialPosition
        (fun q => Complex.exp ((↑(-d * ‖q.1 + q.2‖) : ℂ) * Complex.I) *
          B (q.1 + q.2, q.2)) (x, p) =
      Complex.exp ((↑(-⟪p, x⟫_ℝ) : ℂ) * Complex.I) *
        (angularFactor • ∫ k, Complex.exp ((↑(⟪k, x⟫_ℝ - d * ‖k‖) : ℂ) * Complex.I) * B (k, p)) := by
  rw [partialPosition_integral]
  change (angularFactor : ℂ) * (∫ k,
    Complex.exp (↑⟪k, x⟫_ℝ * Complex.I) *
      (Complex.exp (↑(-d * ‖k + p‖) * Complex.I) * B (k + p, p))) =
      Complex.exp (↑(-⟪p, x⟫_ℝ) * Complex.I) *
        ((angularFactor : ℂ) *
          ∫ k, Complex.exp (↑(⟪k, x⟫_ℝ - d * ‖k‖) * Complex.I) * B (k, p))
  rw [mul_left_comm (Complex.exp _) (angularFactor : ℂ)]
  apply congrArg (fun z : ℂ => (angularFactor : ℂ) * z)
  rw [← integral_const_mul]
  let f (k : Space3) :=
    Complex.exp ((↑⟪k, x⟫_ℝ : ℂ) * Complex.I) *
      (Complex.exp ((↑(-d * ‖k + p‖) : ℂ) * Complex.I) * B (k + p, p))
  change (∫ k, f k) = _
  rw [← integral_sub_right_eq_self f p]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only [f]
    rw [sub_add_cancel, inner_sub_left, ← mul_assoc, ← mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- One translated phase term uses the maintained exterior estimate at the
specified derivative order. The symbol in this bound already includes the
ratio cut, white factors and the angular derivatives of the contracted row. -/
theorem partialPosition_phase_outer_sq_at_order
    (B : Plane → ℂ) (p : Space3)
    (hS : ContDiff ℝ ∞ (fun k => B (k, p)))
    (hcompact : HasCompactSupport (fun k => B (k, p)))
    (hzero : (0 : Space3) ∉ tsupport (fun k => B (k, p))) {j : ℕ} (hj : 2 ≤ j)
    {C R d K D rate : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hd : d ∈ TerminalRadialPacketTail.detectorInterval C R)
    (hbudget : ∀ x ∈ TerminalOuterLocalization.outerRegion C R,
      (∫ k, ‖TerminalOuterLocalization.transportedSymbol
        (TerminalOuterLocalization.direction x) (d / ‖x‖) (fun k => B (k, p)) j k‖) ≤
        D * R ^ (K + rate * (j : ℝ))) :
    let F : Plane → ℂ := fun q =>
      Complex.exp ((↑(-d * ‖q.1 + q.2‖) : ℂ) * Complex.I) * B (q.1 + q.2, q.2)
    IntegrableOn (fun x => ‖partialPosition F (x, p)‖ ^ 2)
        (TerminalOuterLocalization.outerRegion C R) ∧
      (∫ x in TerminalOuterLocalization.outerRegion C R, ‖partialPosition F (x, p)‖ ^ 2) ≤
        (((2 * Real.pi) ^ (-3 / 2 : ℝ) * D) ^ 2 *
          (4 * Real.pi * ((C + 2) ^ (3 - 2 * (j : ℝ)) / (2 * (j : ℝ) - 3)))) *
        R ^ (2 * K + 9 - (6 - 2 * rate) * (j : ℝ)) := by
  dsimp only
  have he (x : Space3) :
      ‖partialPosition
          (fun q => Complex.exp ((↑(-d * ‖q.1 + q.2‖) : ℂ) * Complex.I) *
            B (q.1 + q.2, q.2)) (x, p)‖ =
        ‖TerminalOuterLocalization.positionWave (fun k => B (k, p)) d x‖ := by
    rw [partialPosition_shiftedPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    congr 1
    rw [TerminalOuterLocalization.positionWave, Complex.real_smul]
    apply congrArg (fun z : ℂ => (angularFactor : ℂ) * z)
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      change Complex.exp ((↑(⟪k, x⟫_ℝ - d * ‖k‖) : ℂ) * Complex.I) * B (k, p) =
        cis (TerminalOuterLocalization.cartesianPhase x d k) * B (k, p)
      simp only [TerminalOuterLocalization.cartesianPhase, cis, real_inner_comm x k, mul_comm Complex.I]
  simp_rw [he]
  exact TerminalOuterLocalization.positionWave_outer_sq_at_order_of_rate
    hS hcompact hzero hj hC hR hd hbudget

private theorem positionSlice_mem_and_sq {f : Space3 → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) :
    let w := fun x : Space3 => angularFactor • (𝓕⁻ f) (angularUnit⁻¹ • x)
    MemLp w 2 volume ∧ (∫ x, ‖w x‖ ^ 2) = ∫ k, ‖f k‖ ^ 2 := by
  let z := (Lp.fourierTransformₗᵢ Space3 ℂ).symm (h₂.toLp f)
  let w := fun x : Space3 => angularFactor • (𝓕⁻ f) (angularUnit⁻¹ • x)
  change MemLp w 2 volume ∧ (∫ x, ‖w x‖ ^ 2) = _
  have hq : Measure.QuasiMeasurePreserving (fun x : Space3 => angularUnit⁻¹ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero angularUnit_pos.ne')
  have he : w =ᵐ[volume] fun x => angularFactor • z (angularUnit⁻¹ • x) :=
    (hq.ae (QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂)).mono fun _ h => congrArg (angularFactor • ·) h
  have hz := sqInt (Lp.memLp z)
  have hw : MemLp w 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x : Space3 => angularFactor • z (angularUnit⁻¹ • x)) volume :=
      ((Lp.memLp z).aestronglyMeasurable.comp_quasiMeasurePreserving hq).const_smul angularFactor
    refine MemLp.ae_eq he.symm ?_
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      (hz.comp_smul (inv_ne_zero angularUnit_pos.ne')).const_mul (angularFactor ^ 2)
  refine ⟨hw, ?_⟩
  rw [integral_congr_ae (he.mono fun _ h => congrArg (fun y : ℂ => ‖y‖ ^ 2) h)]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖z x‖ ^ 2) angularUnit_pos.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc, angularFactor_sq, one_mul]
  have hnorm : (∫ x, ‖z x‖ ^ 2) = ‖z‖ ^ 2 := by
    rw [← sqNorm (Lp.memLp z), sqRepEq (Lp.memLp z), Lp.toLp_coeFn]
  rw [hnorm, show ‖z‖ = ‖h₂.toLp f‖ from (Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map _,
    ← sqRepEq h₂, sqNorm h₂]

/-- Partial Plancherel for Lebesgue measure in both variables.
The per-slice L¹ hypothesis justifies the pointwise integral representative. -/
theorem partialPosition_mem_and_sq {F : Plane → ℂ} (hm : Measurable F)
    (hF : MemLp F 2 volume) (h₁ : ∀ᵐ p ∂volume, Integrable (fun k => F (k, p))) :
    MemLp (partialPosition F) 2 volume ∧
      (∫ q, ‖partialPosition F q‖ ^ 2) = ∫ q, ‖F q‖ ^ 2 := by
  have hPair := (integrable_prod_iff' (sqInt hF).aestronglyMeasurable).mp (sqInt hF)
  have hs : ∀ᵐ p ∂volume, Integrable (fun x => ‖partialPosition F (x, p)‖ ^ 2) ∧
      (∫ x, ‖partialPosition F (x, p)‖ ^ 2) = ∫ k, ‖F (k, p)‖ ^ 2 := by
    filter_upwards [hPair.1, h₁] with p hp hp₁
    have hp₂ := (memLp_two_iff_integrable_sq_norm
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hp
    obtain ⟨hW, he⟩ := positionSlice_mem_and_sq hp₁ hp₂
    exact ⟨sqInt hW, he⟩
  have hmeas : AEStronglyMeasurable (partialPosition F) volume :=
    (partialPosition_measurable hm).aestronglyMeasurable
  have hWint : Integrable (fun q => ‖partialPosition F q‖ ^ 2) := by
    refine (integrable_prod_iff' (f := fun q => ‖partialPosition F q‖ ^ 2)
      (hmeas.norm.pow 2)).mpr ?_
    exact
    ⟨hs.mono fun _ h => h.1, by
      have houter : Integrable (fun p => ∫ k, ‖F (k, p)‖ ^ 2) := by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPair.2
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
        houter.congr (hs.mono fun _ h => h.2.symm)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hWint, ?_⟩
  exact (integral_prod_symm _ hWint).trans
    ((integral_congr_ae (hs.mono fun _ h => h.2)).trans (integral_prod_symm _ (sqInt hF)).symm)

private theorem spinLeg_measurable {c : Constants} (A : Shear c) (x : realFrameSpace)
    (a : Spins 3) : Measurable (firstLeg (a 0) (fun k => A.K k a) (frameRep x)) := by
  have hPlane : Measurable (fun q : Plane => planeTriple (-q.1 - q.2, q.1)) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst.neg.sub measurable_snd
    · exact measurable_fst
    · exact (measurable_fst.neg.sub measurable_snd).neg.sub measurable_fst
  have hx : Measurable (fun k : Space3 => frameRep x k (a 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) (a 0)).measurable.comp
      (Lp.stronglyMeasurable (x : RealFrameAmbient)).measurable
  exact (A.measurable a |>.comp hPlane).mul (hx.comp (measurable_fst.neg.sub measurable_snd))

theorem contractedMomentum_measurable {c : Constants} (A : Shear c) (x : realFrameSpace)
    (i : SpinPair) : Measurable (contractedMomentum A x i) := by
  have hSum := Finset.measurable_sum (s := (Finset.univ : Finset (Spins 3)))
    (f := fun a q => if (a 1, a 2) = i then
      firstLeg (a 0) (fun k => A.K k a) (frameRep x) q else 0) fun a _ => by
      by_cases ha : (a 1, a 2) = i
      · simpa only [ite_eq_left ha] using spinLeg_measurable A x a
      · simp [ha]
  exact Complex.continuous_conj.measurable.comp hSum

private theorem spinLeg_fiber_integrable {c : Constants} (A : Shear c) (x : realFrameSpace)
    (a : Spins 3) (p : Space3) :
    Integrable (fun k => firstLeg (a 0) (fun q => A.K q a) (frameRep x) (k, p)) := by
  let M (k : Space3) := A.C * shellMajorant A.cut.first k
  let X (k : Space3) := ‖frameRep x (-k - p) (a 0)‖
  have hshift : MeasurePreserving (fun k : Space3 => -k - p) volume volume := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right (volume : Measure Space3) (-p)).comp
      (Measure.measurePreserving_neg (volume : Measure Space3))
  have hM : MemLp M 2 volume := (shellMajorant_mem A.cut.first).const_mul A.C
  have hX : MemLp X 2 volume := ((frameRep_real x).1.1 (a 0)).norm.comp_measurePreserving hshift
  refine (hM.integrable_mul hX).mono'
    ((spinLeg_measurable A x a).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [firstLeg, norm_mul]
  exact mul_le_mul_of_nonneg_right (A.bound (planeTriple (-k - p, k)) a 1) (norm_nonneg _)

theorem contractedMomentum_fiber_integrable {c : Constants} (A : Shear c)
    (x : realFrameSpace) (i : SpinPair) (p : Space3) :
    Integrable (fun k => contractedMomentum A x i (k, p)) := by
  have h : Integrable (fun k : Space3 => ∑ a : Spins 3, if (a 1, a 2) = i then
      firstLeg (a 0) (fun q => A.K q a) (frameRep x) (k, p) else 0) := by
    refine integrable_finsetSum _ fun a _ => ?_
    by_cases ha : (a 1, a 2) = i
    · simpa only [ite_eq_left ha] using spinLeg_fiber_integrable A x a p
    · simp [ha]
  exact RCLike.conjCLE.toContinuousLinearMap.integrable_comp h

/-- The physical contracted position kernel is defined by an integrable
Cartesian integral on each fixed spectator momentum. -/
def contractedPosition {c : Constants} (A : Shear c) (x : realFrameSpace)
    (i : SpinPair) : Plane → ℂ :=
  partialPosition (contractedMomentum A x i)

theorem contractedPosition_mem_and_sq {c : Constants} (A : Shear c)
    (x : realFrameSpace) (i : SpinPair) :
    MemLp (contractedPosition A x i) 2 volume ∧
      (∫ q, ‖contractedPosition A x i q‖ ^ 2) = ∫ q, ‖contractedMomentum A x i q‖ ^ 2 :=
  partialPosition_mem_and_sq (contractedMomentum_measurable A x i)
    (contractedMomentum_memLp A x i) (ae_of_all _ (contractedMomentum_fiber_integrable A x i))

private theorem packKernel_sub {F G : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 volume) (hG : ∀ i, MemLp (G i) 2 volume) :
    packKernel (fun i => F i - G i) = packKernel F - packKernel G := by
  apply PiLp.ext
  intro i
  exact sqSub (hF i) (hG i)

/-- A Cartesian comparison with a verified position kernel gives the exact
mixed-position square integral as an upper bound on the physical tensor error. -/
theorem contractedShell_tail_transfer {c : Constants} (A : Shear c) (b : WhiteBasis)
    (x : realFrameSpace) (G W : SpinPair → Plane → ℂ)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hMeas : ∀ i, Measurable (contractedMomentum A x i - G i))
    (hL1 : ∀ i, ∀ᵐ p ∂volume, Integrable (fun k => contractedMomentum A x i (k, p) - G i (k, p)))
    (hTail : ∀ i, partialPosition (contractedMomentum A x i - G i) =ᵐ[volume] W i) :
    ‖shearKernel A b x - physicalKernel b (packKernel G)‖ ^ 2 ≤
      ∑ i, ∫ q, ‖W i q‖ ^ 2 := by
  let F := contractedMomentum A x
  have hDifference :
      shearKernel A b x - physicalKernel b (packKernel G) =
        physicalKernel b (packKernel (fun i => F i - G i)) :=
    calc
      _ = physicalKernel b (packKernel F) - physicalKernel b (packKernel G) :=
        congrArg (fun U : Tensor2 realFrameSpace => U - physicalKernel b (packKernel G))
          (physicalKernel_contractedMomentum A b x).symm
      _ = _ := ((physicalKernel b).map_sub (packKernel F) (packKernel G)).symm.trans
        (congrArg (fun M : CartesianKernel => physicalKernel b M)
          (packKernel_sub (contractedMomentum_memLp A x) hG).symm)
  rw [hDifference]
  refine (pow_le_pow_left₀ (norm_nonneg _) (physicalKernel_norm_le b _) 2).trans_eq ?_
  rw [packKernel_norm_sq fun i => (contractedMomentum_memLp A x i).sub (hG i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (partialPosition_mem_and_sq (hMeas i)
    ((contractedMomentum_memLp A x i).sub (hG i)) (hL1 i)).2]
  exact integral_congr_ae ((hTail i).mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)


/-- An omitted Cartesian position tail supported on a finite-volume spectator
set inherits its per-spectator estimate with exactly that volume cost. -/
theorem spectator_tail_volume {W : Plane → ℂ} (hW : MemLp W 2 volume)
    {S : Set Space3} (hS : MeasurableSet S) (hfinite : volume S < ⊤) {M : ℝ}
    (hbudget : ∀ᵐ p ∂volume, (∫ x, ‖W (x, p)‖ ^ 2) ≤ S.indicator (fun _ => M) p) :
    (∫ q, ‖W q‖ ^ 2) ≤ M * volume.real S := by
  have hI := sqInt hW
  refine (le_of_eq (integral_prod_symm _ hI)).trans ?_
  have hi : Integrable (S.indicator (fun _ : Space3 => M)) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfinite.ne)
  have ho : Integrable (fun p : Space3 => ∫ x, ‖W (x, p)‖ ^ 2) := hI.integral_prod_right
  refine (integral_mono_ae ho hi hbudget).trans_eq ?_
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- A Cartesian comparison bounds the first-slot physical shell error once
the reconstructed comparison lies in that slot's shell. Use the complement
of the first-slot shell projection for `L`. The tail budget is supplied
after verifying the ratio-cut model and the real white and TT conditions. -/
theorem contractedShell_firstSlot_le {c : Constants} (A : Shear c) (b : WhiteBasis)
    (x : realFrameSpace) (L : Tensor2 realFrameSpace →L[ℝ] Tensor2 realFrameSpace)
    (hL : ∀ U, ‖L U‖ ≤ ‖U‖) (G W : SpinPair → Plane → ℂ)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hMeas : ∀ i, Measurable (contractedMomentum A x i - G i))
    (hL1 : ∀ i, ∀ᵐ p ∂volume, Integrable (fun k => contractedMomentum A x i (k, p) - G i (k, p)))
    (hTail : ∀ i, partialPosition (contractedMomentum A x i - G i) =ᵐ[volume] W i)
    (hShell : L (physicalKernel b (packKernel G)) = 0) :
    ‖L (shearKernel A b x)‖ ^ 2 ≤ ∑ i, ∫ q, ‖W i q‖ ^ 2 := by
  have hT : L (shearKernel A b x - physicalKernel b (packKernel G)) = L (shearKernel A b x) := calc
    _ = L (shearKernel A b x) - L (physicalKernel b (packKernel G)) := L.map_sub _ _
    _ = _ := (congrArg (fun v : Tensor2 realFrameSpace => L (shearKernel A b x) - v) hShell).trans (sub_zero _)
  have hbound : ‖L (shearKernel A b x)‖ ≤ ‖shearKernel A b x - physicalKernel b (packKernel G)‖ :=
    (congrArg norm hT.symm).le.trans (hL _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans
    (contractedShell_tail_transfer A b x G W hG hMeas hL1 hTail)

end QG.Scalar.Evaporation.TerminalContractedShell
