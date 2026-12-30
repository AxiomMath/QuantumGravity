import QG.Scalar.Fields.Occupation.OccupiedAnchorConstruction
import QG.Scalar.Scattering.DatedPackets.FittedCubicRotation
import QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetryLocal
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! Signed motion of the literal three-creation kernel of the occupied anchor. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson TensorTests Scattering
open QG.Scalar.Binding (vacancyLorentzRotation)
open QG.Scalar.Binding.BindingSourceRotation (spinEntry spinWeight spinMix)
open private spinSign raw_sign from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem ae_linear_ne_zero (L : Shell 3 →ₗ[ℝ] Space3) {q : Shell 3} (hq : L q ≠ 0) :
    ∀ᵐ k ∂volume, L k ≠ 0 := by
  have hp : L.ker ≠ ⊤ := fun h => hq
    (LinearMap.mem_ker.mp (show q ∈ L.ker by rw [h]; trivial))
  rw [ae_iff]
  simp only [not_ne_iff, ← LinearMap.mem_ker]
  change volume (L.ker : Set (Shell 3)) = 0
  exact Measure.addHaar_submodule volume L.ker hp

private theorem cubicCenter_ae :
    ∀ᵐ k : Shell 3 ∂volume, (∀ i, cubicCenter k i ≠ 0) ∧ Function.Injective (cubicCenter k) := by
  let u : Space3 := axis 0
  have hu : u 0 = 1 := by simp [u, axis]
  have hleg (i : Fin 3) : ∀ᵐ k : Shell 3 ∂volume, cubicCenter k i ≠ 0 := by
    let L : Shell 3 →ₗ[ℝ] Space3 := LinearMap.proj i - (1 / 3 : ℝ) • ∑ j : Fin 3, LinearMap.proj j
    have hL (k : Shell 3) : L k = cubicCenter k i := by
      simp only [L, cubicCenter, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, LinearMap.proj_apply]
    simp_rw [← hL]
    apply ae_linear_ne_zero (q := Pi.single i u)
    have hsum : (∑ j : Fin 3, Pi.single i u j) = u := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · exact fun h => (h (Finset.mem_univ i)).elim
    rw [hL, cubicCenter, Pi.single_eq_same, hsum]
    intro h
    have h0 := congrArg (fun v : Space3 => v 0) h
    norm_num [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu] at h0
  have hpair (i j : Fin 3) : ∀ᵐ k : Shell 3 ∂volume, i ≠ j → cubicCenter k i ≠ cubicCenter k j := by
    by_cases hij : i = j
    · simp [hij]
    let L : Shell 3 →ₗ[ℝ] Space3 := (LinearMap.proj i : Shell 3 →ₗ[ℝ] Space3) - LinearMap.proj j
    have hL : L (Pi.single i u) ≠ 0 := by
      simp only [L, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hij), sub_zero]
      intro he
      simp [he] at hu
    filter_upwards [ae_linear_ne_zero L hL] with k hk _ h
    apply hk
    simpa only [L, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero] using
      (sub_left_inj.mp h : k i = k j)
  filter_upwards [ae_all_iff.mpr hleg, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i))] with k h₁ h₂
  exact ⟨h₁, fun {i j} h => by_contra fun hij => h₂ i j hij h⟩

private theorem coefficient_sign (c : Constants) {k : Shell 3}
    (hk : ∀ i, k i ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    QG.Scalar.Binding.RowSign.weight a * trialEinsteinCubicCoefficient c k a = trialEinsteinCubicCoefficient c k a := by
  rw [mul_comm]
  simp only [trialEinsteinCubicCoefficient, WhiteSymbol.average, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change trialRawEinsteinCubic c (k ∘ σ) (a ∘ σ) * (∏ i, spinSign (a i)) = _
  rw [← Equiv.prod_comp σ (fun i => spinSign (a i))]
  exact raw_sign c (k ∘ σ) (fun i => hk (σ i)) (hi.comp σ.injective) (a ∘ σ)

private theorem whiteShell_sign (c : Constants) (cut : ShearCut) (j : ℕ) {k : Shell 3}
    (hk : ∀ i, k i ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    QG.Scalar.Binding.RowSign.weight a * cubicLabWhiteShell c cut j k a = cubicLabWhiteShell c cut j k a := by
  by_cases hj : cut.first ≤ j
  · rw [cubicLabWhiteShell, ite_eq_left hj, mul_left_comm, coefficient_sign c hk hi a]
  · simp [cubicLabWhiteShell, hj]

private theorem screen_sign (p : Space3) (a b : Component) :
    spinSign a * screenCoordinate b p a = spinSign b * screenCoordinate b p a := by
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨r,s⟩ | b <;>
    simp [spinSign, sc, screenCoordinate]

private theorem project_sign (k : Shell 3) (f : Spins 3 → ℂ)
    (hf : ∀ b, QG.Scalar.Binding.RowSign.weight b * f b = f b) (a : Spins 3) :
    QG.Scalar.Binding.RowSign.weight a * cubicProjectSpins (fun _ => f) k a =
      cubicProjectSpins (fun _ => f) k a := by
  simp only [cubicProjectSpins, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : QG.Scalar.Binding.RowSign.weight a * (∏ i, screenCoordinate (b i) (k i) (a i)) =
      QG.Scalar.Binding.RowSign.weight b * (∏ i, screenCoordinate (b i) (k i) (a i)) := by
    change (∏ i, spinSign (a i)) * _ = (∏ i, spinSign (b i)) * _
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => screen_sign (k i) (a i) (b i)
  rw [mul_left_comm, h, ← mul_assoc, mul_comm (f b), hf]

private theorem dimensionless_sign (c : Constants) (cut : ShearCut) (j : ℕ)
    {k : Shell 3} (hk : ∀ i, cubicCenter k i ≠ 0) (hi : Function.Injective (cubicCenter k))
    (a : Spins 3) :
    QG.Scalar.Binding.RowSign.weight a * cubicDimensionlessCreation c cut j (cubicCenter k) a =
      cubicDimensionlessCreation c cut j (cubicCenter k) a := by
  have hs := (anchorShellScale_pos j).ne'
  let q := anchorShellScale j • cubicCenter k
  have hq (i : Fin 3) : (-q) i ≠ 0 := neg_ne_zero.mpr (smul_ne_zero hs (hk i))
  have hqi : Function.Injective (-q) := fun _ _ h =>
    hi (smul_right_injective Space3 hs (neg_injective h))
  unfold cubicDimensionlessCreation
  rw [mul_left_comm]
  congr 1
  apply project_sign
  intro b
  change QG.Scalar.Binding.RowSign.weight b * cubicLabCreationRaw c cut j q b = cubicLabCreationRaw c cut j q b
  rw [cubicLabCreationRaw, ← mul_assoc, whiteShell_sign c cut j hq hqi]

/-- The scalar component sign fixes the occupied three-creation kernel. -/
theorem occupiedAnchorKernel_sign (c : Constants) (cut : ShearCut) (j : ℕ) :
    ∀ᵐ k : Shell 3 ∂volume, ∀ a : Spins 3,
      QG.Scalar.Binding.RowSign.weight a * (annularCanonicalCubicShellInput c cut j).kernel
        (anchorShellScale j) occupiedCubicDefectBump (k, a) =
      (annularCanonicalCubicShellInput c cut j).kernel
        (anchorShellScale j) occupiedCubicDefectBump (k, a) := by
  filter_upwards [cubicCenter_ae] with k hk a
  rw [occupiedAnchorKernel_apply, mul_left_comm]
  congr 1
  apply project_sign
  exact dimensionless_sign c cut j hk.1 hk.2

private theorem phaseProduct_conj (a : Spins 3) :
    conj (∏ i, cubicCreationPhase (a i)) =
      -(QG.Scalar.Binding.RowSign.weight a * ∏ i, cubicCreationPhase (a i)) := by
  have h (b : Component) : conj (cubicCreationPhase b) = -(spinSign b * cubicCreationPhase b) := by
    by_cases hb : b = sc <;> simp [cubicCreationPhase, spinSign, hb]
  change conj (∏ i, cubicCreationPhase (a i)) =
    -((∏ i, spinSign (a i)) * ∏ i, cubicCreationPhase (a i))
  simp only [Fin.prod_univ_three, map_mul, h]
  ring

private theorem creationRaw_mate (c : Constants) (cut : ShearCut) (j : ℕ)
    {k : Shell 3} (hk : ∀ i, k i ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    cubicLabCreationRaw c cut j (-k) a = -conj (cubicLabCreationRaw c cut j k a) := by
  rw [cubicLabCreationRaw, cubicLabCreationRaw, neg_neg, map_mul,
    cubicLabWhiteShell_mate c cut j k hk hi, Complex.conj_conj, phaseProduct_conj, mul_neg, neg_neg,
    ← mul_assoc, mul_comm (cubicLabWhiteShell c cut j k a) (QG.Scalar.Binding.RowSign.weight a),
    whiteShell_sign c cut j hk hi a]

private theorem project_mate (k : Shell 3) (f : Spins 3 → ℂ) (a : Spins 3) :
    cubicProjectSpins (fun _ b => -conj (f b)) (-k) a =
      -conj (cubicProjectSpins (fun _ => f) k a) := by
  have h (a b : Component) (p : Space3) : screenCoordinate a (-p) b = conj (screenCoordinate a p b) := by
    rw [← screenCoordinate_conj_neg a b p, Complex.conj_conj]
  simp only [cubicProjectSpins, map_sum, map_mul, map_prod, Pi.neg_apply, ← Finset.sum_neg_distrib,
    ← neg_mul, h]

private theorem dimensionless_mate (c : Constants) (cut : ShearCut) (j : ℕ)
    {k : Shell 3} (hk : ∀ i, k i ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    cubicDimensionlessCreation c cut j (-k) a = -conj (cubicDimensionlessCreation c cut j k a) := by
  let q := anchorShellScale j • k
  have hs := (anchorShellScale_pos j).ne'
  have hq (i : Fin 3) : q i ≠ 0 := smul_ne_zero hs (hk i)
  have hqi : Function.Injective q := fun _ _ h => hi (smul_right_injective Space3 hs h)
  simp only [cubicDimensionlessCreation, smul_neg, map_mul, Complex.conj_ofReal, ← mul_neg]
  congr 1
  exact (congrArg (fun f => cubicProjectSpins (fun _ => f) (-q) a)
    (funext (creationRaw_mate c cut j hq hqi))).trans (project_mate q _ a)

private theorem cubicCenter_neg (k : Shell 3) : cubicCenter (-k) = -cubicCenter k := by
  funext i
  simp only [cubicCenter, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg, neg_sub_neg, neg_sub]

private theorem defectBump_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (δ : ℝ) (p : Space3) :
    cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k) (R p) =
      cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k) p := by
  unfold cubicScaledDefectBump
  rw [← map_smul]
  simp only [occupiedCubicDefectBump.radial (R (δ⁻¹ • p)) (δ⁻¹ • p) (R.norm_map _)]

private theorem defectBump_real (δ : ℝ) (p : Space3) :
    conj (cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k) p) =
      cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k) p := by
  simp only [cubicScaledDefectBump, map_mul, Complex.conj_ofReal]

/-- Momentum reversal of the occupied three-creation kernel is conjugate odd. -/
theorem occupiedAnchorKernel_mate (c : Constants) (cut : ShearCut) (j : ℕ) :
    ∀ᵐ k : Shell 3 ∂volume, ∀ a : Spins 3,
      (annularCanonicalCubicShellInput c cut j).kernel
        (anchorShellScale j) occupiedCubicDefectBump (-k, a) =
      -conj ((annularCanonicalCubicShellInput c cut j).kernel
        (anchorShellScale j) occupiedCubicDefectBump (k, a)) := by
  filter_upwards [cubicCenter_ae] with k hk a
  have hDef : cubicDefect (-k, a) = -cubicDefect (k, a) := by
    simp [cubicDefect, Finset.sum_neg_distrib]
  have hB := defectBump_rotation (LinearIsometryEquiv.neg ℝ : Space3 ≃ₗᵢ[ℝ] Space3)
    (anchorDefectRadius (anchorShellScale j)) (cubicDefect (k, a))
  change cubicScaledDefectBump _ _ (-cubicDefect (k, a)) = _ at hB
  simp only [occupiedAnchorKernel_apply, hDef, hB, map_mul, Complex.conj_ofReal, defectBump_real]
  rw [← mul_neg]
  congr 1
  change cubicProjectSpins (fun _ => cubicDimensionlessCreation c cut j (cubicCenter (-k))) (-k) a =
    -conj (cubicProjectSpins (fun _ => cubicDimensionlessCreation c cut j (cubicCenter k)) k a)
  rw [cubicCenter_neg, show cubicDimensionlessCreation c cut j (-cubicCenter k) =
      (fun b => -conj (cubicDimensionlessCreation c cut j (cubicCenter k) b)) from
      funext (dimensionless_mate c cut j hk.1 hk.2)]
  exact project_mate k _ a

open QG.Scalar.Binding.BindingInternalRotation (spatial spatial_rotationMatrix)
open private spatial_inv spinEntry_inv spinWeight_mul spinWeight_one
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private conj_spinEntry from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame
open private coefficient_rotation rotateFibre from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationKernel
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private weightTerm radialTerm radius from QG.Boson.Dyadic
open private legScale from QG.Boson.WhiteSymbol.Scaling

/-- Contract independent one-leg matrices with a labelled three-spin array. -/
private def spinContract (P : Fin 3 → Component → Component → ℂ)
    (f : Spins 3 → ℂ) (a : Spins 3) : ℂ :=
  ∑ b, (∏ i, P i (a i) (b i)) * f b

private theorem spinContract_comp (P Q : Fin 3 → Component → Component → ℂ)
    (f : Spins 3 → ℂ) (a : Spins 3) :
    spinContract P (spinContract Q f) a =
      spinContract (fun i a b => ∑ d, P i a d * Q i d b) f a := by
  simp only [spinContract, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Finset.sum_mul, Fintype.prod_sum]

private theorem spinContract_const_mul (P : Fin 3 → Component → Component → ℂ)
    (r : ℂ) (f : Spins 3 → ℂ) (a : Spins 3) :
    spinContract P (fun b => r * f b) a = r * spinContract P f a := by
  simp only [spinContract, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private theorem spinMix_inv_cancel (g : QG.Scalar.Binding.VacancySO3) (f : Spins 3 → ℂ) :
    spinMix (spatial g) (spinMix (spatial g⁻¹) f) = f := by
  funext a
  simp only [spinMix, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← spinWeight_mul, mul_inv_cancel, spinWeight_one,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem creationPhase_spinEntry (R : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Component) :
    spinEntry R a b * cubicCreationPhase a = spinEntry R a b * cubicCreationPhase b := by
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨r,s⟩ | b <;>
    simp [spinEntry, cubicCreationPhase, sc]

private theorem creationPhase_screen (p : Space3) (a : Component) :
    Screen (-p) (fun b => cubicCreationPhase b * screenCoordinate a p b) := by
  have h := screen_smul Complex.I (screenCoordinate_screen a p)
  simpa only [Screen, Pi.smul_apply, smul_eq_mul, cubicCreationPhase, tt, sc,
    Sum.inl_ne_inr, ite_false, PiLp.neg_apply, Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib, neg_eq_zero] using h

private theorem whiteShell_factor_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (cut : ShearCut) (j : ℕ) (k : Shell 3) :
    weightTerm cut (R ∘ k) (j-cut.first) * legScale c (R ∘ k) =
      weightTerm cut k (j-cut.first) * legScale c k := by
  simp only [weightTerm, radialTerm, radius, legScale, Function.comp_apply, R.norm_map]

private def creationEntries (k : Shell 3) (i : Fin 3) (a b : Component) : ℂ :=
  cubicCreationPhase b * screenCoordinate b (k i) a

private theorem labCreation_as_contract (c : Constants) (cut : ShearCut) (j : ℕ)
    (hj : cut.first ≤ j) (k : Shell 3) (a : Spins 3) :
    cubicLabCreation c cut j k a =
      ((weightTerm cut (-k) (j-cut.first) * legScale c (-k) : ℝ) : ℂ) *
      spinContract (creationEntries k) (trialEinsteinCubicCoefficient c (-k)) a := by
  simp only [cubicLabCreation, cubicProjectSpins, cubicLabCreationRaw, cubicLabWhiteShell, ite_eq_left hj,
    spinContract, creationEntries, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem creationEntries_pullback (g : QG.Scalar.Binding.VacancySO3) (k : Shell 3) (i : Fin 3)
    (a b : Component) :
    (∑ d, spinEntry (spatial g⁻¹) a d * creationEntries (spatial g ∘ k) i d b) =
      rotateFibre (spatial g) (fun t => cubicCreationPhase t * screenCoordinate a (k i) t) b := by
  simp only [creationEntries, Function.comp_apply, spinEntry_inv, conj_spinEntry, rotateFibre]
  calc
    _ = (∑ d, screenCoordinate d (spatial g (k i)) b * spinEntry (spatial g) d a) *
          cubicCreationPhase b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [screenCoordinate_symmetric b d]
      ring
    _ = _ := by
      rw [FittedGramSymmetry.screenCoordinate_rotation, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_right_comm, creationPhase_spinEntry]
      ring

private theorem labCreation_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (c : Constants) (cut : ShearCut) (j : ℕ) {k : Shell 3}
    (hk0 : k 0 + k 1 + k 2 = 0) (hk : ∀ i, k i ≠ 0) (hi : Function.Injective k) :
    let R := (vacancyLorentzRotation A hA).val
    cubicLabCreation c cut j (R ∘ k) = spinMix R (cubicLabCreation c cut j k) := by
  dsimp only
  let g := QG.Scalar.Binding.vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)
  have hR : spatial g = (vacancyLorentzRotation A hA).val := spatial_rotationMatrix _
  rw [← hR]
  by_cases hj : cut.first ≤ j
  · have hneg : -(spatial g ∘ k) = spatial g ∘ (-k) := by
      funext i
      exact (map_neg (spatial g) (k i)).symm
    have hCov : FittedEinsteinShearRotation.CubicRotation hA c :=
      fun _ _ hn _ hv => CubicRotation.cubicKernel_rest hA c hn hv
    have hkNeg : (-k) 0 + (-k) 1 + (-k) 2 = 0 := by
      simpa only [Pi.neg_apply, ← neg_add, neg_eq_zero] using hk0
    have hLeft : spinMix (spatial g⁻¹) (cubicLabCreation c cut j (spatial g ∘ k)) =
        cubicLabCreation c cut j k := by
      funext a
      have hLab (p : Shell 3) := funext (labCreation_as_contract c cut j hj p)
      rw [hLab (spatial g ∘ k), hLab k]
      change spinContract (fun _ => spinEntry (spatial g⁻¹)) _ a = _
      rw [spinContract_const_mul, spinContract_comp, hneg, whiteShell_factor_rotation]
      congr 1
      have he := coefficient_rotation hA hCov (-k) hkNeg (fun i => neg_ne_zero.mpr (hk i))
        (fun _ _ h => hi (neg_injective h))
        (fun i b => cubicCreationPhase b * screenCoordinate (a i) (k i) b)
        (fun i => creationPhase_screen (k i) (a i))
      dsimp only at he
      rw [← hR] at he
      have hComp : (⇑(spatial g) ∘ (-k)) = (fun i => spatial g ((-k) i)) := rfl
      simp only [spinContract, creationEntries_pullback, hComp]
      simpa only [creationEntries, Finset.prod_mul_distrib,
        screenCoordinate_symmetric, mul_comm] using he
    rw [← hLeft, spinMix_inv_cancel]
  · funext a
    simp [cubicLabCreation, cubicProjectSpins, cubicLabCreationRaw, cubicLabWhiteShell, hj, spinMix]

private theorem cubicCenter_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 3) :
    cubicCenter (R ∘ k) = R ∘ cubicCenter k := by
  funext i
  simp only [cubicCenter, Function.comp_apply, map_sub, map_smul, map_sum]

private theorem dimensionless_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (c : Constants) (cut : ShearCut) (j : ℕ) {k : Shell 3}
    (hk : ∀ i, cubicCenter k i ≠ 0) (hi : Function.Injective (cubicCenter k)) :
    let R := (vacancyLorentzRotation A hA).val
    cubicDimensionlessCreation c cut j (cubicCenter (R ∘ k)) =
      spinMix R (cubicDimensionlessCreation c cut j (cubicCenter k)) := by
  dsimp only
  let R := (vacancyLorentzRotation A hA).val
  let q := anchorShellScale j • cubicCenter k
  have hqSum : q 0 + q 1 + q 2 = 0 := by
    have he := congrArg (fun p : Space3 => anchorShellScale j • p) (cubicCenter_sum k)
    simpa only [q, Pi.smul_apply, Fin.sum_univ_three, smul_add, smul_zero] using he
  have hs := (anchorShellScale_pos j).ne'
  have hq (i : Fin 3) : q i ≠ 0 := smul_ne_zero hs (hk i)
  have hqi : Function.Injective q := fun _ _ h => hi (smul_right_injective Space3 hs h)
  have hComm : anchorShellScale j • cubicCenter (R ∘ k) = R ∘ q := by
    rw [cubicCenter_rotation]
    exact funext fun i => (R.map_smul (anchorShellScale j) (cubicCenter k i)).symm
  funext a
  let r : ℂ := ((anchorShellScale j ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  change r * cubicLabCreation c cut j (anchorShellScale j • cubicCenter (R ∘ k)) a =
    spinMix R (fun b => r * cubicLabCreation c cut j q b) a
  rw [hComm, labCreation_rotation A hA c cut j hqSum hq hqi]
  exact (spinContract_const_mul (fun _ => spinEntry R) r _ a).symm

private theorem project_as_contract (k : Shell 3) (f : Spins 3 → ℂ) (a : Spins 3) :
    cubicProjectSpins (fun _ => f) k a =
      spinContract (fun i a b => screenCoordinate b (k i) a) f a := by
  simp only [cubicProjectSpins, spinContract, mul_comm]

private theorem project_rotation (g : QG.Scalar.Binding.VacancySO3) (k : Shell 3) (f : Spins 3 → ℂ) (a : Spins 3) :
    cubicProjectSpins (fun _ => spinMix (spatial g) f) (spatial g ∘ k) a =
      spinMix (spatial g) (cubicProjectSpins (fun _ => f) k) a := by
  rw [project_as_contract, funext (project_as_contract k f)]
  change spinContract (fun i a b => screenCoordinate b (spatial g (k i)) a)
      (spinContract (fun _ => spinEntry (spatial g)) f) a =
    spinContract (fun _ => spinEntry (spatial g))
      (spinContract (fun i a b => screenCoordinate b (k i) a) f) a
  simp only [spinContract_comp, FittedGramSymmetry.screenCoordinate_rotation]

/-- Every rest Lorentz rotation acts on the occupied kernel by the physical spin matrix. -/
theorem occupiedAnchorKernel_rotation (c : Constants) (cut : ShearCut) (j : ℕ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    let R := (vacancyLorentzRotation A hA).val
    ∀ᵐ k : Shell 3 ∂volume, ∀ a : Spins 3,
      (annularCanonicalCubicShellInput c cut j).kernel
        (anchorShellScale j) occupiedCubicDefectBump (R ∘ k, a) =
      spinMix R (fun b => (annularCanonicalCubicShellInput c cut j).kernel
        (anchorShellScale j) occupiedCubicDefectBump (k, b)) a := by
  dsimp only
  let R := (vacancyLorentzRotation A hA).val
  let g := QG.Scalar.Binding.vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)
  have hR : spatial g = R := spatial_rotationMatrix _
  filter_upwards [cubicCenter_ae] with k hk a
  let K := (annularCanonicalCubicShellInput c cut j).kernel (anchorShellScale j) occupiedCubicDefectBump
  let C := cubicDimensionlessCreation c cut j
  let δ := anchorDefectRadius (anchorShellScale j)
  let D := cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k)
  let r := (anchorShellScale j : ℂ) * D (∑ i, k i)
  have hK (b : Spins 3) : K (k, b) = r * cubicExtended C k b :=
    occupiedAnchorKernel_apply c cut j (k, b)
  have hDef : cubicDefect (R ∘ k, a) = R (∑ i, k i) := by
    simp only [cubicDefect, Function.comp_apply, map_sum]
  have hKR : K (R ∘ k, a) = r * cubicExtended C (R ∘ k) a := by
    have hb : D (cubicDefect (R ∘ k, a)) = D (∑ i, k i) := by
      rw [hDef]
      exact defectBump_rotation R δ _
    have he : K (R ∘ k, a) = (anchorShellScale j : ℂ) *
        D (cubicDefect (R ∘ k, a)) * cubicExtended C (R ∘ k) a :=
      occupiedAnchorKernel_apply c cut j (R ∘ k, a)
    rw [he, hb]
  have hE : cubicExtended C (R ∘ k) a = spinMix R (cubicExtended C k) a := by
    change cubicProjectSpins (fun _ => C (cubicCenter (R ∘ k))) (R ∘ k) a =
      spinMix R (cubicProjectSpins (fun _ => C (cubicCenter k)) k) a
    have hd : C (cubicCenter (R ∘ k)) = spinMix R (C (cubicCenter k)) :=
      dimensionless_rotation A hA c cut j hk.1 hk.2
    rw [hd, ← hR]
    exact project_rotation g k _ a
  calc
    K (R ∘ k, a) = r * cubicExtended C (R ∘ k) a := hKR
    _ = r * spinMix R (cubicExtended C k) a := congrArg (r * ·) hE
    _ = spinMix R (fun b => r * cubicExtended C k b) a :=
      (spinContract_const_mul (fun _ => spinEntry R) r _ a).symm
    _ = spinMix R (fun b => K (k, b)) a :=
      congrArg (fun f => spinMix R f a) (funext hK).symm

end QG.Scalar.Fields.OccupiedSandwich
