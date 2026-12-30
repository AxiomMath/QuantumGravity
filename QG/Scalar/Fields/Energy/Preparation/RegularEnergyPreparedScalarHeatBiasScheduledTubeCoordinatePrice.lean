import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledFourierJet
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateMoments
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates

/-! Quantitative Fourier coordinates of the recentered, tapered and averaged mesh datum. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio
open private moment_zero from QG.Scalar.Geometry.Dirichlet.Fourier
open private meshWeight meshMode meshMode_memLp meshKernel meshKernel_ae meshIntegrand
  scalar_coordinate_eq_mean sphericalMean_memLp sphericalLift sphericalLift_norm
  sphericalOperator sphericalOperator_ae
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates

set_option maxHeartbeats 750000

variable {s : Schedule} {j : ℕ}

private theorem scheduledTube_phase_comp_price
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set X}
    (hI : IsOpen I) {c : X → Space3} {n : ℕ} (hc : ContDiffOn ℝ n c I)
    {w : Space3 → ℂ} (hw : ∀ ℓ ≤ n + 2, MemLp (QG.Scalar.Geometry.moment ℓ w) 2 volume)
    {K B : ℝ} (hK : ∀ ℓ (hℓ : ℓ ≤ n), ‖(hw ℓ (by omega)).toLp _‖ ≤ K)
    {p : X} (hp : p ∈ I)
    (hcJet : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k c p‖ ≤ B ^ k)
    (hB : 0 ≤ B) (m : ℕ) (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (fourierKernel w ∘ c) p‖ ≤
      (n ! : ℝ) * ((3 : ℝ) ^ n * K) * B ^ m := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  have hOuter (ℓ : ℕ) (hℓ : ℓ ≤ m) :
      ‖iteratedFDerivWithin ℝ ℓ (fourierKernel w) univ (c p)‖ ≤ (3 : ℝ) ^ n * K := by
    rw [iteratedFDerivWithin_univ]
    exact (regularHeatScheduled_fourierKernel_jet_le ℓ (fun i hi => hw i (by omega)) _).trans
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (hℓ.trans hm)) (hK ℓ (hℓ.trans hm))
        (norm_nonneg _) (by positivity))
  have hInner (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
      ‖iteratedFDerivWithin ℝ ℓ c I p‖ ≤ B ^ ℓ := by
    rw [iteratedFDerivWithin_of_isOpen ℓ hI hp]
    exact hcJet ℓ hℓ (hℓm.trans hm)
  have hChain := norm_iteratedFDerivWithin_comp_le (kernel_contDiff n hw).contDiffOn hc
    (n := m) (by exact_mod_cast hm) uniqueDiffOn_univ hI.uniqueDiffOn (fun _ _ => mem_univ _) hp
    hOuter hInner
  rw [iteratedFDerivWithin_of_isOpen m hI hp] at hChain
  have hFac : (m ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hm
  exact hChain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hFac (by positivity)) (pow_nonneg hB _))

private def scalarPhaseInsert : FourierLp →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i : Component =>
    if i = sc then ContinuousLinearMap.id ℝ FourierLp else 0

private theorem scalarPhaseInsert_norm : ‖scalarPhaseInsert‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hi : i = sc <;> simp [scalarPhaseInsert, hi]

private theorem mesh_coordinates_eq_kernel (S : Stage s j) {D : ℝ} (hD : 0 < D) (m : ℕ) :
    (fun c : Coeff S => coordinates m (dilatedEnergy D (toEnergy units (datum S c)))) =
      scalarPhaseInsert ∘ sphericalOperator.restrictScalars ℝ ∘ meshKernel S D m := by
  funext c i
  rcases i with i | u
  · have he (k : Space3) :
        xWeight m (dilatedEnergy D (toEnergy units (datum S c))) k (Sum.inl i) = 0 := by
      simp [xWeight, weightedAmp, dilatedEnergy, toEnergy, datum, Stage.radialData, spherical]
    simp [Function.comp_def, scalarPhaseInsert, sc, coordinates, he,
      show (fun _ : Space3 => (0 : ℂ)) = 0 from rfl, MemLp.toLp_zero]
  · cases u
    change coordinates m (dilatedEnergy D (toEnergy units (datum S c))) sc =
      scalarPhaseInsert (sphericalOperator (meshKernel S D m c)) sc
    change coordinates m (dilatedEnergy D (toEnergy units (datum S c))) sc =
      sphericalOperator (meshKernel S D m c)
    have hAe := meshKernel_ae S hD m c
    have hMem : MemLp (meshIntegrand S D m c) 2 volume := (Lp.memLp _).ae_eq hAe
    have hEq := scalar_coordinate_eq_mean S hD m c
    have hCoordMem : MemLp (fun k => xWeight m
        (dilatedEnergy D (toEnergy units (datum S c))) k sc) 2 volume :=
      (sphericalMean_memLp hMem).ae_eq (.of_forall fun k => (hEq k).symm)
    apply Lp.ext
    simp only [coordinates, dite_eq_left hCoordMem]
    exact (hCoordMem.coeFn_toLp.trans (.of_forall hEq)).trans (sphericalOperator_ae _ hMem hAe).symm

private theorem scheduledTube_spherical_norm : ‖sphericalOperator.restrictScalars ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  change ‖sphericalLift (Lp.memLp u)‖ ≤ 1 * ‖u‖
  simpa only [one_mul, Lp.norm_def, lpNorm] using sphericalLift_norm (Lp.memLp u)

private def baseMeshSpectrum (S : Stage s j) (D : ℝ) (m : ℕ) (p : Coeff S) (k : Space3) : ℂ :=
  meshWeight S D m k • amplitude S p (D • k) sc

private theorem meshKernel_split (S : Stage s j) {D : ℝ} (hD : 0 < D) (m : ℕ)
    (p q : Coeff S) (hBase : MemLp (baseMeshSpectrum S D m p) 2 volume) :
    let x := D • centre S.probe S.cutoff (amplitude S q)
    meshKernel S D m q =
      fourierKernel (baseMeshSpectrum S D m p) x +
        ∑ i, (q i - p i) • fourierKernel (meshMode S D m i) x := by
  intro x
  let f (i : Fin S.modes.d) := fourierKernel (meshMode S D m i) x
  have hSum := (Lp.coeFn_finsetSum Finset.univ (fun i => (q i - p i) • f i)).trans
    ((eventuallyEq_sum (s := Finset.univ) fun i _ => (Lp.coeFn_smul (q i - p i) (f i)).trans
      ((fourierKernel_ae (meshMode_memLp S hD m i) x).const_smul _)).trans
      (.of_forall fun k => Finset.sum_apply _ _ _))
  apply Lp.ext
  filter_upwards [meshKernel_ae S hD m q, Lp.coeFn_add (fourierKernel (baseMeshSpectrum S D m p) x)
    (∑ i, (q i - p i) • f i), fourierKernel_ae hBase x, hSum] with k hq hadd hbase hsum
  change _ = (↑(fourierKernel (baseMeshSpectrum S D m p) x + ∑ i, (q i - p i) • f i) : Space3 → ℂ) k
  rw [hq, hadd, Pi.add_apply, hbase, hsum]
  rw [show baseMeshSpectrum S D m p k = ∑ i, p i • meshMode S D m i k by
    simp only [baseMeshSpectrum, NativeAperture.amplitude, Finset.sum_apply, Pi.smul_apply, meshMode,
      Finset.smul_sum, Complex.real_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring]
  simp only [meshIntegrand, x, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem scheduledTube_affine_coordinate_price (S : Stage s j)
    (p : Coeff S) (i : Fin S.modes.d) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun q : Coeff S => q i - p i) p‖ ≤ 1 := by
  let P : Coeff S →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hD : fderiv ℝ (fun q : Coeff S => q i - p i) = fun _ => P :=
    funext fun q => (P.hasFDerivAt.sub_const (p i)).fderiv
  obtain _ | _ | m := m
  · rw [norm_iteratedFDeriv_zero, sub_self, norm_zero]
    exact zero_le_one
  · rw [norm_iteratedFDeriv_one, hD]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      rw [one_mul]
      exact norm_le_pi_norm q i
  · rw [← norm_iteratedFDeriv_fderiv, hD,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
    simp

private def scheduledTube_momentFactor (s : Schedule) (j m n : ℕ) : ℝ :=
  (1024 * Real.sqrt units.hbar) * (8 * s.band j) ^ m * (4 * s.band j) ^ n * s.band j

private theorem scheduledTube_phase_spectrum_price (S : Stage s j)
    {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) (hb : 1 ≤ s.band j) (m n : ℕ)
    {I : Set (Coeff S)} (hI : IsOpen I) {c : Coeff S → Space3} (hc : ContDiffOn ℝ n c I)
    {p : Coeff S} (hp : p ∈ I) {B : ℝ} (hB : 0 ≤ B)
    (hcJet : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k c p‖ ≤ B ^ k)
    {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    let w := fun k => meshWeight S D m k • f (D • k)
    ContDiffOn ℝ n (fourierKernel w ∘ c) I ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fourierKernel w ∘ c) p‖ ≤
        ((n ! : ℝ) * (3 : ℝ) ^ n) *
          (scheduledTube_momentFactor s j m n * lpNorm f 2 volume) * B ^ k := by
  intro w
  have hW (ℓ : ℕ) := regularHeatScheduledTube_weightedCoordinateMoment S hD hb m ℓ hf
  have hMem (ℓ : ℕ) (_ : ℓ ≤ n + 2) : MemLp (QG.Scalar.Geometry.moment ℓ w) 2 volume := (hW ℓ).1
  refine ⟨(kernel_contDiff n hMem).comp_contDiffOn hc, fun k hk => ?_⟩
  have hP (ℓ : ℕ) (hℓ : ℓ ≤ n) :
      ‖(hMem ℓ (by omega)).toLp _‖ ≤ scheduledTube_momentFactor s j m n * lpNorm f 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
    refine (hW ℓ).2.trans ?_
    unfold scheduledTube_momentFactor
    have hBand : 1 ≤ 4 * s.band j := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBand hℓ) (by positivity))
      (zero_le_one.trans hb)) lpNorm_nonneg
  simpa only [mul_assoc] using scheduledTube_phase_comp_price hI hc hMem hP hp hcJet hB k hk

private theorem scheduledTube_affine_smul_price (S : Stage s j)
    {I : Set (Coeff S)} (hI : IsOpen I) {p : Coeff S} (hp : p ∈ I) (i : Fin S.modes.d)
    {g : Coeff S → FourierLp} {n d : ℕ} (hd : d ≤ n) (hg : ContDiffOn ℝ n g I)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hG : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g p‖ ≤ C * B ^ k) :
    ‖iteratedFDeriv ℝ d (fun q => (q i - p i) • g q) p‖ ≤ C * (2 * B) ^ d := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hAffine : ContDiffOn ℝ n (fun q : Coeff S => q i - p i) I :=
    ((contDiff_apply ℝ ℂ i).sub contDiff_const).contDiffOn
  have hProd := norm_iteratedFDerivWithin_smul_le hAffine hg hI.uniqueDiffOn hp
    (n := d) (by exact_mod_cast hd)
  simp only [iteratedFDerivWithin_of_isOpen _ hI hp] at hProd
  refine hProd.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * 1 ^ k * (C * B ^ (d - k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        (hG _ ((Nat.sub_le _ _).trans hd)) (norm_nonneg _) (by positivity)
      simpa only [one_pow] using scheduledTube_affine_coordinate_price S p i k
    _ = C * (1 + B) ^ d := by
      rw [add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) hC

/-- The literal coefficient jets include the moving recentering phase.
The base spectrum enters through its own scalar norm. The mode norms
pay only for variations of the affine mesh amplitude. -/
theorem regularHeatScheduledTube_weightedCoordinateJet (S : Stage s j)
    {D : ℝ} (hD : D ∈ Icc (1 / 4 : ℝ) 4) (hb : 1 ≤ s.band j)
    {I : Set (Coeff S)} (hI : IsOpen I) (n m : ℕ)
    {p : Coeff S} (hp : p ∈ I) {B : ℝ} (hB : 1 ≤ B)
    (hc : ContDiffOn ℝ n (fun q => D • centre S.probe S.cutoff (amplitude S q)) I)
    (hcJet : ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k (fun q => D • centre S.probe S.cutoff (amplitude S q)) p‖ ≤ B ^ k)
    (d : ℕ) (hd : d ≤ n) :
    let K := scheduledTube_momentFactor s j m n
    ‖iteratedFDeriv ℝ d (fun q => coordinates m (dilatedEnergy D (toEnergy units (datum S q)))) p‖ ≤
      ((n ! : ℝ) * (3 : ℝ) ^ n * K) *
        (lpNorm (fun k => amplitude S p k sc) 2 volume +
          ∑ i, lpNorm (fun k => S.modes.b i k sc) 2 volume) * (2 * B) ^ d := by
  intro K
  have hD₀ : 0 < D := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hD.1
  have hb₀ : 0 ≤ s.band j := zero_le_one.trans hb
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 ≤ K := by dsimp [K, scheduledTube_momentFactor]; positivity
  let c (q : Coeff S) := D • centre S.probe S.cutoff (amplitude S q)
  let F := (n ! : ℝ) * (3 : ℝ) ^ n
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let g₀ := fourierKernel (baseMeshSpectrum S D m p) ∘ c
  let g (i : Fin S.modes.d) := fourierKernel (meshMode S D m i) ∘ c
  let v (i : Fin S.modes.d) (q : Coeff S) := (q i - p i) • g i q
  let C₀ := F * (K * lpNorm (fun k => amplitude S p k sc) 2 volume)
  let C (i : Fin S.modes.d) := F * (K * lpNorm (fun k => S.modes.b i k sc) 2 volume)
  have hRaw := (amplitude_valid S p).1 sc
  have hBase : MemLp (baseMeshSpectrum S D m p) 2 volume := by
    have hM : MemLp (QG.Scalar.Geometry.moment 0 (baseMeshSpectrum S D m p)) 2 volume :=
      (regularHeatScheduledTube_weightedCoordinateMoment S hD hb m 0 hRaw).1
    rwa [moment_zero] at hM
  have hBaseJet : ContDiffOn ℝ n g₀ I ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k g₀ p‖ ≤ C₀ * B ^ k := by
    have hs : baseMeshSpectrum S D m p =
        (fun k => meshWeight S D m k • amplitude S p (D • k) sc) := rfl
    simpa only [g₀, hs, C₀, F, K] using
      scheduledTube_phase_spectrum_price S hD hb m n hI (c := c) hc hp hB₀ hcJet hRaw
  have hMode (i : Fin S.modes.d) : ContDiffOn ℝ n (g i) I ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (g i) p‖ ≤ C i * B ^ k := by
    have hs : meshMode S D m i = (fun k => meshWeight S D m k • S.modes.b i (D • k) sc) := rfl
    simpa only [g, hs, C, F, K] using
      scheduledTube_phase_spectrum_price S hD hb m n hI (c := c) hc hp hB₀ hcJet ((S.modes.valid i).1 sc)
  have hAffine (i : Fin S.modes.d) : ContDiffOn ℝ n (fun q : Coeff S => q i - p i) I :=
    ((contDiff_apply ℝ ℂ i).sub contDiff_const).contDiffOn
  have hv (i : Fin S.modes.d) : ContDiffOn ℝ n (v i) I := (hAffine i).smul (hMode i).1
  have hC (i : Fin S.modes.d) : 0 ≤ C i :=
    mul_nonneg hF (mul_nonneg hK lpNorm_nonneg)
  have hvJet (i : Fin S.modes.d) : ‖iteratedFDeriv ℝ d (v i) p‖ ≤ C i * (2 * B) ^ d :=
    scheduledTube_affine_smul_price S hI hp i hd (hMode i).1 hB (hC i) (hMode i).2
  have hSplit : meshKernel S D m = fun q => g₀ q + ∑ i, v i q :=
    funext fun q => meshKernel_split S hD₀ m p q hBase
  let T := scalarPhaseInsert.comp (sphericalOperator.restrictScalars ℝ)
  have hT : ‖T‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul scalarPhaseInsert_norm scheduledTube_spherical_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul (1 : ℝ)))
  have hg (i : Fin S.modes.d) := (hv i).contDiffAt (hI.mem_nhds hp) |>.of_le
    (by exact_mod_cast hd : (d : ℕ∞ω) ≤ n)
  have hg₀' : ContDiffAt ℝ d g₀ p := (hBaseJet.1.contDiffAt (hI.mem_nhds hp)).of_le (by exact_mod_cast hd)
  have hSum : ContDiffAt ℝ d (fun q => ∑ i, v i q) p := ContDiffAt.sum fun i _ => hg i
  have hDiff : ContDiffAt ℝ d (meshKernel S D m) p := by
    rw [hSplit]
    exact hg₀'.add hSum
  rw [mesh_coordinates_eq_kernel S hD₀]
  change ‖iteratedFDeriv ℝ d (T ∘ meshKernel S D m) p‖ ≤ _
  refine ((T.norm_iteratedFDeriv_comp_left hDiff le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hT)).trans ?_
  rw [hSplit]
  change ‖iteratedFDeriv ℝ d (g₀ + (fun q => ∑ i, v i q)) p‖ ≤ _
  rw [iteratedFDeriv_add_apply hg₀' hSum,
    iteratedFDeriv_fun_sum_apply (fun i _ => hg i)]
  have hC₀ : 0 ≤ C₀ := mul_nonneg hF (mul_nonneg hK lpNorm_nonneg)
  calc
    _ ≤ ‖iteratedFDeriv ℝ d g₀ p‖ + ∑ i, ‖iteratedFDeriv ℝ d (v i) p‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ C₀ * (2 * B) ^ d + ∑ i, C i * (2 * B) ^ d := by
      exact add_le_add ((hBaseJet.2 d hd).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB₀ (by linarith) d) hC₀)) (Finset.sum_le_sum fun i _ => hvJet i)
    _ = _ := by
      dsimp only [C₀, C, F]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

end QG.Scalar.Fields
