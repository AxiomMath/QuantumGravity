import QG.Scalar.Geometry.CalibrationNative.PhysicalAntiWickOrbitDerivative
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth compact symbols supply the uniform angular slopes on the exact mesh. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.PhysicalAngularSymbol
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open PhysicalNumberOrbitGraph PhysicalFractionNumberPhase PhysicalAntiWickOrbitDerivative
open private vector_smul antiWick_unique from QG.Scalar.Geometry.CalibrationNative.PhysicalAntiWickOrbitDerivative

variable {H : Hilbert}
private abbrev Mesh (P : DS.Modes) := EuclideanSpace ℂ (Fin P.d)

private theorem uniform_slope {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {B D : ℝ → X → ℝ}
    (hD : Continuous (Function.uncurry D))
    (hderiv : ∀ t z, HasDerivAt (fun a => B a z) (D t z) t)
    (hzero : ∀ t z, z ∉ K → B t z = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z,
      |t⁻¹ * (B t z - B 0 z) - D 0 z| ≤ ε := by
  intro ε hε
  have hCompact := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous hD.continuousOn) ε hε
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < min 1 δ :=
    (continuous_abs.continuousAt.tendsto.eventually_lt_const
      (by simpa only [abs_zero] using lt_min zero_lt_one hδ)).filter_mono nhdsWithin_le_nhds
  have hNZ : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hNear, hNZ] with t ht ht₀
  intro z
  by_cases hz : z ∈ K
  · have hRange (u : ℝ) (hu : u ∈ uIcc 0 t) : |u| ≤ |t| := by
      rw [abs_le]
      exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hu.1,
        hu.2.trans (max_le (abs_nonneg t) (le_abs_self t))⟩
    have hDiff (u : ℝ) (hu : u ∈ uIcc 0 t) : |D u z - D 0 z| ≤ ε := by
      have huAbs := (hRange u hu).trans_lt (ht.trans_le (min_le_left _ _))
      have hdist : dist (u,z) (0,z) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq, max_eq_left (abs_nonneg u)] using
          (hRange u hu).trans_lt (ht.trans_le (min_le_right _ _))
      have huI : u ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp huAbs).1.le, (abs_lt.mp huAbs).2.le⟩
      have := hU (x := (u,z)) ⟨huI, hz⟩ (y := (0,z)) ⟨by norm_num, hz⟩ hdist
      exact (by simpa only [Function.uncurry, Real.dist_eq] using this.le)
    let E (u : ℝ) := B u z - u * D 0 z
    have hE (u : ℝ) : HasDerivAt E (D u z - D 0 z) u := by
      simpa only [E, Pi.sub_def, id_eq, one_mul] using
        (hderiv u z).sub ((hasDerivAt_id u).mul_const (D 0 z))
    have hRem := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hE u).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using hDiff u hu)
      left_mem_uIcc right_mem_uIcc
    have hRewrite : t⁻¹ * (B t z - B 0 z) - D 0 z = t⁻¹ * (E t - E 0) := by
      simp only [E, zero_mul, sub_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ ht₀, one_mul]
      ring
    rw [hRewrite, abs_mul, abs_inv]
    calc
      _ ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, sub_zero] using hRem) (by positivity)
      _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr ht₀), mul_one]
  · have hDz : D 0 z = 0 := by
      have h := hderiv 0 z
      simp only [hzero _ z hz] at h
      exact h.unique (hasDerivAt_const 0 (0 : ℝ))
    simp [hzero _ z hz, hDz, hε.le]

private def rotate (P : DS.Modes) (t : ℝ) (z : Mesh P) : Mesh P := wave (-t) 1 • z

private theorem rotate_zero (P : DS.Modes) (z : Mesh P) : rotate P 0 z = z := by
  rw [rotate, neg_zero, waveZero, Pi.one_apply, one_smul]

private theorem rotate_norm (P : DS.Modes) (t : ℝ) (z : Mesh P) : ‖rotate P t z‖ = ‖z‖ := by
  rw [rotate, norm_smul, waveNorm, one_mul]

private theorem rotate_deriv (P : DS.Modes) (t : ℝ) (z : Mesh P) :
    HasDerivAt (fun a => rotate P a z) ((-Complex.I) • rotate P t z) t := by
  have hPhase : HasDerivAt (fun a : ℝ => wave (-a) 1)
      ((-Complex.I) * wave (-t) 1) t := by
    simp only [wave, mul_one]
    have hh := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_id t).neg).const_mul Complex.I).cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  simpa only [rotate, mul_smul] using hPhase.smul_const z

/-- The infinitesimal phase action on a real symbol on the original mesh. -/
def angular (P : DS.Modes) (B : Mesh P → ℝ) (z : Mesh P) : ℝ :=
  fderiv ℝ B z ((-Complex.I) • z)

theorem angular_contDiff (P : DS.Modes) {B : Mesh P → ℝ} {k : ℕ}
    (hB : ContDiff ℝ (k+1 : ℕ) B) : ContDiff ℝ k (angular P B) :=
  (hB.fderiv_right (by norm_cast)).clm_apply (contDiff_id.const_smul _)

theorem angular_support (P : DS.Modes) {B : Mesh P → ℝ}
    (hBK : HasCompactSupport B) : HasCompactSupport (angular P B) := by
  apply HasCompactSupport.intro hBK
  intro z hz
  have hB : B =ᶠ[𝓝 z] fun _ => 0 := by
    have hOpen : IsOpen (tsupport B)ᶜ := (isClosed_tsupport B).isOpen_compl
    filter_upwards [hOpen.mem_nhds hz] with u hu
    exact image_eq_zero_of_notMem_tsupport hu
  rw [angular, hB.fderiv_eq]
  simp

theorem angular_uniform_slope (P : DS.Modes) {B : Mesh P → ℝ} (hB : ContDiff ℝ 1 B)
    (hBK : HasCompactSupport B) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z,
      |t⁻¹ * (B (rotate P t z) - B z) - angular P B z| ≤ ε := by
  obtain ⟨R, hR⟩ := hBK.isBounded.subset_closedBall (0 : Mesh P)
  have hCont : Continuous fun p : ℝ × Mesh P => rotate P p.1 p.2 := by
    unfold rotate wave
    fun_prop
  have hD : Continuous fun p : ℝ × Mesh P => angular P B (rotate P p.1 p.2) :=
    (angular_contDiff P (k := 0) hB).continuous.comp hCont
  have hderiv (t : ℝ) (z : Mesh P) :
      HasDerivAt (fun a => B (rotate P a z)) (angular P B (rotate P t z)) t :=
    ((hB.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (rotate_deriv P t z))
  have hzero (t : ℝ) (z : Mesh P) (hz : z ∉ closedBall (0 : Mesh P) R) : B (rotate P t z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hin
    apply hz
    simpa only [mem_closedBall_zero_iff, rotate_norm] using hR hin
  simpa only [rotate_zero] using uniform_slope (isCompact_closedBall (0 : Mesh P) R)
    (B := fun t z => B (rotate P t z)) (D := fun t z => angular P B (rotate P t z)) hD hderiv hzero

/-- The compact mesh symbol supplies the exact anti-Wick angular
derivative, even when the input witness uses a different extension of
the same mesh symbol to the ambient amplitude space. -/
theorem quantized_angular_hasDerivAt {hbar : ℝ} (F : Fock H hbar) (P : DS.Modes)
    {B : Amp → ℝ} {M : Op H}
    (hM : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P B M)
    (hB : ContDiff ℝ 1 (fun z => B (P.vector z)))
    (hBK : HasCompactSupport (fun z => B (P.vector z))) :
    ∃ C : Op H,
      DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P
        (fun w => angular P (fun z => B (P.vector z)) (NativeAntiWickCoherent.label P w)) C ∧
      HasDerivAt (fun t => conjugate (numberPhase F t) M) C 0 := by
  let D := angular P (fun z => B (P.vector z))
  let D' (w : Amp) := D (NativeAntiWickCoherent.label P w)
  have hD : Continuous D := (angular_contDiff P (k := 0) hB).continuous
  have hDK : HasCompactSupport D := angular_support P hBK
  have hEq : (fun z => D' (P.vector z)) = D :=
    funext fun z => congrArg D (NativeAntiWickCoherent.label_vector P z)
  let G := (NativeAntiWickOperator.sectors F).fock 1
  let C := NativeAntiWickOperator.operator G P D hD hDK
  have hC : DS.antiWick G P D' C :=
    NativeAntiWickOperator.exact_entries G P D hD hDK D' (congrFun hEq)
  refine ⟨C, hC, antiWick_orbit_hasDerivAt F P hM hC hB.continuous hBK
    (hEq.symm ▸ hD) (hEq.symm ▸ hDK) ?_⟩
  intro ε hε
  filter_upwards [angular_uniform_slope P hB hBK ε hε] with t ht z
  simpa only [D, congrFun hEq, rotate, vector_smul] using ht z

/-- Recursively differentiate the ambient symbol using its mesh
restriction and the original orthonormal mesh coordinates. -/
def angularSymbols (P : DS.Modes) (B : Amp → ℝ) : ℕ → Amp → ℝ
  | 0 => B
  | k+1 => fun w => angular P (fun z => angularSymbols P B k (P.vector z))
      (NativeAntiWickCoherent.label P w)

/-- A smooth compact symbol supplies all bounded operator derivatives.
Any common bound on the first `m` mesh symbols is a common operator
bound for the first `m` derivatives. The original witness is retained. -/
theorem quantized_angular_orbit {hbar : ℝ} (F : Fock H hbar) (P : DS.Modes)
    {B : Amp → ℝ} {M : Op H}
    (hM : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P B M)
    (hB : ∀ k : ℕ, ContDiff ℝ k (fun z => B (P.vector z)))
    (hBK : HasCompactSupport (fun z => B (P.vector z))) :
    ∃ A : ℕ → Op H, A 0 = M ∧
      (∀ k, DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) P (angularSymbols P B k) (A k)) ∧
      (∀ k, HasDerivAt (fun t => conjugate (numberPhase F t) (A k)) (A (k+1)) 0) ∧
      ∀ k C, 0 ≤ C → (∀ z, |angularSymbols P B k (P.vector z)| ≤ C) → ‖A k‖ ≤ C := by
  let G := (NativeAntiWickOperator.sectors F).fock 1
  let S (k : ℕ) := fun z => angularSymbols P B k (P.vector z)
  have hStep (k : ℕ) : S (k+1) = angular P (S k) := by
    funext z
    change angular P (S k) (NativeAntiWickCoherent.label P (P.vector z)) = _
    rw [NativeAntiWickCoherent.label_vector]
  have hSmooth (k : ℕ) : ∀ i : ℕ, ContDiff ℝ i (S k) := by
    induction k with
    | zero => exact hB
    | succ k ih =>
      intro i
      rw [hStep]
      exact angular_contDiff P (ih (i+1))
  have hCompact (k : ℕ) : HasCompactSupport (S k) := by
    induction k with
    | zero => exact hBK
    | succ k ih =>
      rw [hStep]
      exact angular_support P ih
  let A (k : ℕ) := NativeAntiWickOperator.operator G P (S k) (hSmooth k 0).continuous (hCompact k)
  have hW (k : ℕ) : DS.antiWick G P (angularSymbols P B k) (A k) :=
    NativeAntiWickOperator.exact_entries G P (S k) (hSmooth k 0).continuous (hCompact k)
      (angularSymbols P B k) (fun _ => rfl)
  refine ⟨A, antiWick_unique (hW 0) hM, hW, ?_, ?_⟩
  · intro k
    obtain ⟨D, hD, hOrbit⟩ := quantized_angular_hasDerivAt F P (hW k) (hSmooth k 1) (hCompact k)
    rwa [antiWick_unique hD (hW (k+1))] at hOrbit
  · intro k C hC hBound
    exact antiWick_norm (hW k) (hSmooth k 0).continuous (hCompact k) hC hBound

end QG.Scalar.Geometry.PhysicalAngularSymbol
