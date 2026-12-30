import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSobolev
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExterior

/-! Interpolation from the physical launch error to scaled Fourier graph norms. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped ContDiff Matrix SchwartzMap Topology

open private integral_mul_le_sqrt from QG.Boson.TripleBound
open private physical_complex_parseval_sq physical_weighted_memLp
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical
open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier
open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false
set_option maxHeartbeats 1500000

private def launchGraph_profile (j : ℕ) (l : ℝ) (f : 𝓢(Space3, ℂ)) (v : Space3) : ℝ :=
  (1+‖v‖/l^2)^j * ‖faceFlatComplexFourier f v‖

private def launchGraph_integral (j : ℕ) (l : ℝ) (f : 𝓢(Space3, ℂ)) : ℝ :=
  ∫ v, (launchGraph_profile j l f v)^2

private theorem launchGraph_profile_continuous (j : ℕ) (l : ℝ) (f : 𝓢(Space3, ℂ)) :
    Continuous (launchGraph_profile j l f) :=
  ((continuous_const.add (continuous_norm.div_const _)).pow _).mul
    (faceFlatComplexFourier f).continuous.norm

private theorem launchGraph_mem (j : ℕ) {l : ℝ} (hl : 1 ≤ l) (f : 𝓢(Space3, ℂ)) :
    MemLp (launchGraph_profile j l f) 2 volume := by
  let F := faceFlatComplexFourier f
  have hL : 1 ≤ l^2 := one_le_pow₀ hl
  have hMajor := ((physical_weighted_memLp F (2*j)).norm).const_mul (2^j)
  refine hMajor.mono' (launchGraph_profile_continuous j l f).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hBracket : bracket v ^ 2 = 1 + ‖v‖^2 := Real.sq_sqrt (by positivity)
  have hWeight : 1 + ‖v‖ / l^2 ≤ 2 * bracket v ^ 2 := by
    have hDiv := div_le_self (norm_nonneg v) hL
    rw [hBracket]
    nlinarith only [hDiv, sq_nonneg (‖v‖-1/2)]
  have hBracketPow : 0 ≤ bracket v ^ (2*j) := pow_nonneg (Real.sqrt_nonneg _) _
  rw [launchGraph_profile, Real.norm_of_nonneg (by positivity), norm_smul,
    Real.norm_of_nonneg hBracketPow, pow_mul (bracket v) 2 j, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hWeight _) (norm_nonneg _)

private theorem launchGraph_integrable (j : ℕ) {l : ℝ} (hl : 1 ≤ l) (f : 𝓢(Space3, ℂ)) :
    Integrable (fun v => (launchGraph_profile j l f v)^2) volume :=
  (memLp_two_iff_integrable_sq (launchGraph_profile_continuous j l f).aestronglyMeasurable).mp
    (launchGraph_mem j hl f)

private theorem launchGraph_add {j : ℕ} {l A B : ℝ} (hl : 1 ≤ l) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : 𝓢(Space3, ℂ)) (hf : launchGraph_integral j l f ≤ A^2)
    (hg : launchGraph_integral j l g ≤ B^2) :
    launchGraph_integral j l (f+g) ≤ (2*(A+B))^2 := by
  have hF : faceFlatComplexFourier (f+g) = faceFlatComplexFourier f + faceFlatComplexFourier g := by
    simp only [faceFlatComplexFourier_eq_grazing, map_add]
  have hPoint (v : Space3) : (launchGraph_profile j l (f+g) v)^2 ≤
      2*((launchGraph_profile j l f v)^2 + (launchGraph_profile j l g v)^2) := by
    have hNorm : launchGraph_profile j l (f+g) v ≤
        launchGraph_profile j l f v + launchGraph_profile j l g v := by
      unfold launchGraph_profile
      rw [hF, add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    have hSq := pow_le_pow_left₀ (show 0 ≤ launchGraph_profile j l (f+g) v from by
      unfold launchGraph_profile; positivity) hNorm 2
    nlinarith only [hSq, sq_nonneg (launchGraph_profile j l f v - launchGraph_profile j l g v)]
  have hIf := launchGraph_integrable j hl f
  have hIg := launchGraph_integrable j hl g
  calc
    _ ≤ ∫ v, 2*((launchGraph_profile j l f v)^2 + (launchGraph_profile j l g v)^2) :=
      integral_mono (launchGraph_integrable j hl (f+g)) ((hIf.add hIg).const_mul _) hPoint
    _ = 2*(launchGraph_integral j l f + launchGraph_integral j l g) := by
      rw [integral_const_mul, integral_add hIf hIg]
      rfl
    _ ≤ 2*(A^2+B^2) := mul_le_mul_of_nonneg_left (add_le_add hf hg) (by norm_num)
    _ ≤ _ := by nlinarith only [sq_nonneg A, sq_nonneg B, mul_nonneg hA hB]

private theorem launchGraph_neg (j : ℕ) (l : ℝ) (f : 𝓢(Space3, ℂ)) :
    launchGraph_integral j l (-f) = launchGraph_integral j l f := by
  simp only [launchGraph_integral, launchGraph_profile, faceFlatComplexFourier_eq_grazing,
    map_neg, neg_apply, norm_neg]

private theorem launchGraph_scalar (j : ℕ) (l m : ℝ) (hm : 0 ≤ m)
    (f : 𝓢(Space3, ℂ)) :
    launchGraph_integral j l ((m : ℂ) • f) = m^2 * launchGraph_integral j l f := by
  have hPoint (v : Space3) : (launchGraph_profile j l ((m : ℂ) • f) v)^2 =
      m^2 * (launchGraph_profile j l f v)^2 := by
    simp only [launchGraph_profile, faceFlatComplexFourier_eq_grazing, map_smul, smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
    ring
  simp_rw [launchGraph_integral, hPoint, integral_const_mul]

private theorem launchGraph_full {j : ℕ} {l A : ℝ} (hl : 1 ≤ l) (ξ : Space3)
    (f : 𝓢(Space3, ℂ))
    (hExterior : ∀ P > (0:ℝ), ∀ U : Set Space3, MeasurableSet U →
      (∀ v ∈ U, P ≤ l⁻¹ * ‖v-ξ‖) →
        (∫ v in U, (launchGraph_profile j l f v)^2) ≤ A^2) :
    launchGraph_integral j l f ≤ A^2 := by
  let P (k : ℕ) := 1 / ((k : ℝ)+1)
  let U (k : ℕ) : Set Space3 := {v | P k ≤ l⁻¹ * ‖v-ξ‖}
  have hP (k : ℕ) : 0 < P k := by dsimp [P]; positivity
  have hU (k : ℕ) : MeasurableSet (U k) :=
    (isClosed_le continuous_const (continuous_const.mul (continuous_id.sub continuous_const).norm)).measurableSet
  have hMono : Monotone U := by
    intro k t ht v hv
    change P t ≤ l⁻¹ * ‖v-ξ‖
    apply le_trans _ (show P k ≤ l⁻¹ * ‖v-ξ‖ from hv)
    dsimp only [P]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  have hUnion : (⋃ k, U k) = ({ξ} : Set Space3)ᶜ := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, hk⟩ := mem_iUnion.mp hv
      change P k ≤ l⁻¹ * ‖v-ξ‖ at hk
      have hne : v ≠ ξ := by
        intro h
        subst v
        simp only [sub_self, norm_zero, mul_zero, not_le.mpr (hP k)] at hk
      simpa only [mem_compl_iff, mem_singleton_iff] using hne
    · intro hv
      have hne : v ≠ ξ := by simpa only [mem_compl_iff, mem_singleton_iff] using hv
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hl)) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      exact mem_iUnion.mpr ⟨k, hk.le⟩
  have hLimit := tendsto_setIntegral_of_monotone hU hMono (launchGraph_integrable j hl f).integrableOn
  have hBound : (∫ v in ⋃ k, U k, (launchGraph_profile j l f v)^2) ≤ A^2 :=
    le_of_tendsto hLimit (Eventually.of_forall fun k => hExterior (P k) (hP k) (U k) (hU k) fun _ hv => hv)
  have hMeasure : (volume : Measure Space3).restrict (({ξ} : Set Space3)ᶜ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simp))
  simpa only [hUnion, hMeasure, launchGraph_integral] using hBound

private theorem launchGraph_series {V Q : ℝ} (hV : 0 ≤ V) (hQ : 1 ≤ Q) (n k j : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ l ≥ (1:ℝ), ∀ y p : Space3, ‖p‖ ≤ V → ∀ d : Axis × Axis,
    ∀ f : 𝓢(Space3, ℂ), ∀ u : ℕ → Axis × Axis → MvPolynomial (Fin 3) ℂ,
    (∀ e ≤ k, ∀ d, (u e d).totalDegree ≤ n+e*(k+2) ∧
      ∀ v, ‖AddMonoidAlgebra.coeff (u e d) v‖ ≤ Q) →
    (∀ z, f z = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u k d z) →
    launchGraph_integral j l f ≤ A^2 := by
  obtain ⟨S, hS, hSchwartz⟩ := pilotGrazingSchwartz (n+k*(k+2)) hQ
  obtain ⟨A, hA, hExterior⟩ := pilotGrazingSeries_exterior (τ := Axis × Axis) k S hS hV j 0
  refine ⟨A, hA, fun l hl y p hp d f u hu hf => ?_⟩
  let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hSym : Zᵀ = Z := by simp [Z, Matrix.transpose_smul]
  have hEntry (i j : Fin 3) : ‖Z i j‖ ≤ Q := by
    apply le_trans _ hQ
    by_cases hij : i = j <;> simp [Z, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag Z x := by
    change (1/2 : ℝ) * ‖x‖^2 ≤
      grazingGaussianImag (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) x
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  have hMake (e : ℕ) (he : e ≤ k) (d : Axis × Axis) :=
    hSchwartz Z (u e d) hSym hEntry hImag
      ((hu e he d).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)) (hu e he d).2
  choose env hEnv hEnvS using hMake
  let envs (e : ℕ) (d : Axis × Axis) : 𝓢(Space3, ℂ) :=
    if he : e ≤ k then env e he d else 0
  have hEnvs (e : ℕ) (he : e ≤ k) (d : Axis × Axis) :
      (∀ x : Space3, envs e d x = pilotGrazingEval Z (u e d) (fun j => x j)) ∧
      ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q (envs e d) ≤ S q := by
    simpa only [envs, dite_eq_left he] using And.intro (hEnv e he d) (hEnvS e he d)
  obtain ⟨f', hf', _, hOut⟩ := hExterior hl y p Z u envs hp hEnvs d
  have hEq : f = f' := SchwartzMap.ext fun z => (hf z).trans (hf' z).symm
  rw [hEq]
  refine launchGraph_full hl (l^2 • p) f' fun P hP U hU hOn => ?_
  simpa only [launchGraph_profile, pow_zero, div_one] using ((hOut P hP U hU).2 hOn).2

private theorem launchGraph_of_sobolev (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (b : ℂ)
    {V : ℝ} (hV : 0 ≤ V) (j : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ l ≥ (1:ℝ), ∀ m ∈ Set.Icc (0:ℝ) l, ∀ y p : Space3, ‖p‖ ≤ V →
    ∀ i h : Axis, ∀ g : 𝓢(Space3, ℂ),
    (∀ x, g x = (m:ℂ) * pilotGrazingLaunchTensor χ a b l y p i h x) →
    launchGraph_integral j l g ≤ (C*l)^2 := by
  obtain ⟨C, hC, hSob⟩ := pilotGrazingLaunchSobolev χ a ha hc b hV j
  refine ⟨C, hC, fun l hl m hm y p hp i h g hg => ?_⟩
  by_cases hm₀ : m = 0
  · have hZero : g = 0 := SchwartzMap.ext fun x => by simp [hg x, hm₀]
    rw [hZero]
    simp only [launchGraph_integral, launchGraph_profile, faceFlatComplexFourier_eq_grazing,
      map_zero, zero_apply, norm_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
    exact sq_nonneg _
  · have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀
    let g₀ : 𝓢(Space3, ℂ) := (m : ℂ)⁻¹ • g
    have hg₀ (x : Space3) : g₀ x = pilotGrazingLaunchTensor χ a b l y p i h x := by
      change ((m : ℂ)⁻¹ • g) x = _
      rw [smul_apply, smul_eq_mul, hg, ← mul_assoc, inv_mul_cancel₀ hmC, one_mul]
    have hEq : g = (m : ℂ) • g₀ := SchwartzMap.ext fun x => by
      rw [smul_apply, smul_eq_mul, hg₀, hg x]
    have hEst : launchGraph_integral j l g₀ ≤ C^2 := (hSob l hl y p hp i h g₀ hg₀).2
    rw [hEq, launchGraph_scalar j l m hm.1]
    calc
      _ ≤ m^2 * C^2 := mul_le_mul_of_nonneg_left hEst (sq_nonneg _)
      _ ≤ l^2 * C^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.1 hm.2 _) (sq_nonneg _)
      _ = _ := by ring

private theorem launchGraph_interpolate (j : ℕ) {l A B : ℝ} (hl : 1 ≤ l)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (f : 𝓢(Space3, ℂ))
    (hLow : (∫ x, ‖f x‖^2) ≤ A^2) (hHigh : launchGraph_integral (2*j) l f ≤ B^2) :
    launchGraph_integral j l f ≤ A*B := by
  have hLowMem : MemLp (fun v => ‖faceFlatComplexFourier f v‖) 2 volume :=
    ((faceFlatComplexFourier f).memLp 2 volume).norm
  have hHighMem := launchGraph_mem (2*j) hl f
  have hPoint (v : Space3) : (launchGraph_profile j l f v)^2 =
      ‖faceFlatComplexFourier f v‖ * launchGraph_profile (2*j) l f v := by
    simp only [launchGraph_profile, mul_pow, pow_mul, pow_two]
    ring
  have hSqrtA : Real.sqrt (∫ v, ‖faceFlatComplexFourier f v‖^2) ≤ A := by
    rw [physical_complex_parseval_sq, ← Real.sqrt_sq hA]
    exact Real.sqrt_le_sqrt hLow
  have hSqrtB : Real.sqrt (launchGraph_integral (2*j) l f) ≤ B := by
    rw [← Real.sqrt_sq hB]
    exact Real.sqrt_le_sqrt hHigh
  have hCS := integral_mul_le_sqrt hLowMem hHighMem (fun _ => norm_nonneg _) (fun v => by
    unfold launchGraph_profile
    positivity)
  simp_rw [launchGraph_integral, hPoint]
  exact hCS.trans (mul_le_mul hSqrtA hSqrtB (Real.sqrt_nonneg _) hA)

/-- A high-order physical approximation controls the error at each fixed scaled Fourier order. -/
theorem pilotGrazingLaunchGraph (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (b : ℂ)
    {V Q : ℝ} (hV : 1 ≤ V) (hQ : 1 ≤ Q) (n r j : ℕ) :
    ∃ R ≥ (1:ℝ), ∀ l ≥ (1:ℝ), ∀ m ∈ Set.Icc (0:ℝ) l,
    ∀ y p : Space3, ‖p‖ ≤ V → ∀ i h : Axis, ∀ g f : 𝓢(Space3, ℂ),
    (∀ x, g x = (m:ℂ) * pilotGrazingLaunchTensor χ a b l y p i h x) →
    ∀ u : ℕ → Axis × Axis → MvPolynomial (Fin 3) ℂ,
    (∀ e ≤ 2*r, ∀ d, (u e d).totalDegree ≤ n+e*(2*r+2) ∧
      ∀ v, ‖AddMonoidAlgebra.coeff (u e d) v‖ ≤ Q) →
    (∀ z, f z = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u (2*r) (i,h) z) →
    (∫ z, ‖g z-f z‖^2) ≤ (Q*(l⁻¹)^(2*r+1))^2 →
    let w := fun v : Space3 => (1+‖v‖/l^2)^j
    (Integrable (fun v => (w v * ‖faceFlatComplexFourier g v‖)^2) volume ∧
      (∫ v, (w v * ‖faceFlatComplexFourier g v‖)^2) ≤ R^2) ∧
    (Integrable (fun v => (w v * ‖faceFlatComplexFourier (g-f) v‖)^2) volume ∧
      (∫ v, (w v * ‖faceFlatComplexFourier (g-f) v‖)^2) ≤ (R*(l⁻¹)^r)^2) := by
  obtain ⟨C, hC, hSob⟩ := launchGraph_of_sobolev χ a ha hc b (zero_le_one.trans hV) (2*j)
  obtain ⟨A, hA, hSeries⟩ := launchGraph_series (zero_le_one.trans hV) hQ n (2*r) (2*j)
  let D := 2*(C+A)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let E := Real.sqrt (Q*D)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  let R := 1+2*(A+E)
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hER : E ≤ R := by dsimp [R]; linarith only [hA, hE]
  refine ⟨R, hR, fun l hl m hm y p hp i h g f hg u hu hf hError => ?_⟩
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let ρ := l⁻¹
  have hρ : 0 ≤ ρ := inv_nonneg.mpr hl₀.le
  have hρ₁ : ρ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hF₂ := hSeries l hl y p hp (i,h) f u hu hf
  have hF : launchGraph_integral j l f ≤ A^2 := by
    apply le_trans _ hF₂
    apply integral_mono (launchGraph_integrable j hl f) (launchGraph_integrable (2*j) hl f)
    intro v
    unfold launchGraph_profile
    have hBase : 1 ≤ 1 + ‖v‖/l^2 := le_add_of_nonneg_right (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase (by omega)) (norm_nonneg _)) _
  have hG₂ := hSob l hl m hm y p hp i h g hg
  have hDiff₂ : launchGraph_integral (2*j) l (g-f) ≤ (D*l)^2 := by
    have hTri := launchGraph_add hl (by positivity : 0 ≤ C*l) hA g (-f) hG₂
      ((launchGraph_neg (2*j) l f).trans_le hF₂)
    rw [sub_eq_add_neg]
    refine hTri.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left hl hA]
  have hInterp : launchGraph_integral j l (g-f) ≤ (Q*ρ^(2*r+1))*(D*l) :=
    launchGraph_interpolate j hl (by positivity) (mul_nonneg hD hl₀.le) (g-f) hError hDiff₂
  have hErrorJ : launchGraph_integral j l (g-f) ≤ (E*ρ^r)^2 := by
    refine hInterp.trans_eq ?_
    have hCancel : ρ*l = 1 := inv_mul_cancel₀ hl₀.ne'
    rw [mul_pow, show E^2 = Q*D from Real.sq_sqrt (mul_nonneg (zero_le_one.trans hQ) hD),
      pow_succ, pow_mul]
    calc
      _ = Q*D*(ρ^r)^2*(ρ*l) := by ring
      _ = _ := by rw [hCancel, mul_one]
  have hG : launchGraph_integral j l g ≤ R^2 := by
    have hSum := launchGraph_add hl (mul_nonneg hE (pow_nonneg hρ _)) hA (g-f) f hErrorJ hF
    rw [sub_add_cancel] at hSum
    refine hSum.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hSmall : E*ρ^r ≤ E := mul_le_of_le_one_right hE (pow_le_one₀ hρ hρ₁)
    dsimp only [R]
    linarith only [hSmall]
  exact ⟨⟨launchGraph_integrable j hl g, hG⟩, launchGraph_integrable j hl (g-f),
    hErrorJ.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hER (pow_nonneg hρ _)) _)⟩

end QG.Scalar.Measurements.Stations
