import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveGroup
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryWeyl
import QG.Spectral.Compact
import Mathlib.Analysis.Calculus.Taylor

/-! Coherent graph tests for the original passive rotation and its
ordinary quadratures. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness

open private facePassiveTriple facePassiveTriple_inner from QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath
open private facePassivePath_triple from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveGroup
open private faceSelected_exp_sectors from QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryWeyl

private theorem faceStoneDomain_of_smooth_diagonal {H : Hilbert} {S : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone S U) (z : H.E)
    (hs : ContDiff ℝ 2 (fun t => (⟪z,U t z⟫_ℂ).re)) : z ∈ S.operator.domain := by
  let f (t : ℝ) := ‖U t z - z‖ ^ 2
  have hf (t : ℝ) : f t = ‖z‖ ^ 2 - 2 * (⟪z,U t z⟫_ℂ).re + ‖z‖ ^ 2 := by
    change ‖U t z - z‖ ^ 2 = _
    rw [norm_sub_sq (𝕜 := ℂ), (U t).norm_map, ← inner_conj_symm (𝕜 := ℂ) (U t z) z]
    rfl
  have hSmooth : ContDiff ℝ 2 f := by
    rw [show f = _ from funext hf]
    exact (contDiff_const.sub (contDiff_const.mul hs)).add contDiff_const
  have h0 : f 0 = 0 := by
    change ‖U 0 z - z‖ ^ 2 = 0
    rw [hU.1]
    change ‖S.bounded (wave 0) z - z‖ ^ 2 = 0
    rw [waveZero, boundedOne, sub_self, norm_zero]
    norm_num
  have hLocalMin : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 0, f 0 ≤ f t
    rw [h0]
    exact Eventually.of_forall fun t => sq_nonneg _
  have hd0 : deriv f 0 = 0 := hLocalMin.deriv_eq_zero
  let M : ℝ := (iteratedDeriv 2 f 0) / 2
  have hTaylor (t : ℝ) : taylorWithinEval f 2 Set.univ 0 t = M * t ^ 2 := by
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, iteratedDerivWithin_univ, h0, hd0, M,
      Finset.sum_range_succ, Nat.factorial, smul_eq_mul]
    ring
  have hErr := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2) hSmooth
  simp only [sub_zero, hTaylor] at hErr
  have hNear := hErr.bound (by norm_num : (0 : ℝ) < 1)
  apply (derivativeDomain S hU.1 z).mpr
  refine ⟨|M| + 1, (Eventually.frequently ?_)⟩
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
  have hn : t ≠ 0 := ht₀
  change ‖f t - M * t ^ 2‖ ≤ 1 * ‖t ^ 2‖ at ht
  have htSq : f t ≤ (|M| + 1) * t ^ 2 := by
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg t)] at ht
    have h₁ := (le_abs_self (f t - M * t ^ 2)).trans ht
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)
    linarith only [h₁, h₂, add_mul |M| 1 (t^2)]
  change ‖t⁻¹ • (U t z - z)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, ← div_eq_inv_mul]
  exact (div_le_iff₀ (sq_pos_of_ne_zero hn)).mpr htSq

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

include hOrtho in
set_option maxHeartbeats 850000 in
/-- The selected coherent vector has the original copied Stone graph and
its exact single selected-mode matrix coefficient. -/
theorem faceAuxiliarySpectrum_coherent_graph (i : s) (z : ℂ) (d : s → ℂ) :
    ∃ v : (faceSelectedFock F u s).E,
      Graph (faceAuxiliarySpectrum F hu i z).operator (faceSelectedExp F u s d) v ∧
      ∀ b : s → ℂ, ⟪faceSelectedExp F u s b,v⟫_ℂ =
        -Complex.I * (conj (b i) * z - conj z * d i) *
          Complex.exp (∑ j, conj (b j) * d j) := by
  let A := faceAuxiliarySpectrum F hu i z
  let V := faceAuxiliaryWeyl F hu i z
  let x := faceSelectedExp F u s d
  let S := faceFockSectors F
  let f := z • u i
  have hf : Amplitude f := amplitude_smul z (hu i)
  have hd := faceModeWave_valid hu d
  have hA := faceAuxiliarySpectrum_stone F hu i z
  obtain ⟨C, hC⟩ := S.displacement_local hf hd
  have heq (t : ℝ) : (‖V t x - x‖ : ℝ) =
      ‖S.displacement (t • f) (S.expVec (faceModeWave u s d)) - S.expVec (faceModeWave u s d)‖ := by
    change ‖S.displacement (t • f) (F.expVec (faceModeWave u s d)) - F.expVec (faceModeWave u s d)‖ = _
    rw [faceSelected_exp_sectors F hd]
  have hdom : x ∈ A.operator.domain := by
    apply (derivativeDomain A hA.1 x).mpr
    refine ⟨C^2, (Eventually.frequently ?_)⟩
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
    have hn : t ≠ 0 := ht₀
    have hq : ‖t⁻¹ • (V t x - x)‖ ≤ C := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr hn), mul_comm, heq]
      exact ht
    exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  let v := A.operator ⟨x, hdom⟩
  have hv : Graph A.operator x v := ⟨hdom, rfl⟩
  refine ⟨v, hv, fun b => ?_⟩
  have hb := faceModeWave_valid hu b
  have hDer := ((innerSL ℂ (faceSelectedExp F u s b)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hA.2 x v).mpr hv)
  change HasDerivAt (fun t => ⟪faceSelectedExp F u s b,V t x⟫_ℂ)
    ⟪faceSelectedExp F u s b,Complex.I • v⟫_ℂ 0 at hDer
  rw [inner_smul_right] at hDer
  have hInner (t : ℝ) : ⟪faceSelectedExp F u s b,V t x⟫_ℂ =
      ⟪S.expVec (faceModeWave u s b),S.displacement (t • f) (S.expVec (faceModeWave u s d))⟫_ℂ := by
    change ⟪F.expVec (faceModeWave u s b),S.displacement (t • f) (F.expVec (faceModeWave u s d))⟫_ℂ = _
    rw [faceSelected_exp_sectors F hb, faceSelected_exp_sectors F hd]
  simp_rw [hInner] at hDer
  have he := hDer.unique (S.displacement_derivative hf hd hb)
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [he, pair_smul_right, pair_smul_left, faceModeWave_coord hu hOrtho,
    ← pair_conj (u i), faceModeWave_coord hu hOrtho]
  have hExp : Complex.exp (pairAmp (faceModeWave u s b) (faceModeWave u s d)) =
      Complex.exp (∑ j, conj (b j) * d j) := by
    rw [← faceFock_exp_pair F hb hd]
    exact faceSelectedExp_inner F hu hOrtho b d
  rw [hExp]
  linear_combination ((z * conj (b i) - conj z * d i) *
    Complex.exp (∑ j, conj (b j) * d j)) * Complex.I_sq

variable (J : Split H (faceSelectedFock F u s) Y)

private theorem facePassive_sine_cosine_sum (a b c d : s → ℂ) (θ : ℝ) :
    (∑ i, conj (a i) * facePassiveLeft θ c d i) +
      (∑ i, conj (b i) * facePassiveRight θ c d i) =
      (Real.cos θ : ℂ) * ((∑ i, conj (a i) * c i) + ∑ i, conj (b i) * d i) +
      (Real.sin θ : ℂ) * (∑ i, (conj (b i) * c i - conj (a i) * d i)) := by
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, facePassiveLeft, facePassiveRight]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
/-- The passive spectrum acts on the coherent triples with the weak
derivative of the original sine-cosine rotation. -/
theorem facePassiveSpectrum_coherent_graph {S : Spectrum Y}
    (hS : Stone S (facePassivePath F hu hOrtho J)) (c d : s → ℂ)
    (q : (faceRemainderFock F u s).E) :
    ∃ v : Y.E, Graph S.operator (facePassiveTriple F hu hOrtho J ((c,q),d)) v ∧
      ∀ (a b : s → ℂ) (r : (faceRemainderFock F u s).E),
        ⟪facePassiveTriple F hu hOrtho J ((a,r),b),v⟫_ℂ =
          -Complex.I * (∑ i, (conj (b i) * c i - conj (a i) * d i)) *
            ⟪facePassiveTriple F hu hOrtho J ((a,r),b),facePassiveTriple F hu hOrtho J ((c,q),d)⟫_ℂ := by
  let x := facePassiveTriple F hu hOrtho J ((c,q),d)
  let A (a b : s → ℂ) : ℂ := (∑ i, conj (a i) * c i) + ∑ i, conj (b i) * d i
  let B (a b : s → ℂ) : ℂ := ∑ i, (conj (b i) * c i - conj (a i) * d i)
  have hPair (a b : s → ℂ) (r : (faceRemainderFock F u s).E) (t : ℝ) :
      ⟪facePassiveTriple F hu hOrtho J ((a,r),b),facePassivePath F hu hOrtho J t x⟫_ℂ =
      Complex.exp ((Real.cos t : ℂ) * A a b + (Real.sin t : ℂ) * B a b) * ⟪r,q⟫_ℂ := by
    rw [show x = facePassiveTriple F hu hOrtho J ((c,q),d) from rfl,
      facePassivePath_triple F hu hOrtho J, facePassiveTriple_inner, facePassive_sine_cosine_sum]
  have hDom : x ∈ S.operator.domain := by
    apply faceStoneDomain_of_smooth_diagonal hS x
    change ContDiff ℝ 2 (fun t => (⟪facePassiveTriple F hu hOrtho J ((c,q),d),
      facePassivePath F hu hOrtho J t x⟫_ℂ).re)
    simp_rw [hPair]
    have hSmooth : ContDiff ℝ 2 (fun t : ℝ =>
        Complex.exp ((Real.cos t : ℂ) * A c d + (Real.sin t : ℂ) * B c d) * ⟪q,q⟫_ℂ) := by
      have hc : ContDiff ℝ 2 (fun t : ℝ => (Real.cos t : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
      have hs : ContDiff ℝ 2 (fun t : ℝ => (Real.sin t : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
      exact ((hc.mul contDiff_const).add (hs.mul contDiff_const)).cexp.mul contDiff_const
    exact Complex.reCLM.contDiff.comp hSmooth
  let v := S.operator ⟨x, hDom⟩
  have hv : Graph S.operator x v := ⟨hDom, rfl⟩
  refine ⟨v, hv, fun a b r => ?_⟩
  let y := facePassiveTriple F hu hOrtho J ((a,r),b)
  have hd := ((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hS.2 x v).mpr hv)
  change HasDerivAt (fun t => ⟪y,facePassivePath F hu hOrtho J t x⟫_ℂ) ⟪y,Complex.I • v⟫_ℂ 0 at hd
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos (0 : ℝ)).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin (0 : ℝ)).ofReal_comp
  have h' := (((hcos.mul_const (A a b)).add (hsin.mul_const (B a b))).cexp).mul_const ⟪r,q⟫_ℂ
  have h' : HasDerivAt (fun t => ⟪y,facePassivePath F hu hOrtho J t x⟫_ℂ)
      (B a b * ⟪y,x⟫_ℂ) 0 := by
    change HasDerivAt (fun t => ⟪facePassiveTriple F hu hOrtho J ((a,r),b),
      facePassivePath F hu hOrtho J t x⟫_ℂ) _ 0
    rw [facePassiveTriple_inner]
    simp_rw [hPair]
    simp only [Pi.add_apply] at h'
    simpa only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, add_zero, zero_add, A, mul_left_comm, mul_assoc] using h'
  have he := hd.unique h'
  rw [inner_smul_right] at he
  change ⟪y,v⟫_ℂ = -Complex.I * B a b * ⟪y,x⟫_ℂ
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [he]
  linear_combination B a b * ⟪y,x⟫_ℂ * Complex.I_sq

end QG.Scalar.Laboratory
