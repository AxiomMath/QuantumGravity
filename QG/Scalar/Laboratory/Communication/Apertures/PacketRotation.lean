import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.Laboratory.Dials.LabRotationGenerators
import QG.Canonical.Controller
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth finite packets belong to each physical plane-rotation Stone graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators NNReal ComplexConjugate Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open QG.Scalar.Laboratory.LabTriangle.RotationPlanes QG.Scalar.Binding QG.Scalar.Binding.BindingSourceRotation
open private sectors from QG.Scalar.Laboratory.Dials.LabTriangleMoved

set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem planePose_rest (i : Axis) (t : ℝ) :
    (planePose i t).L (1, 0) = (1, 0) := by rw [planePose_apply, map_zero]

private def planeSpatial (i : Axis) (t : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (vacancyLorentzRotation (planePose i t) (planePose_rest i t)).val

private theorem planeSpatial_apply (i : Axis) (t : ℝ) (p : Space3) :
    planeSpatial i t p = (planeMatrix i t).toEuclideanLin p := by
  have h := congrArg Prod.snd (vacancyLorentzRotation_apply (planePose i t)
    (planePose_rest i t) (0, p))
  rw [planePose_apply] at h
  exact h.symm

private theorem planeSpatial_symm_apply (i : Axis) (t : ℝ) (p : Space3) :
    (planeSpatial i t).symm p = (planeMatrix i (-t)).toEuclideanLin p := by
  apply (planeSpatial i t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, planeSpatial_apply, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, planeMatrix_inverse, Matrix.toLpLin_one]
  rfl

private theorem planeMatrix_entry_smooth (i j k : Axis) :
    ContDiff ℝ 1 (fun t : ℝ => planeMatrix i t j k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [planeMatrix] <;> fun_prop

private theorem planeSpatial_coord_smooth (i j : Axis) :
    ContDiff ℝ 1 (fun z : ℝ × Space3 => planeSpatial i z.1 z.2 j) := by
  simp only [planeSpatial_apply]
  change ContDiff ℝ 1 (fun z : ℝ × Space3 =>
    ∑ k : Axis, planeMatrix i z.1 j k * z.2 k)
  exact ContDiff.sum fun k _ =>
    ((planeMatrix_entry_smooth i j k).comp contDiff_fst).mul
      ((contDiff_piLp_apply 2).comp contDiff_snd)

private theorem planeSymm_smooth (i : Axis) :
    ContDiff ℝ 1 (fun z : ℝ × Space3 => (planeSpatial i z.1).symm z.2) := by
  have he (z : ℝ × Space3) : (planeSpatial i z.1).symm z.2 = planeSpatial i (-z.1) z.2 :=
    (planeSpatial_symm_apply i z.1 z.2).trans (planeSpatial_apply i (-z.1) z.2).symm
  simp only [he]
  apply (contDiff_piLp 2).mpr
  intro j
  have hArg : ContDiff ℝ 1 (fun z : ℝ × Space3 => (-z.1, z.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd
  simpa only [Function.comp_def] using (planeSpatial_coord_smooth i j).comp hArg

private theorem spinEntry_smooth (i : Axis) (a b : Component) :
    ContDiff ℝ 1 (fun t : ℝ => spinEntry (planeSpatial i t) a b) := by
  have h (j k : Axis) : ContDiff ℝ 1 (fun t : ℝ => (planeSpatial i t (axis j) k : ℂ)) := by
    have hArg : ContDiff ℝ 1 (fun t : ℝ => (t, axis j)) :=
      contDiff_id.prodMk contDiff_const
    have hReal := (planeSpatial_coord_smooth i k).comp hArg
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.contDiff.comp hReal
  rcases a with ⟨j, k⟩ | ⟨⟩ <;> rcases b with ⟨r, s⟩ | ⟨⟩
  · exact (h r j).mul (h s k)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private def rotatedRep {n : ℕ} (i : Axis) (f : Sector n) (z : ℝ × Shell n) : Spins n → ℂ :=
  spinMix (planeSpatial i z.1) (f (vacancyShellIsometry (planeSpatial i z.1).symm n z.2))

private theorem rotatedRep_smooth {n : ℕ} (i : Axis) {f : Sector n}
    (hf : ∀ σ, ContDiff ℝ 1 (fun k : Shell n => f k σ)) :
    ContDiff ℝ 1 (rotatedRep i f) := by
  apply contDiff_pi.mpr
  intro σ
  have hShell : ContDiff ℝ 1 (fun z : ℝ × Shell n =>
      vacancyShellIsometry (planeSpatial i z.1).symm n z.2) := by
    apply contDiff_pi.mpr
    intro j
    have hArg : ContDiff ℝ 1 (fun z : ℝ × Shell n => (z.1, z.2 j)) :=
      contDiff_fst.prodMk ((contDiff_apply ℝ Space3 j).comp contDiff_snd)
    simpa only [Function.comp_def, vacancyShellIsometry_apply] using (planeSymm_smooth i).comp hArg
  unfold rotatedRep spinMix
  apply ContDiff.sum
  intro τ _
  have hWeight : ContDiff ℝ 1 (fun z : ℝ × Shell n => spinWeight (planeSpatial i z.1) σ τ) := by
    unfold spinWeight
    apply contDiff_prod
    intro j _
    simpa only [Function.comp_def] using
      (spinEntry_smooth i (σ j) (τ j)).comp (contDiff_fst (F := Shell n))
  have hSlice := (hf τ).comp hShell
  simpa only [Function.comp_def] using hWeight.mul hSlice

private theorem rotatedRep_lipschitz {n : ℕ} (i : Axis) {f : Sector n}
    (hf : ∀ σ, ContDiff ℝ 1 (fun k : Shell n => f k σ)) (hcompact : HasCompactSupport f) :
    ∃ (r : ℝ) (K : ℝ≥0),
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k ∈ Metric.closedBall (0 : Shell n) r, ∀ σ : Spins n,
        ‖rotatedRep i f (t, k) σ - rotatedRep i f (0, k) σ‖ ≤ (K : ℝ) * ‖t‖) ∧
      (∀ t, ∀ k ∉ Metric.closedBall (0 : Shell n) r, rotatedRep i f (t, k) = 0) := by
  obtain ⟨r, hr⟩ := hcompact.isBounded.subset_closedBall (0 : Shell n)
  let U := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Shell n) r
  have hU : Convex ℝ U := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hUc : IsCompact U := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := (rotatedRep_smooth i hf).contDiffOn.exists_lipschitzOnWith
    one_ne_zero hU hUc
  refine ⟨r, K, ?_, ?_⟩
  · intro t ht k hk σ
    have htz : (t, k) ∈ U := ⟨ht, hk⟩
    have h0z : ((0 : ℝ), k) ∈ U := ⟨by norm_num, hk⟩
    calc
      _ ≤ ‖rotatedRep i f (t, k) - rotatedRep i f (0, k)‖ := norm_le_pi_norm _ σ
      _ ≤ _ := by
        simpa only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
          sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg t)] using
          hK.dist_le_mul (t, k) htz (0, k) h0z
  · intro t k hk
    have hJ : vacancyShellIsometry (planeSpatial i t).symm n k ∉
        Metric.closedBall (0 : Shell n) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hk
    have hz : f (vacancyShellIsometry (planeSpatial i t).symm n k) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hJ (hr h))
    funext σ
    simp [rotatedRep, spinMix, hz]

variable {c : Constants} {x : Realized c}

private theorem wave_rotatedRep {n : ℕ} {v : x.H.E} (i : Axis) (t : ℝ)
    {f : Sector n} (hf : x.F.wave n v =ᵐ[volume] f) :
    x.F.wave n (planeRotation x i t v) =ᵐ[volume] fun k => rotatedRep i f (t, k) := by
  have h := (vacancyShellIsometry_measurePreserving (planeSpatial i t).symm n).quasiMeasurePreserving
  filter_upwards [wave_boost_rest x.F (planePose i t) (planePose_rest i t) n v, h.ae hf]
    with k hw hk
  funext σ
  change x.F.wave n (x.F.boost (planePose i t) v) k σ = _
  rw [hw]
  change spinMix (planeSpatial i t) (x.F.wave n v (vacancyShellIsometry (planeSpatial i t).symm n k)) σ =
    rotatedRep i f (t, k) σ
  rw [hk]
  rfl

private theorem wave_sub_ae (n : ℕ) (v w : x.H.E) :
    x.F.wave n (v - w) =ᵐ[volume] x.F.wave n v - x.F.wave n w := by
  let S := sectors x.F
  have h := S.wave_add n v ((-1 : ℂ) • w)
  filter_upwards [h, S.wave_smul n (-1) w] with k hk hs
  change x.F.wave n (v + (-1 : ℂ) • w) k =
    (x.F.wave n v k + x.F.wave n ((-1 : ℂ) • w) k) at hk
  change x.F.wave n ((-1 : ℂ) • w) k = (-1 : ℂ) • x.F.wave n w k at hs
  rw [show v - w = v + (-1 : ℂ) • w by simp [sub_eq_add_neg], hk, hs]
  simp only [neg_one_smul, ← sub_eq_add_neg, Pi.sub_apply]

private theorem sector_square {n : ℕ} (u : x.H.E) :
    (sectorInner (x.F.wave n u) (x.F.wave n u)).re =
      ∑ σ : Spins n, ∫ k, ‖x.F.wave n u k σ‖ ^ 2 := by
  change RCLike.re (∫ k, ∑ σ : Spins n, conj (x.F.wave n u k σ) * x.F.wave n u k σ) = _
  have hint : Integrable (fun k => ∑ σ : Spins n,
      conj (x.F.wave n u k σ) * x.F.wave n u k σ) := integrable_finsetSum _ fun σ _ =>
        ((x.F.valid n u).1 σ).star.integrable_mul ((x.F.valid n u).1 σ)
  rw [← integral_re hint]
  simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_finsetSum _ fun σ _ => sqInt ((x.F.valid n u).1 σ)

private theorem planeRotation_zero (i : Axis) (v : x.H.E) : planeRotation x i 0 v = v := by
  calc
    _ = (rotationSpectrum x i).bounded (Recognition.wave 0) v :=
      (rotationSpectrum_stone x i).1 0 v
    _ = _ := by rw [waveZero, boundedOne]

private theorem sector_rotation_square_le {n : ℕ} {v : x.H.E} (i : Axis)
    {f : Sector n} (hf : x.F.wave n v =ᵐ[volume] f)
    (hsmooth : ∀ σ, ContDiff ℝ 1 (fun k : Shell n => f k σ)) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, let u := planeRotation x i t v - v
      (sectorInner (x.F.wave n u) (x.F.wave n u)).re ≤ C * ‖t‖ ^ 2 := by
  obtain ⟨r, K, hK, hzero⟩ := rotatedRep_lipschitz i hsmooth hc
  let A := Metric.closedBall (0 : Shell n) r
  have hAc : IsCompact A := isCompact_closedBall _ _
  let C := (volume : Measure (Shell n)).real A * (K : ℝ) ^ 2
  refine ⟨∑ _ : Spins n, C, fun t ht => ?_⟩
  let u := planeRotation x i t v - v
  change (sectorInner (x.F.wave n u) (x.F.wave n u)).re ≤ _
  have h0 := wave_rotatedRep i 0 hf
  rw [planeRotation_zero] at h0
  have hWave : x.F.wave n u =ᵐ[volume]
      fun k => rotatedRep i f (t, k) - rotatedRep i f (0, k) := by
    filter_upwards [wave_sub_ae n (planeRotation x i t v) v, wave_rotatedRep i t hf, h0]
      with k hk ht h0
    change x.F.wave n (planeRotation x i t v - v) k = _
    rw [hk, Pi.sub_apply, ht, h0]
  rw [sector_square, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro σ _
  let g : Shell n → ℝ := A.indicator (fun _ => ((K : ℝ) * ‖t‖) ^ 2)
  have hg : Integrable g :=
    (integrableOn_const hAc.measure_ne_top).integrable_indicator hAc.measurableSet
  have hbound : ∀ᵐ k ∂volume, ‖x.F.wave n u k σ‖ ^ 2 ≤ g k := by
    filter_upwards [hWave] with k hk
    by_cases ha : k ∈ A
    · rw [hk, Pi.sub_apply, show g k = ((K : ℝ) * ‖t‖) ^ 2 from indicator_of_mem ha _]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK t ht k ha σ) 2
    · simp only [hk, hzero t k ha, hzero 0 k ha, sub_self, Pi.zero_apply,
        norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), g, indicator_of_notMem ha, le_refl]
  calc
    _ ≤ ∫ k, g k := integral_mono_ae (sqInt ((x.F.valid n u).1 σ)) hg hbound
    _ = C * ‖t‖ ^ 2 := by
      dsimp only [g]
      rw [integral_indicator hAc.measurableSet, setIntegral_const, smul_eq_mul]
      dsimp only [C]
      ring

private theorem packet_rotation_square_le {v : x.H.E} (hv : finitePacket x v) (i : Axis) :
    ∃ C : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, ‖planeRotation x i t v - v‖ ^ 2 ≤ C * ‖t‖ ^ 2 := by
  obtain ⟨N, hN, hSector⟩ := hv
  choose f hf hsmooth hc _ using hSector
  choose C hC using fun n => sector_rotation_square_le i (hf n) (fun σ => hsmooth n σ 1) (hc n)
  let I := Finset.range (N + 1)
  refine ⟨∑ n ∈ I, C n, fun t ht => ?_⟩
  let u := planeRotation x i t v - v
  have hs : HasSum (fun n => (sectorInner (x.F.wave n u) (x.F.wave n u)).re) (‖u‖ ^ 2) := by
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      using Complex.hasSum_re (x.F.inner u u)
  have hzero (n : ℕ) (hn : n ∉ I) : (sectorInner (x.F.wave n u) (x.F.wave n u)).re = 0 := by
    have hn' : ¬ (n : ℝ) ≤ N := by
      have hn'' : ¬ n ≤ N := fun hn'' => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hn''))
      exact_mod_cast hn''
    have hvz : x.F.wave n v =ᵐ[volume] 0 := by
      filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n v] with k hk
      simpa only [hN, mem_Iic, ite_eq_right hn', Pi.zero_apply] using hk
    have hu : x.F.wave n u =ᵐ[volume] 0 := by
      filter_upwards [wave_sub_ae n (planeRotation x i t v) v, wave_rotatedRep i t hvz, hvz]
        with k hk hr hvz
      change x.F.wave n u k = 0
      rw [hk]
      rw [Pi.sub_apply, hr, hvz]
      funext σ
      simp [rotatedRep, spinMix]
    rw [sectorInner_congr hu hu]
    simp [sectorInner]
  change ‖u‖ ^ 2 ≤ _
  rw [← hs.tsum_eq, tsum_eq_sum hzero, Finset.sum_mul]
  exact Finset.sum_le_sum fun n _ => hC n t ht

/-- A smooth finite-packet column has the three actual plane-rotation
Stone graphs, with all graph values taken on that same column. -/
theorem finitePacket_rotation_graphs {v : x.H.E} (hv : finitePacket x v) :
    ∃ w : Axis → x.H.E, ∀ i, Graph (rotationSpectrum x i).operator v (w i) := by
  have h (i : Axis) : ∃ w, Graph (rotationSpectrum x i).operator v w := by
    obtain ⟨C, hC⟩ := packet_rotation_square_le hv i
    have hn : Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ‖t⁻¹ • (planeRotation x i t v - v)‖ ^ 2 ≤ C := by
      filter_upwards [hn, self_mem_nhdsWithin] with t ht ht₀
      have hne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr (show t ≠ 0 from ht₀)
      rw [norm_smul, norm_inv, mul_pow]
      calc
        _ ≤ (‖t‖⁻¹) ^ 2 * (C * ‖t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hC t ht) (sq_nonneg _)
        _ = C := by field_simp [hne]
    have hd : v ∈ (rotationSpectrum x i).operator.domain :=
      (derivativeDomain (rotationSpectrum x i) (rotationSpectrum_stone x i).1 v).mpr
        ⟨C, he.frequently⟩
    exact ⟨_, hd, rfl⟩
  choose w hw using h
  exact ⟨w, hw⟩

end QG.Scalar.Measurements.Laboratory
