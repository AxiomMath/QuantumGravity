import QG.Scalar.Measurements.Stations.Cells.StationRadialData
import QG.Scalar.Measurements.Stations.Cells.StationRadialTime
import QG.Scalar.Measurements.Stations.Cells.StationRadialExponential
import QG.Scalar.Measurements.Stations.Cells.StationRadialFamily

/-! The advanced integral equation with the regular part of the potential. -/

noncomputable section

open Set BoundedContinuousFunction
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem stationRadial_slices {d : ℕ} {f : ℝ × ℝ → ℝ}
    {g : ℝ → ((ℝ × ℝ) →ᵇ ℝ)} (hg : ContDiff ℝ (↑d : WithTop ℕ∞) g)
    (he : ∀ s x : ℝ, f (s,x) = g s (0,x)) (x : ℝ) :
    ContDiff ℝ (↑d : WithTop ℕ∞) (fun s => f (s,x)) := by
  rw [show (fun s => f (s,x)) = (evalCLM ℝ ((0:ℝ),x)) ∘ g from funext fun s => he s x]
  exact (evalCLM ℝ ((0:ℝ),x)).contDiff.comp hg

/-- The solution at a fixed harmonic is the unweighted integral of
the compact effective source h. Its prescribed time derivatives are
obtained by integrating the derivatives of h. The norm of the resolvent
may depend on the harmonic. -/
theorem stationRadialSolve {P : ℝ → ℝ} (hP : Continuous P) {R T b : ℝ}
    (hR : 0 < R) (hT : 0 < T) {d : ℕ} {f q : ℝ × ℝ → ℝ}
    (hf : StationRadialData d f) (hq : StationRadialData d q)
    (hs : ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → f p = 0) :
    ∃ h : ℝ × ℝ → ℝ, StationRadialData d h ∧
      (∀ p, h p = f p - q p * stationRadialIntegral P R T 0 h p) ∧
      (∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → h p = 0) ∧
      (∀ x : ℝ, ContDiff ℝ (↑d : WithTop ℕ∞) (fun s => stationRadialIntegral P R T 0 h (s,x))) ∧
      ∀ j ≤ d, Continuous (stationWaveTime (stationRadialIntegral P R T 0 h) j) ∧
        stationWaveTime (stationRadialIntegral P R T 0 h) j =
          stationRadialIntegral P R T 0 (stationWaveTime h j) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hP.abs.continuousOn
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |P s| ≤ C := hC ⟨s,hs,rfl⟩
  have hC₀ := (abs_nonneg _).trans (hb 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨Q,hQ,hQ'⟩ := stationRadialTranslate hq.jets hq.derivative
  simp only [stationWaveTime,iteratedDeriv_zero] at hQ'
  have hQs (s) (p : ℝ × ℝ) : Q s p = Q 0 (p.1+s,p.2) := by simp only [hQ',add_zero]
  have hQle (s) : ‖Q s‖ ≤ ‖Q 0‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => ?_
    rw [hQs]
    exact (Q 0).norm_coe_le_norm _
  let L := 1 + ‖Q 0‖ * (R*C)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨A,hA,hA'⟩ := stationRadialOperator hR hT hL hC₀ hP hb
  have hSmall (s) : ‖Q s‖ * ‖A‖ < 1 := by
    refine (mul_le_mul (hQle s) hA (norm_nonneg A) (norm_nonneg (Q 0))).trans_lt ?_
    rw [← mul_div_assoc,div_lt_one hL]
    exact lt_add_of_pos_left _ zero_lt_one
  obtain ⟨F,hF,hF'⟩ := stationRadialExponential hf.jets hf.derivative L
  simp only [stationWaveTime,iteratedDeriv_zero] at hF'
  let S := {p : ℝ × ℝ | b ≤ p.1 + stationRadialRadius R p.2}
  have hS (p) (hp : p ∈ S) : F 0 p = 0 := by simp only [hF',add_zero,Prod.eta,hs p hp,mul_zero]
  have hAS (g : (ℝ × ℝ) →ᵇ ℝ) (hg : ∀ p ∈ S, g p = 0) (p) (hp : p ∈ S) : A g p = 0 := by
    rw [hA']
    exact stationRadialIntegral_support hR hT g hg p hp
  obtain ⟨z,hz,hEq,hShift,hzS⟩ := stationRadialFamily A F Q hF hQ hSmall
    (fun _ _ => by simp only [hF',add_zero]) hQs
    (fun s g k he p => by rw [hA',hA']; exact stationRadialIntegral_shift P R T L s g k he p)
    S hS hAS
  let h (p : ℝ × ℝ) := Real.exp (-L*p.1) * z 0 p
  let g (s : ℝ) := Real.exp (-L*s) • z s
  have hg : ContDiff ℝ (↑d : WithTop ℕ∞) g :=
    (contDiff_const.mul contDiff_id).exp.smul hz
  have ht (s : ℝ) (p : ℝ × ℝ) : h (p.1+s,p.2) = Real.exp (-L*p.1) * g s p := by
    change Real.exp (-L*(p.1+s)) * z 0 (p.1+s,p.2) =
      Real.exp (-L*p.1) * (Real.exp (-L*s) * z s p)
    rw [hShift s p,mul_add,Real.exp_add,mul_assoc]
  have hData (p) : h p = f p - q p * stationRadialIntegral P R T 0 h p := by
    have heq : z 0 p = F 0 p - Q 0 p * A (z 0) p :=
      congrArg (fun k : (ℝ × ℝ) →ᵇ ℝ => k p) hEq
    simp only [hF',hQ',add_zero,Prod.eta,hA'] at heq
    rw [stationRadialIntegral_unweight P R T L (z 0) h (fun _ => rfl)]
    unfold h
    rw [heq,mul_sub,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]
    ring
  have hCompact : HasCompactSupport h := by
    refine HasCompactSupport.intro (hf.compact.union hq.compact) fun p hp => ?_
    obtain ⟨hpf,hpq⟩ := not_or.mp hp
    rw [hData,image_eq_zero_of_notMem_tsupport hpf,image_eq_zero_of_notMem_tsupport hpq,
      zero_mul,sub_zero]
  have hTime := stationRadialIntegral_time A hA' g hg ht
  have hBase (s x : ℝ) : h (s,x) = g s (0,x) := by
    simpa only [zero_add,mul_zero,Real.exp_zero,one_mul] using ht s (0,x)
  refine ⟨h,⟨hCompact,fun j hj => (hTime j hj).1,stationRadial_slices hg hBase⟩,
    hData,?_,?_,fun j hj => (hTime j hj).2⟩
  · intro p hp
    exact mul_eq_zero_of_right _ (hzS p hp)
  · refine stationRadial_slices (g := fun s => A (g s)) (A.contDiff.comp hg) ?_
    intro s x
    have hShift' := stationRadialIntegral_shift P R T 0 s (fun p => h (p.1+s,p.2)) h
      (fun _ => rfl) (0,x)
    rw [stationRadialIntegral_unweight P R T L (g s) _ (ht s)] at hShift'
    simpa only [hA',zero_add,mul_zero,Real.exp_zero,one_mul] using hShift'.symm

end QG.Scalar.Measurements.Stations
