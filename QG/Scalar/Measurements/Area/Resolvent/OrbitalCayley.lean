import QG.Scalar.Measurements.Area.Traces.Modes
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The log-frequency Cayley factors preserve the unweighted complex Gram
and act boundedly on the half-energy graph. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private scaledFrequencyDilation from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private positiveTime logShift_toLp_ae StrongUnitaryGroup.resolvent_integrable
  from QG.Scalar.Measurements.Area.Multipoles.DilationGram

private def halfWeight (u : ℝ) : ℂ := (Real.exp (u / 2) : ℂ)

/-- Closed graph of multiplication by the physical half-energy weight
in log frequency, up to a constant independent of frequency. -/
def logHalfGraph : Submodule ℂ (LogFrequencyL2 × LogFrequencyL2) where
  carrier := {z | (z.2 : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * z.1 u}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ (2 : ℝ≥0∞) volume] with u hu
    change (0 : LogFrequencyL2) u = halfWeight u * (0 : LogFrequencyL2) u
    rw [hu, Pi.zero_apply, mul_zero]
  add_mem' := by
    rintro ⟨x,y⟩ ⟨v,w⟩ hx hy
    change ((y+w : LogFrequencyL2) : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * (x+v) u
    change (y : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * x u at hx
    change (w : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * v u at hy
    filter_upwards [Lp.coeFn_add x v, Lp.coeFn_add y w, hx, hy] with u ha hb hc hd
    rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd, mul_add]
  smul_mem' := by
    rintro z ⟨x,y⟩ h
    change ((z • y : LogFrequencyL2) : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * (z • x : LogFrequencyL2) u
    change (y : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * x u at h
    filter_upwards [Lp.coeFn_smul z x, Lp.coeFn_smul z y, h] with u ha hb hc
    rw [ha, hb, Pi.smul_apply, Pi.smul_apply, hc, smul_eq_mul, smul_eq_mul]
    ring

theorem logHalfGraph_isClosed : IsClosed (logHalfGraph : Set (LogFrequencyL2 × LogFrequencyL2)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z x hz ht
  obtain ⟨n,hn,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp
    (continuous_fst.continuousAt.tendsto.comp ht)).exists_seq_tendsto_ae
  obtain ⟨m,hm,h₂⟩ := ((tendstoInMeasure_of_tendsto_Lp
    (continuous_snd.continuousAt.tendsto.comp ht)).comp hn.tendsto_atTop).exists_seq_tendsto_ae
  have he (i : ℕ) : ((z (n (m i))).2 : ℝ → ℂ) =ᵐ[volume]
      fun u => halfWeight u * (z (n (m i))).1 u := hz _
  change (x.2 : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * x.1 u
  filter_upwards [h₁,h₂,ae_all_iff.2 he] with u hu hv hEq
  exact tendsto_nhds_unique hv
    ((tendsto_const_nhds.mul (hu.comp hm.tendsto_atTop)).congr fun i => (hEq i).symm)

private theorem logShift_ae (x : LogFrequencyL2) (s : ℝ) :
    positiveFrequencyDilation.action s x =ᵐ[volume] fun u => x (u-s) := by
  let hx := Lp.memLp x
  have he : hx.toLp x = x := Lp.toLp_coeFn x hx
  simpa only [he] using logShift_toLp_ae hx s

private theorem logHalfGraph_shift {x y : LogFrequencyL2} (h : (x,y) ∈ logHalfGraph) (s : ℝ) :
    (positiveFrequencyDilation.action s x,
      (Real.exp (s/2) : ℂ) • positiveFrequencyDilation.action s y) ∈ logHalfGraph := by
  let T := positiveFrequencyDilation.action s
  have he : (y : ℝ → ℂ) =ᵐ[volume] fun u => halfWeight u * x u := h
  have hm : MeasurePreserving (fun u : ℝ => u-s) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume (-s)
  have he' := hm.quasiMeasurePreserving.ae_eq_comp he
  change (((Real.exp (s/2) : ℂ) • T y : LogFrequencyL2) : ℝ → ℂ) =ᵐ[volume]
    fun u => halfWeight u * T x u
  filter_upwards [logShift_ae x s, logShift_ae y s, Lp.coeFn_smul (Real.exp (s/2) : ℂ) (T y), he']
    with u hx hy hsm hshift
  change T x u = _ at hx
  change T y u = _ at hy
  change y (u-s) = halfWeight (u-s) * x (u-s) at hshift
  rw [hsm, Pi.smul_apply, smul_eq_mul, hx, hy, hshift, ← mul_assoc]
  unfold halfWeight
  rw [← Complex.ofReal_mul, ← Real.exp_add, show s/2+(u-s)/2 = u/2 by ring]

private theorem logHalfGraph_integral {F G : ℝ → LogFrequencyL2}
    (hF : Continuous F) (hG : Continuous G)
    (hiF : Integrable F positiveTime) (hiG : Integrable G positiveTime)
    (h : ∀ t, (F t,G t) ∈ logHalfGraph) :
    (∫ t, F t ∂positiveTime, ∫ t, G t ∂positiveTime) ∈ logHalfGraph := by
  let f (t : ℝ) : logHalfGraph := ⟨(F t,G t), h t⟩
  have hf : Integrable f positiveTime := by
    exact ⟨((hF.prodMk hG).subtype_mk h).aestronglyMeasurable, (hiF.prodMk hiG).hasFiniteIntegral⟩
  let _ : CompleteSpace logHalfGraph := logHalfGraph_isClosed.completeSpace_coe
  rw [← integral_pair hiF hiG]
  have hh := (logHalfGraph.subtypeL.integral_comp_comm hf).symm
  change (↑(∫ t, f t ∂positiveTime) : LogFrequencyL2 × LogFrequencyL2) =
    (∫ t, (F t,G t) ∂positiveTime) at hh
  rw [← hh]
  exact (∫ t, f t ∂positiveTime).property

/-- The complex log-frequency Cayley factor from the marked radial inverse. -/
def logCayley (a : ℝ) : LogFrequencyL2 →ₗᵢ[ℂ] LogFrequencyL2 where
  toFun := (scaledFrequencyDilation a).cayley
  map_add' x y := by
    unfold StrongUnitaryGroup.cayley StrongUnitaryGroup.resolvent
    simp_rw [map_add, smul_add]
    have hx : Integrable (fun t => (Real.exp (-t) : ℂ) • (scaledFrequencyDilation a).action t x)
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
      StrongUnitaryGroup.resolvent_integrable (scaledFrequencyDilation a) x
    have hy : Integrable (fun t => (Real.exp (-t) : ℂ) • (scaledFrequencyDilation a).action t y)
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
      StrongUnitaryGroup.resolvent_integrable (scaledFrequencyDilation a) y
    let F (t : ℝ) := (Real.exp (-t) : ℂ) • (scaledFrequencyDilation a).action t x
    let G (t : ℝ) := (Real.exp (-t) : ℂ) • (scaledFrequencyDilation a).action t y
    change x + y - (2 : ℂ) • (∫ t, F t + G t ∂positiveTime) =
      (x - (2 : ℂ) • (∫ t, F t ∂positiveTime)) + (y - (2 : ℂ) • (∫ t, G t ∂positiveTime))
    rw [integral_add (f := F) (g := G) hx hy]
    module
  map_smul' r x := by
    unfold StrongUnitaryGroup.cayley StrongUnitaryGroup.resolvent
    simp only [map_smul]
    simp_rw [smul_comm (_ : ℂ) r, integral_smul]
    change r • x - (2 : ℂ) • (r • _) = r • (x - (2 : ℂ) • _)
    module
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hi := congrArg Complex.re ((scaledFrequencyDilation a).cayley_inner x x)
    change ‖(scaledFrequencyDilation a).cayley x‖^2 = ‖x‖^2
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).trans
      (hi.trans (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm)

private def weightedKernel (a : ℝ) (y : LogFrequencyL2) (t : ℝ) : LogFrequencyL2 :=
  (Real.exp (-(1-1/(2*a))*t) : ℂ) • positiveFrequencyDilation.action (t/a) y

private theorem weightedKernel_continuous (a : ℝ) (y : LogFrequencyL2) : Continuous (weightedKernel a y) := by
  exact (by fun_prop : Continuous fun t : ℝ => (Real.exp (-(1-1/(2*a))*t) : ℂ)).smul
    ((positiveFrequencyDilation.continuous_orbit y).comp (continuous_id.div_const a))

private theorem weightedKernel_norm (a : ℝ) (y : LogFrequencyL2) (t : ℝ) :
    ‖weightedKernel a y t‖ = Real.exp (-(1-1/(2*a))*t) * ‖y‖ := by
  rw [weightedKernel, norm_smul, (positiveFrequencyDilation.action _).norm_map,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

set_option maxHeartbeats 1000000 in
/-- A single factor costs at most `(2a+1)/(2a-1)` in half-energy norm. -/
theorem logCayley_halfGraph {a : ℝ} (ha : 1 ≤ a) {x y : LogFrequencyL2}
    (h : (x,y) ∈ logHalfGraph) :
    ∃ z, (logCayley a x,z) ∈ logHalfGraph ∧ ‖z‖ ≤ (2*a+1)/(2*a-1)*‖y‖ := by
  let F (t : ℝ) := (Real.exp (-t) : ℂ) • (scaledFrequencyDilation a).action t x
  let G := weightedKernel a y
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let β := 1-1/(2*a)
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one (by positivity)).2 (by linarith))
  have hF : Continuous F := (by fun_prop : Continuous fun t : ℝ => (Real.exp (-t) : ℂ)).smul
    ((scaledFrequencyDilation a).continuous_orbit x)
  have hiF : Integrable F positiveTime := StrongUnitaryGroup.resolvent_integrable
    (scaledFrequencyDilation a) x
  have hiG : Integrable G positiveTime := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0).mul_const ‖y‖).mono'
      (weightedKernel_continuous a y).aestronglyMeasurable
    exact ae_of_all _ fun t => (weightedKernel_norm a y t).le
  have hpair (t : ℝ) : (F t,G t) ∈ logHalfGraph := by
    have hh := logHalfGraph.smul_mem (Real.exp (-t) : ℂ) (logHalfGraph_shift h (t/a))
    change (F t, (Real.exp (-t) : ℂ) • (Real.exp (t/a/2) : ℂ) •
      positiveFrequencyDilation.action (t/a) y) ∈ logHalfGraph at hh
    have he : -t + t/a/2 = -(1-1/(2*a))*t := by field_simp [ha₀.ne']; ring
    simpa only [G, weightedKernel, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, he] using hh
  have hint := logHalfGraph_integral hF (weightedKernel_continuous a y) hiF hiG hpair
  refine ⟨y-(2 : ℂ) • ∫ t, G t ∂positiveTime,
    logHalfGraph.sub_mem h (logHalfGraph.smul_mem (2 : ℂ) hint), ?_⟩
  let J (t : ℝ) := (Real.exp (-t) : ℂ) • (scaledFrequencyDilation a).action t y
  have hiJ : Integrable J positiveTime := StrongUnitaryGroup.resolvent_integrable
    (scaledFrequencyDilation a) y
  have hβle : β ≤ 1 := sub_le_self _ (by positivity)
  have hNorm (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ‖G t-J t‖ = (Real.exp (-β*t)-Real.exp (-t))*‖y‖ := by
    change 0 < t at ht
    have he : Real.exp (-t) ≤ Real.exp (-β*t) := Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hβle ht.le])
    change ‖(Real.exp (-β*t) : ℂ) • positiveFrequencyDilation.action (t/a) y -
      (Real.exp (-t) : ℂ) • positiveFrequencyDilation.action (t/a) y‖ = _
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr he), (positiveFrequencyDilation.action _).norm_map]
  have hg : ‖(∫ t, G t ∂positiveTime)-(∫ t, J t ∂positiveTime)‖ ≤ (β⁻¹-1)*‖y‖ := by
    rw [← integral_sub hiG hiJ]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [setIntegral_congr_fun measurableSet_Ioi hNorm, integral_mul_const,
      integral_sub (integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0)
        (by simpa only [neg_one_mul, IntegrableOn] using
          integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0),
      integral_exp_mul_Ioi (neg_neg_of_pos hβ)]
    have hz := integral_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) (0:ℝ)
    rw [show (∫ t in Ioi (0 : ℝ), Real.exp (-t)) = 1 by simpa using hz]
    simp
  calc
    _ = ‖logCayley a y - (2 : ℂ) • ((∫ t, G t ∂positiveTime)-(∫ t, J t ∂positiveTime))‖ := by
      congr 1
      change y-(2 : ℂ) • (∫ t, G t ∂positiveTime) =
        y-(2 : ℂ) • (∫ t, J t ∂positiveTime) -
          (2 : ℂ) • ((∫ t, G t ∂positiveTime)-(∫ t, J t ∂positiveTime))
      module
    _ ≤ ‖y‖ + 2*‖(∫ t, G t ∂positiveTime)-(∫ t, J t ∂positiveTime)‖ := by
      simpa only [(logCayley a).norm_map, norm_smul, Complex.norm_ofNat] using
        norm_sub_le (logCayley a y) ((2 : ℂ) • ((∫ t, G t ∂positiveTime)-(∫ t, J t ∂positiveTime)))
    _ ≤ ‖y‖ + 2*((β⁻¹-1)*‖y‖) := by gcongr
    _ = _ := by
      have hh : β⁻¹-1 = 1/(2*a-1) := by
        dsimp [β]
        field_simp [ha₀.ne', show 2*a-1 ≠ 0 by linarith]; ring
      rw [hh]
      field_simp [show 2*a-1 ≠ 0 by linarith]
      ring

/-- The descending product with rates `m+n,…,m+1`, in the marked order. -/
def logCayleyProduct (m : ℕ) : ℕ → LogFrequencyL2 →ₗᵢ[ℂ] LogFrequencyL2
  | 0 => LinearIsometry.id
  | n+1 => (logCayleyProduct m n).comp (logCayley ((m:ℝ)+n+1))

theorem logCayleyProduct_halfGraph (m n : ℕ) {x y : LogFrequencyL2}
    (h : (x,y) ∈ logHalfGraph) :
    ∃ z, (logCayleyProduct m n x,z) ∈ logHalfGraph ∧ ‖z‖ ≤
      (2*((m:ℝ)+n)+1)/(2*(m:ℝ)+1)*‖y‖ := by
  induction n generalizing x y with
  | zero => exact ⟨y,h,by simp [show (2:ℝ)*m+1 ≠ 0 by positivity]⟩
  | succ n ih =>
    let a : ℝ := (m:ℝ)+n+1
    have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨v,hv,hvn⟩ := logCayley_halfGraph ha h
    obtain ⟨z,hz,hzn⟩ := ih hv
    refine ⟨z,hz,hzn.trans ?_⟩
    calc
      _ ≤ (2*((m:ℝ)+n)+1)/(2*(m:ℝ)+1)*((2*a+1)/(2*a-1)*‖y‖) := by gcongr
      _ = _ := by
        push_cast
        have hm : (2:ℝ)*m+1 ≠ 0 := by positivity
        have hs : 2*((m:ℝ)+n+1)-1 ≠ 0 := by dsimp [a] at ha; linarith
        dsimp [a]
        field_simp [hm,hs]
        ring

end QG.Scalar.Measurements.Area.Resolvent
