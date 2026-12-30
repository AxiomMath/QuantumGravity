import QG.Scalar.Scattering.Collision.Mixed.BoundedSignedDuhamelDerivative
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Higher parameter derivatives of the bounded signed exponential. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering

open private exponential_intertwining_duhamel continuous_exp_time
  from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel
open private eventually_norm_le_on_compact_time
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedChartDuhamel

private theorem timeJet_of_joint_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set ℝ} (hS : IsOpen S) (n : ℕ)
    (F : ℝ × ℝ → E) (hF : ContDiffOn ℝ n F (Prod.fst ⁻¹' S))
    (x t : ℝ) (hx : x ∈ S) :
    Continuous (fun s => iteratedDeriv n (fun y => F (y,s)) x) ∧
    iteratedDeriv n (fun y => ∫ s in 0..t, F (y,s)) x =
      ∫ s in 0..t, iteratedDeriv n (fun y => F (y,s)) x := by
  induction n generalizing F with
  | zero =>
    simp only [iteratedDeriv_zero]
    refine ⟨continuous_iff_continuousAt.mpr (fun s => ?_),trivial⟩
    have hV : IsOpen (Prod.fst ⁻¹' S : Set (ℝ × ℝ)) := hS.preimage continuous_fst
    exact ((hF.contDiffAt (hV.mem_nhds hx)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt)
  | succ n ih =>
    let V : Set (ℝ × ℝ) := Prod.fst ⁻¹' S
    have hV : IsOpen V := hS.preimage continuous_fst
    let g (p : ℝ × ℝ) := fderiv ℝ F p (1,0)
    have hg : ContDiffOn ℝ n g V :=
      (hF.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
    have hd (y : ℝ) (hy : y ∈ S) (s : ℝ) : HasDerivAt (fun z => F (z,s)) (g (y,s)) y := by
      have hD : HasFDerivAt F (fderiv ℝ F (y,s)) (y,s) :=
        ((hF.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have hp : HasDerivAt (fun z : ℝ => (z,s)) (1,0) y :=
        (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
      exact hD.comp_hasDerivAt y hp
    have hFtime (y : ℝ) (hy : y ∈ S) : Continuous (fun s : ℝ => F (y,s)) := by
      apply continuous_iff_continuousAt.mpr
      intro s
      exact ((hF.contDiffAt (hV.mem_nhds hy)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt)
    have hgtime (y : ℝ) (hy : y ∈ S) : Continuous (fun s : ℝ => g (y,s)) := by
      apply continuous_iff_continuousAt.mpr
      intro s
      exact ((hg.contDiffAt (hV.mem_nhds hy)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt)
    have hInt (y : ℝ) (hy : y ∈ S) :
        HasDerivAt (fun z => ∫ s in 0..t, F (z,s)) (∫ s in 0..t, g (y,s)) y := by
      obtain ⟨C,_,hB⟩ := eventually_norm_le_on_compact_time
        (f := fun z s => g (z,s)) (K := uIcc 0 t) isCompact_uIcc (hgtime y hy)
        (fun s _ => (hg.contDiffAt (hV.mem_nhds hy)).continuousAt)
      let W := S ∩ {z | ∀ s ∈ uIcc 0 t, ‖g (z,s)‖ ≤ C}
      have hW : W ∈ 𝓝 y := inter_mem (hS.mem_nhds hy) hB
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (F := fun z s => F (z,s)) (F' := fun z s => g (z,s))
        (bound := fun _ => C) hW ?_ ((hFtime y hy).intervalIntegrable 0 t)
        (hgtime y hy).aestronglyMeasurable ?_ (continuous_const.intervalIntegrable 0 t) ?_).2
      · exact (show ∀ᶠ z in 𝓝 y, z ∈ S from hS.mem_nhds hy).mono
          (fun z hz => (hFtime z hz).aestronglyMeasurable)
      · exact ae_of_all _ fun s hs z hz => hz.2 s (uIoc_subset_uIcc hs)
      · exact ae_of_all _ fun s _ z hz => hd z hz.1 s
    have he : deriv (fun y => ∫ s in 0..t, F (y,s)) =ᶠ[𝓝 x]
        fun y => ∫ s in 0..t, g (y,s) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => (hInt y hy).deriv
    have hTime : (fun s => iteratedDeriv (n+1) (fun y => F (y,s)) x) =
        fun s => iteratedDeriv n (fun y => g (y,s)) x := by
      funext s
      rw [iteratedDeriv_succ']
      exact Filter.EventuallyEq.iteratedDeriv_eq n
        ((show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => (hd y hy s).deriv)
    obtain ⟨hC,hI⟩ := ih g hg
    rw [hTime]
    exact ⟨hC,by rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, hI]⟩

private theorem contDiff_banach_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (n : ℕ) :
    ContDiff ℝ n (exp : B → B) :=
  (show AnalyticOnNhd ℝ (exp : B → B) univ from fun z _ => exp_analytic z).contDiff

/-- The parameter derivative of a bounded exponential is continuous in
signed time through each prescribed finite order. -/
theorem continuous_iteratedDeriv_bounded_exp_time {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {K : ℝ → B} {x : ℝ} {j : ℕ} (hK : ContDiffAt ℝ j K x) :
    Continuous (fun s : ℝ => iteratedDeriv j (fun y => exp (s • K y)) x) := by
  obtain ⟨W,hW,hKW⟩ := hK.contDiffOn le_rfl (by simp)
  obtain ⟨S,hSW,hS,hx⟩ := mem_nhds_iff.mp hW
  have hK' : ContDiffOn ℝ j (fun p : ℝ × ℝ => K p.1) (Prod.fst ⁻¹' S) :=
    (hKW.mono hSW).comp contDiff_fst.contDiffOn (fun _ hp => hp)
  have hU : ContDiffOn ℝ j (fun p : ℝ × ℝ => exp (p.2 • K p.1)) (Prod.fst ⁻¹' S) :=
    (contDiff_banach_exp j).comp_contDiffOn (contDiff_snd.contDiffOn.smul hK')
  exact (timeJet_of_joint_contDiff hS j _ hU x 0 hx).1

set_option maxHeartbeats 1200000 in
/-- Higher log jets of a bounded exponential on its original oriented
time interval. The left propagation is undifferentiated, and every
summand has a positive-order generator jet. -/
theorem iteratedDeriv_bounded_signed_duhamel {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {K : ℝ → B} {x : ℝ} {j : ℕ} (hj : 0 < j)
    (hK : ContDiffAt ℝ j K x) (t : ℝ) :
    iteratedDeriv j (fun y => exp (t • K y)) x =
      ∫ s in 0..t, exp ((t-s) • K x) *
        (∑ l ∈ (Finset.range (j+1)).erase 0,
          j.choose l • (iteratedDeriv l K x * iteratedDeriv (j-l) (fun y => exp (s • K y)) x)) := by
  obtain ⟨W,hW,hKW⟩ := hK.contDiffOn le_rfl (by simp)
  obtain ⟨S,hSW,hS,hx⟩ := mem_nhds_iff.mp hW
  have hKS := hKW.mono hSW
  let U (p : ℝ × ℝ) : B := exp (p.2 • K p.1)
  let F (p : ℝ × ℝ) : B := (exp ((t-p.2) • K x)) * ((K p.1 - K x) * U p)
  have hK' : ContDiffOn ℝ j (fun p : ℝ × ℝ => K p.1) (Prod.fst ⁻¹' S) :=
    hKS.comp contDiff_fst.contDiffOn (fun _ hp => hp)
  have hU : ContDiffOn ℝ j U (Prod.fst ⁻¹' S) :=
    (contDiff_banach_exp j).comp_contDiffOn (contDiff_snd.contDiffOn.smul hK')
  have hLeft : ContDiff ℝ j (fun p : ℝ × ℝ => exp ((t-p.2) • K x)) :=
    (contDiff_banach_exp j).comp ((contDiff_const.sub contDiff_snd).smul contDiff_const)
  have hF : ContDiffOn ℝ j F (Prod.fst ⁻¹' S) :=
    hLeft.contDiffOn.mul ((hK'.sub contDiffOn_const).mul hU)
  have hDiff (y : ℝ) : exp (t • K y) - exp (t • K x) = ∫ s in 0..t, F (y,s) := by
    simpa only [one_mul,mul_one,F,U,mul_assoc] using
      exponential_intertwining_duhamel (K x) (K y) (1 : B) t
  have hUt (s : ℝ) : ContDiffAt ℝ j (fun y => exp (s • K y)) x :=
    (contDiff_banach_exp j).contDiffAt.comp x (hK.const_smul s)
  have hZ : ContDiffAt ℝ j (fun y => K y - K x) x := hK.sub contDiffAt_const
  have hEq : (fun y => exp (t • K y) - exp (t • K x)) =
      fun y => ∫ s in 0..t, F (y,s) := funext hDiff
  have hDeriv := congrFun (congrArg (iteratedDeriv j) hEq) x
  rw [iteratedDeriv_fun_sub (hUt t) contDiffAt_const, iteratedDeriv_const,
    ite_eq_right (Nat.ne_of_gt hj), sub_zero,
    (timeJet_of_joint_contDiff hS j F hF x t hx).2] at hDeriv
  refine hDeriv.trans (intervalIntegral.integral_congr fun s _ => ?_)
  change iteratedDeriv j (fun y => exp ((t-s) • K x) * ((K y - K x) * exp (s • K y))) x = _
  rw [iteratedDeriv_const_mul _ (hZ.mul (hUt s)), iteratedDeriv_fun_mul hZ (hUt s)]
  congr 1
  have hMem : 0 ∈ Finset.range (j+1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  let g (l : ℕ) := (j.choose l : B) * iteratedDeriv l (fun y => K y - K x) x *
    iteratedDeriv (j-l) (fun y => exp (s • K y)) x
  change (∑ l ∈ Finset.range (j+1), g l) = _
  rw [← Finset.sum_erase_add (Finset.range (j+1)) g hMem]
  simp only [g, iteratedDeriv_zero, sub_self, mul_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro l hl
  have hl₀ := (Finset.mem_erase.mp hl).1
  have hlJ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hl).2)
  rw [iteratedDeriv_fun_sub (hK.of_le (by exact_mod_cast hlJ)) contDiffAt_const,
    iteratedDeriv_const, ite_eq_right hl₀, sub_zero, nsmul_eq_mul, mul_assoc]

/-- The whole operator-valued Duhamel integrand is continuous in time. -/
theorem continuous_bounded_signed_duhamel_integrand {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {K : ℝ → B} {x : ℝ} {j : ℕ} (hK : ContDiffAt ℝ j K x) (t : ℝ) :
    Continuous (fun s : ℝ => exp ((t-s) • K x) *
      (∑ l ∈ (Finset.range (j+1)).erase 0,
        j.choose l • (iteratedDeriv l K x * iteratedDeriv (j-l) (fun y => exp (s • K y)) x))) := by
  apply ((continuous_exp_time (K x)).comp (continuous_const.sub continuous_id)).mul
  apply continuous_finsetSum
  intro l _
  simp only [nsmul_eq_mul]
  exact continuous_const.mul (continuous_const.mul
    (continuous_iteratedDeriv_bounded_exp_time (hK.of_le (by exact_mod_cast Nat.sub_le j l))))

/-- A continuous real-linear observation, such as applying the operator
to an input vector, commutes with the signed Duhamel jet formula. -/
theorem iteratedDeriv_bounded_signed_duhamel_map {B E : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : ℝ → B} {x : ℝ} {j : ℕ} (hj : 0 < j) (hK : ContDiffAt ℝ j K x)
    (L : B →L[ℝ] E) (t : ℝ) :
    iteratedDeriv j (fun y => L (exp (t • K y))) x =
      ∫ s in 0..t, L (exp ((t-s) • K x) *
        (∑ l ∈ (Finset.range (j+1)).erase 0,
          j.choose l • (iteratedDeriv l K x * iteratedDeriv (j-l) (fun y => exp (s • K y)) x))) := by
  have hU : ContDiffAt ℝ j (fun y => exp (t • K y)) x :=
    (contDiff_banach_exp j).contDiffAt.comp x (hK.const_smul t)
  have hL : iteratedDeriv j (L ∘ fun y => exp (t • K y)) x =
      L (iteratedDeriv j (fun y => exp (t • K y)) x) := by
    simp only [iteratedDeriv, L.iteratedFDeriv_comp_left hU (by simp : (j : WithTop ℕ∞) ≤ j)]
    rfl
  change iteratedDeriv j (L ∘ fun y => exp (t • K y)) x = _
  rw [hL, iteratedDeriv_bounded_signed_duhamel hj hK t,
    L.intervalIntegral_comp_comm ((continuous_bounded_signed_duhamel_integrand hK t).intervalIntegrable 0 t)]

end QG.Scalar.Scattering
