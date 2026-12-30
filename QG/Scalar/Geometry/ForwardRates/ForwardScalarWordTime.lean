import QG.Scalar.Geometry.ForwardRates.ForwardScalarWeakDerivative
import QG.Scalar.Geometry.ForwardRates.ForwardWordTime
import QG.Scalar.Geometry.ForwardRates.ForwardFourNativeADM
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakSlope

/-! Tested time slopes of the commuted scalar ADM rows. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical.BH.RegularFlow
open private scalarFreeRow scalarFreeRow_deriv from QG.Scalar.Geometry.ForwardRates.ForwardScalarWeakDerivative
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem forward_scalar_free_row_joint {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (q : Option Axis) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => scalarFreeRow f q p.1 p.2) (I ×ˢ univ) := by
  cases q with
  | none => exact ((hSlab.1 n).2.2 sc).2
  | some k =>
    apply contDiffOn_partialD_of_joint hI (n := n) (F := fun p => position (f p.1) sc p.2) _ k
    simpa only [← Nat.cast_succ] using ((hSlab.1 (n+1)).2.2 sc).1

/-- The scalar row read by the completed map has the uniform order-zero
bound of that map. All norms here use spatial Lebesgue measure. -/
theorem radial_forward_native_scalar_word_bound
    {ι : Type*} {F : ι → Phase → RadialEnergySlot 3 → RadialLinearL2}
    {n : ℕ} {R : ℝ} (hF : UniformFrechetBounds n (ball 0 R) F) :
    ∃ C ≥ (0 : ℝ), ∀ i p, p ∈ ball 0 R → ∀ y a, PhaseFourNativeADMRows (F i p) y a →
      ∀ (l : Σ m : Fin 4, Fin m.val → Axis) (q : Option Axis),
        let rate := spatialDerivative (scalarADMRow units y a q) (List.ofFn l.2)
        MemLp rate 2 volume ∧ lpNorm rate 2 volume ≤ C := by
  obtain ⟨C,hC,hBound⟩ := hF.bounds
  refine ⟨C,hC,fun i p hp y a hRead l q => ?_⟩
  let j : RadialEnergySlot 3 := ((l,sc),q)
  have hRep := (hRead l).1 q
  have hNorm := hBound i p hp 0 (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero] at hNorm
  refine ⟨(Lp.memLp (F i p j)).ae_eq hRep,?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hRep, ← Lp.norm_def]
  exact (norm_le_pi_norm (F i p) j).trans hNorm

/-- The ordered scalar momentum or configuration-gradient row on the
original slab has the tested derivative of its literal ADM rate. The
uniform rate bound also bounds nearby difference quotients by `C`. -/
theorem radial_forward_slab_scalar_word_slope
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {t : ℝ} (ht : K ∈ 𝓝 t) {y f : ℝ → Amp} {d C : ℝ} {solve : Solver}
    (hSlab : slab I y d f solve) (hC : 0 ≤ C)
    (l : Σ m : Fin 4, Fin m.val → Axis) (q : Option Axis)
    (hRate : ∀ s ∈ K,
      let rate := spatialDerivative (scalarADMRow units (f s) (solve s (f s)) q) (List.ofFn l.2)
      MemLp rate 2 volume ∧ lpNorm rate 2 volume ≤ C) :
    ∃ V : RadialLinearL2,
      (V : Function3) =ᵐ[volume]
        spatialDerivative (scalarADMRow units (f t) (solve t (f t)) q) (List.ofFn l.2) ∧
      RadialForwardWeakSlope
        (fun s => radialRawProfileCLM ((l,sc),q) (coordinates 3 (f s))) V t := by
  let U (s : ℝ) := radialRawProfileCLM ((l,sc),q) (coordinates 3 (f s))
  let F (s : ℝ) := spatialDerivative (scalarFreeRow f q s) (List.ofFn l.2)
  let D (s : ℝ) := spatialDerivative (scalarADMRow units (f s) (solve s (f s)) q) (List.ofFn l.2)
  have hADM (s : ℝ) : scalarADMRow units (f s) (solve s (f s)) q = forwardScalarNativeRate f solve q s := by
    cases q <;> rfl
  have hDer (s : ℝ) (hs : s ∈ I) (x : Space3) :
      HasDerivAt (fun r => F r x) (D s x) s := by
    dsimp only [D]
    rw [hADM s]
    exact forward_spatial_word_time_derivative hI (forward_scalar_free_row_joint hI hSlab q) hs
      (scalarFreeRow_deriv hI hSlab q s hs) (List.ofFn l.2) x
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ univ) :=
    forward_spatial_word_joint hI (forward_scalar_free_row_joint hI hSlab q) (List.ofFn l.2) 1
  have hCont : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (K ×ˢ univ) := by
    have hF' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun p : ℝ × Space3 => F p.1 p.2)
        (I ×ˢ univ) := by simpa only [zero_add] using hF
    refine ((contDiffOn_timeDeriv_of_joint hI (n := 0) hF').continuousOn.mono
      (prod_mono hKI (subset_refl univ))).congr ?_
    exact fun p hp => (hDer p.1 (hKI hp.1) p.2).deriv.symm
  have htK := mem_of_mem_nhds ht
  have hRow (s : ℝ) (hs : s ∈ K) : (U s : Function3) =ᵐ[volume] F s := by
    have hr := radial_raw_profile_clm_ae ((hSlab.2 s (hKI hs)).1.1) ((l,sc),q)
    cases q <;> simpa only [U,F,scalarFreeRow,rawRadialProfile,List.nil_append,List.append_nil,
      spatialDerivative,List.foldr_append,List.foldr_cons,List.foldr_nil] using hr
  have hSlope : ∀ᶠ s in 𝓝[≠] t, (slope U t s : Function3) =ᵐ[volume]
      fun x => slope (fun r => F r x) t s := by
    filter_upwards [nhdsWithin_le_nhds ht] with s hs
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (U s-U t),Lp.coeFn_sub (U s) (U t),
      hRow s hs,hRow t htK] with x hsm hsub hright hleft
    simpa only [Pi.smul_apply,Pi.sub_apply,hsub,hleft,hright,slope_def_module] using hsm
  refine ⟨(hRate t htK).1.toLp (D t),(hRate t htK).1.coeFn_toLp,⟨fun W => ?_, ⟨C,hC,?_⟩⟩⟩
  · apply hasDerivAt_iff_tendsto_slope.mpr
    apply (forward_l2_tested_time_slope hK hc ht (fun s hs => hDer s (hKI hs))
      hCont hC hRate (slope U t) hSlope W).congr'
    exact .of_forall fun s => by simp only [U,slope_def_module,map_smul,map_sub]
  · filter_upwards [nhdsWithin_le_nhds ht, self_mem_nhdsWithin (s := ({t}ᶜ : Set ℝ))] with s hs hn
    have hDiff := radial_slab_l2_increment_of_rate hI hc hKI hF hDer hC hRate htK hs
    have hRep := (Lp.coeFn_sub (U s) (U t)).trans ((hRow s hs).sub (hRow t htK))
    have hNorm : ‖U s-U t‖ ≤ C * |s-t| := by
      rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm]
      exact hDiff.2
    have hNe : |s-t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hn)
    change ‖slope U t s‖ ≤ C
    rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv]
    calc
      _ ≤ |s-t|⁻¹ * (C * |s-t|) := mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr (abs_nonneg _))
      _ = C := by field_simp

/-- An accepted-date germ supplies the scalar-row weak slope, with the
rate equal to the corresponding row of the completed map at the date. -/
theorem radial_forward_slab_scalar_word_slope_of_chart
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {ι : Type*} {F : ι → Phase → RadialEnergySlot 3 → RadialLinearL2}
    {n : ℕ} {R : ℝ} (hF : UniformFrechetBounds n (ball 0 R) F)
    (hGerm : ∀ᶠ s in 𝓝 t, ∃ i p, p ∈ ball 0 R ∧
      PhaseFourNativeADMRows (F i p) (f s) (solve s (f s)))
    {i : ι} {p : Phase} (hRead : PhaseFourNativeADMRows (F i p) (f t) (solve t (f t)))
    (l : Σ m : Fin 4, Fin m.val → Axis) (q : Option Axis) :
    RadialForwardWeakSlope (fun s => radialRawProfileCLM ((l,sc),q) (coordinates 3 (f s)))
      (F i p ((l,sc),q)) t := by
  have hLocal : {s | s ∈ I ∧ ∃ i p, p ∈ ball 0 R ∧
      PhaseFourNativeADMRows (F i p) (f s) (solve s (f s))} ∈ 𝓝 t := by
    filter_upwards [hI.mem_nhds ht, hGerm] with s hs hRead
    exact ⟨hs,hRead⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hLocal
  let K := Icc (t-ε/2) (t+ε/2)
  have hNear : K ⊆ ball t ε := by
    intro s hs
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC,hBound⟩ := radial_forward_native_scalar_word_bound hF
  obtain ⟨V,hV,hSlope⟩ := radial_forward_slab_scalar_word_slope hI isCompact_Icc
    (convex_Icc _ _) (fun s hs => (hBall (hNear hs)).1) hK hSlab hC l q (fun s hs => by
      obtain ⟨j,x,hx,hRep⟩ := (hBall (hNear hs)).2
      exact hBound j x hx (f s) (solve s (f s)) hRep l q)
  have hv : V = F i p ((l,sc),q) := Lp.ext (hV.trans ((hRead l).1 q).symm)
  rwa [hv] at hSlope

end QG.Scalar.Geometry.Dirichlet
