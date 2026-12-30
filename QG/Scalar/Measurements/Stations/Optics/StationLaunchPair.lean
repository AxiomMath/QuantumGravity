import QG.Scalar.Measurements.Stations.Optics.StationLaunchLift

/-! The physical source pairing for an odd polar density. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 1250000

private theorem launchContract_smul (r : ℝ) (A B : Tensor) :
    contract (r • A) B = r * contract A B := by
  simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- A single compact physical test realizes the two integrations for every
variation continuous on the chart over its support. -/
theorem stationLaunchPair {K U : Set QuotientPoint} {E : Set Space3}
    {q : QuotientPoint → QuotientPoint} (hK : IsCompact K) (hE : IsClosed E)
    (hU : IsOpen U) (hKU : K ⊆ U) (hinj : InjOn q U)
    (hq : ∀ a ∈ K, ContDiffAt ℝ ∞ q a)
    (hder : ∀ a ∈ K, Function.Bijective (fderiv ℝ q a))
    (hpos : ∀ a ∈ K, 0 < (q a).2)
    {g : Metric4}
    (hm : ∀ a ∈ K, ∀ n : Space3, ‖n‖ = 1 →
      ContDiffAt ℝ ∞ (fun p => massElement (g p)) (radialMap q a n) ∧
        0 < massElement (g (radialMap q a n)))
    {J : QuotientPoint × Space3 → Tensor} (hJ : ContDiff ℝ ∞ J)
    (hs : tsupport J ⊆ K ×ˢ E) (hsym : ∀ a n, (J (a,n)).IsSymm) :
    ∃ H : Metric4, MetricSource H ∧ tsupport H ⊆ stationLaunchImage q K E ∧
    ∀ h : Metric4, (∀ a ∈ K, ∀ n : Space3, ‖n‖ = 1 → ContinuousAt h (radialMap q a n)) →
    ∀ φ : Function4, sourcePair g (H,0) (h,φ) =
      ∫ a, ∫ n : Angle, contract (J (a,n.val)) (h (radialMap q a n.val)) ∂solid := by
  obtain ⟨H,hH,hSupp,hAt⟩ := stationLaunchLift hK hE hU hKU hinj hq hder hpos hm hJ hs hsym
  refine ⟨H,hH,hSupp,?_⟩
  intro h hh φ
  let F (p : Four) := contract (H p) (h p) * massElement (g p)
  have hz (p : Four) (hp : p ∉ tsupport H) : F p = 0 := by
    simp [F,image_eq_zero_of_notMem_tsupport hp,contract]
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ tsupport H
    · obtain ⟨a,ha,n,_,hn,rfl⟩ := hSupp hp
      refine ContinuousAt.mul ?_ (hm a ha n hn).1.continuousAt
      have hC : Continuous (fun d : Tensor × Tensor => contract d.1 d.2) := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        have he : Continuous (fun A : Tensor => A i j) := (continuous_apply j).comp (continuous_apply i)
        exact (he.comp continuous_fst).mul (he.comp continuous_snd)
      exact hC.continuousAt.comp ((hH.2.1 1).continuous.continuousAt.prodMk (hh a ha n hn))
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hp] with p' hp'
      exact (hz p' hp').symm
  have hzero (p : Four) (hp : (p.1,‖p.2‖) ∉ q '' K) : F p = 0 := by
    apply hz
    intro hmem
    obtain ⟨a,ha,n,_,hn,rfl⟩ := hSupp hmem
    apply hp
    refine ⟨a,ha,?_⟩
    simp [radialMap,norm_smul,hn,abs_of_pos (hpos a ha)]
  have hPolar := stationLaunchPolar hK (fun a ha => (hq a ha).differentiableAt (by simp))
    (hinj.mono hKU) hpos hF (HasCompactSupport.intro hH.1 hz) hzero
  simp only [sourcePair,Pi.zero_apply,zero_mul,add_zero]
  refine hPolar.trans ?_
  let G (a : QuotientPoint) :=
    ∫ n : Angle, contract (J (a,n.val)) (h (radialMap q a n.val)) ∂solid
  refine Eq.trans (b := ∫ a in K, G a) (setIntegral_congr_fun hK.measurableSet ?_) ?_
  · intro a ha
    dsimp only [G]
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hd := (stationLaunchInverse (hU.mem_nhds (hKU ha)) hinj (hq a ha) (hder a ha)).2.2.2
    have hr := hpos a ha
    have hv := (hm a ha n.val hn).2
    dsimp only [F]
    rw [hAt a ha n.val hn,launchContract_smul]
    field_simp
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    have hJz (n : Angle) : J (a,n.val) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => ha (hs h).1)
    simp [G,hJz,contract]

end QG.Scalar.Measurements.Stations
