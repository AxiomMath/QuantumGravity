import QG.Scalar.Measurements.Stations.Optics.StationLaunchInverse
import QG.Scalar.Measurements.Stations.Optics.StationLaunchPolar
import QG.Scalar.Measurements.Stations.Optics.StationLaunchWard

/-! Realization of a compact polar tensor density with the physical volume form. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {K U : Set QuotientPoint} {E : Set Space3} {q : QuotientPoint → QuotientPoint}

def stationLaunchImage (q : QuotientPoint → QuotientPoint) (K : Set QuotientPoint)
    (E : Set Space3) : Set Four :=
  {p | ∃ a ∈ K, ∃ n ∈ E, ‖n‖ = 1 ∧ radialMap q a n = p}

private theorem launchImage_compact (hK : IsCompact K) (hE : IsClosed E)
    (hq : ContinuousOn q K) : IsCompact (stationLaunchImage q K E) := by
  let A := K ×ˢ (E ∩ sphere (0 : Space3) 1)
  let f (p : QuotientPoint × Space3) := radialMap q p.1 p.2
  have hA : IsCompact A :=
    hK.prod ((isCompact_sphere _ _).inter_left hE)
  have hh : ContinuousOn (fun p : QuotientPoint × Space3 => q p.1) A :=
    hq.comp continuousOn_fst (fun _ hp => hp.1)
  have hf : ContinuousOn f A := hh.fst.prodMk (hh.snd.smul continuousOn_snd)
  have he : stationLaunchImage q K E = f '' A := by
    ext p
    constructor
    · rintro ⟨a,ha,n,hn,hu,rfl⟩
      exact ⟨(a,n),⟨ha,hn,mem_sphere_zero_iff_norm.mpr hu⟩,rfl⟩
    · rintro ⟨⟨a,n⟩,⟨ha,hn,hu⟩,rfl⟩
      exact ⟨a,ha,n,hn,mem_sphere_zero_iff_norm.mp hu,rfl⟩
  rw [he]
  exact hA.image_of_continuousOn hf

private theorem launchRadius (y : QuotientPoint) (h : 0 < y.2)
    {n : Space3} (hn : ‖n‖ = 1) : ‖y.2 • n‖ = y.2 :=
  by rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos h]

/-- First divide the density by the three positive factors. The zero
extension is smooth since its support lies inside the open chart. -/
theorem stationLaunchLift (hK : IsCompact K) (hE : IsClosed E)
    (hU : IsOpen U) (hKU : K ⊆ U) (hinj : InjOn q U)
    (hq : ∀ a ∈ K, ContDiffAt ℝ ∞ q a)
    (hder : ∀ a ∈ K, Function.Bijective (fderiv ℝ q a))
    (hpos : ∀ a ∈ K, 0 < (q a).2)
    {m : Four → ℝ}
    (hm : ∀ a ∈ K, ∀ n : Space3, ‖n‖ = 1 →
      ContDiffAt ℝ ∞ m (radialMap q a n) ∧ 0 < m (radialMap q a n))
    {J : QuotientPoint × Space3 → Tensor} (hJ : ContDiff ℝ ∞ J)
    (hs : tsupport J ⊆ K ×ˢ E) (hsym : ∀ a n, (J (a,n)).IsSymm) :
    ∃ H : Metric4, MetricSource H ∧ tsupport H ⊆ stationLaunchImage q K E ∧
    ∀ a ∈ K, ∀ n : Space3, ‖n‖ = 1 →
      let p := radialMap q a n
      H p = (|(fderiv ℝ q a).det| * (q a).2^2 * m p)⁻¹ • J (a,n) := by
  classical
  let π (p : Four) := (p.1,‖p.2‖)
  let n (p : Four) : Space3 := ‖p.2‖⁻¹ • p.2
  let r := Function.invFunOn q U
  let a (p : Four) := r (π p)
  let d (p : Four) := |(fderiv ℝ q (a p)).det| * ‖p.2‖^2 * m p
  let Y (p : Four) := (d p)⁻¹ • J (a p,n p)
  let V := {p : Four | π p ∈ q '' U ∧ p.2 ≠ 0}
  let H : Metric4 := V.indicator Y
  have hComp : IsCompact (stationLaunchImage q K E) :=
    launchImage_compact hK hE fun z hz => (hq z hz).continuousAt.continuousWithinAt
  have hSupp : tsupport H ⊆ stationLaunchImage q K E := by
    refine closure_minimal (fun p hp => ?_) hComp.isClosed
    have hp' : p ∈ V := by
      by_contra h
      exact hp (indicator_of_notMem h Y)
    have hj : (a p,n p) ∈ tsupport J := by
      by_contra h
      apply hp
      rw [show H p = Y p from indicator_of_mem hp' Y]
      simp only [Y,image_eq_zero_of_notMem_tsupport h,smul_zero]
    have hR : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp'.2
    have hm := hs hj
    obtain ⟨b,hb,he⟩ := hp'.1
    have ha : a p = b := by
      unfold a
      rw [← he]
      exact hinj.leftInvOn_invFunOn hb
    refine ⟨a p,hm.1,n p,hm.2,by simp [n,norm_smul,hR],?_⟩
    rw [radialMap,ha,he]
    simp [π,n,smul_smul,hR]
  have hAt (b : QuotientPoint) (hb : b ∈ K) (u : Space3) (hu : ‖u‖ = 1) :
      let p := radialMap q b u
      ContDiffAt ℝ ∞ H p ∧ H p = (|(fderiv ℝ q b).det| * (q b).2^2 * m p)⁻¹ • J (b,u) := by
    intro p
    have hR : ‖p.2‖ = (q b).2 := launchRadius _ (hpos b hb) hu
    have hp : p.2 ≠ 0 := norm_ne_zero_iff.mp (hR.trans_ne (hpos b hb).ne')
    have hπ : π p = q b := Prod.ext rfl hR
    have ha : a p = b := by
      unfold a
      rw [hπ]
      exact hinj.leftInvOn_invFunOn (hKU hb)
    have hn : n p = u := by
      unfold n
      rw [hR]
      exact inv_smul_smul₀ (hpos b hb).ne' u
    obtain ⟨hOpen,hr,hd,hD⟩ := stationLaunchInverse (hU.mem_nhds (hKU hb)) hinj
      (hq b hb) (hder b hb)
    have hNorm : ContDiffAt ℝ ∞ (fun p : Four => ‖p.2‖) p := contDiffAt_snd.norm ℝ hp
    have hProj : ContDiffAt ℝ ∞ π p := contDiffAt_fst.prodMk hNorm
    have hRead : ContDiffAt ℝ ∞ a p :=
      (show ContDiffAt ℝ ∞ r (π p) by rw [hπ]; exact hr).comp p hProj
    have hDir : ContDiffAt ℝ ∞ n p :=
      (hNorm.inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_snd
    have hPos : 0 < d p := by
      unfold d
      rw [ha,hR]
      exact mul_pos (mul_pos hD (pow_pos (hpos b hb) _)) (hm b hb u hu).2
    have hJac : ContDiffAt ℝ ∞ (fun z => |(fderiv ℝ q z).det|) (a p) := by rw [ha]; exact hd
    have hDen : ContDiffAt ℝ ∞ d p :=
      ((hJac.comp p hRead).mul (hNorm.pow 2)).mul (hm b hb u hu).1
    have hNear : H =ᶠ[𝓝 p] Y := by
      filter_upwards [hProj.continuousAt.preimage_mem_nhds (show q '' U ∈ 𝓝 (π p) by
        rw [hπ]; exact hOpen),continuous_snd.continuousAt (isOpen_ne.mem_nhds hp)] with z hz ht
      exact indicator_of_mem (show z ∈ V from ⟨hz,ht⟩) Y
    constructor
    · exact ((hDen.inv hPos.ne').smul (hJ.contDiffAt.comp p
        (hRead.prodMk hDir))).congr_of_eventuallyEq hNear
    · rw [hNear.eq_of_nhds]
      simp only [Y,d,hR,ha,hn]
  refine ⟨H,⟨hComp.of_isClosed_subset (isClosed_tsupport H) hSupp,?_,?_⟩,hSupp,
    fun b hb u hu => (hAt b hb u hu).2⟩
  · intro l
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases h : p ∈ tsupport H
    · obtain ⟨b,hb,u,_,hu,rfl⟩ := hSupp h
      exact (hAt b hb u hu).1.of_le (by simp)
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds h] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  · intro p
    by_cases h : p ∈ tsupport H
    · obtain ⟨b,hb,u,_,hu,rfl⟩ := hSupp h
      rw [(hAt b hb u hu).2]
      exact (hsym b u).smul _
    · rw [image_eq_zero_of_notMem_tsupport h]
      exact Matrix.isSymm_zero

end QG.Scalar.Measurements.Stations
