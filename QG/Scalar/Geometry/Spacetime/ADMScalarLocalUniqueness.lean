import QG.Scalar.Geometry.Spacetime.LocalWaveUniqueness
import QG.Scalar.Geometry.Spacetime.ADMWaveBalance
import QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy
import QG.Scalar.Fields.Slices.ADMWaitSupport
import QG.Scalar.Fields.Slices.ADMScalarLowerCompact
import Mathlib.LinearAlgebra.Basis.Prod

/-! Local uniqueness for a finite family of covariant ADM wave equations
whose forcing is bounded by the actual first-order state. -/

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields

private theorem stateDeriv_eq_fderiv {U : Four → ADMFirstOrderState} {p : Four}
    (hU : DifferentiableAt ℝ U p) (i : Index) :
    admWaveStateD U i p = fderiv ℝ U p (unit4 i) := by
  unfold admWaveStateD d4
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hU.hasFDerivAt.fst.fderiv
  · funext k
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) k).hasFDerivAt.comp p
      hU.hasFDerivAt.snd.fst).fderiv
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) h
  · exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hU.hasFDerivAt.snd.snd.fderiv

private theorem state_smooth {N : Function4} {V : Four → Axis → ℝ} {u : Function4}
    (hN : ContDiff ℝ ∞ N) (hV : ∀ j, ContDiff ℝ ∞ (fun p => V p j))
    (hn : ∀ p, N p ≠ 0) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (admScalarWaveState N V u) := by
  have hd (i : Index) : ContDiff ℝ ∞ (d4 u i) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((hd 0).sub (ContDiff.sum fun j _ => (hV j).mul (hd j.succ)) |>.div hN hn).prodMk
    ((contDiff_pi.mpr fun j : Axis => hd j.succ).prodMk hu)

private theorem state_germ {N N' u u' : Function4} {V V' : Four → Axis → ℝ} {p : Four}
    (hN : N =ᶠ[𝓝 p] N') (hV : V =ᶠ[𝓝 p] V') (hu : u =ᶠ[𝓝 p] u') :
    admScalarWaveState N V u =ᶠ[𝓝 p] admScalarWaveState N' V' u' := by
  filter_upwards [hN,hV,hu,show fderiv ℝ u =ᶠ[𝓝 p] fderiv ℝ u' from hu.fderiv] with q hn hv he hd
  simp [admScalarWaveState, admUnitNormalD, admNormalD, d4, hn, hv, he, hd]

private theorem lower_norm_on_compact {G : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {K : Set Four} (hK : IsCompact K) (A : ADMCompactExtension G N V K) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ w, ‖admScalarLower A.metric A.lapse A.shift p w‖ ≤ C * ‖w‖ := by
  let L (p : Four) := (admScalarLower A.metric A.lapse A.shift p).toContinuousLinearMap
  have hs : ∀ w : ADMFirstOrderState, Continuous (fun p => L p w) := by
    intro w
    exact (admScalarLower_smooth (fun i j => A.metric_smooth i j) (fun p => (A.metric_det_ne p))
      A.lapse_smooth (fun p => (A.lapse_pos p).ne') A.shift_smooth
      (U := fun _ => w) contDiff_const).continuous
  let e := (Module.Basis.singleton Unit ℝ).prod ((Pi.basisFun ℝ Axis).prod (Module.Basis.singleton Unit ℝ))
  have hL : Continuous L := by
    have hEq : L = fun p => ∑ j, (e.coord j).toContinuousLinearMap.smulRight (L p (e j)) := by
      funext p
      apply ContinuousLinearMap.ext
      intro w
      simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', ← map_smul, ← map_sum]
      congr 1
      exact (e.sum_repr w).symm
    rw [hEq]
    exact continuous_finsetSum _ fun j _ => ((ContinuousLinearMap.smulRightL ℝ ADMFirstOrderState ADMFirstOrderState
      (e.coord j).toContinuousLinearMap).continuous.comp (hs (e j)))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  exact ⟨max 0 C,le_max_left ..,fun p hp w =>
    ((L p).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((hC p hp).trans (le_max_right ..)) (norm_nonneg _))⟩

/-- Smooth ADM waves with zero data on an open slice and a homogeneous
first-order forcing estimate coincide with zero near each marked point. -/
theorem local_adm_wave_system_unique {ι : Type*} [Fintype ι]
    {O : Set Four} {T : Set Space3} (hO : IsOpen O) (hT : IsOpen T)
    {y : Space3} (hy : y ∈ T) (hyO : (0,y) ∈ O)
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {u : ι → Function4}
    (hh : ∀ p ∈ O, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ ∞ N O) (hV : ∀ i, ContDiffOn ℝ ∞ (fun p => V p i) O)
    (hn : ∀ p ∈ O, 0 < N p) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) O)
    (hinit : ∀ x ∈ T, ∀ i, u i (0,x) = 0 ∧ fderiv ℝ (u i) (0,x) = 0)
    (L : ℝ) (hL : 0 ≤ L)
    (hbox : ∀ p ∈ O, ∀ i, |box (fun q => assemble (h q) (N q) (V q)) (u i) p| ≤
      L * ‖fun j => admScalarWaveState N V (u j) p‖) :
    ∃ D : Set Four, IsOpen D ∧ (0,y) ∈ D ∧ D ⊆ O ∧ ∀ p ∈ D, ∀ i, u i p = 0 := by
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp hO (0,y) hyO
  obtain ⟨s,hs,hsT⟩ := Metric.isOpen_iff.mp hT y hy
  let R := min r s / 2
  let K := closedBall ((0,y) : Four) R
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hKO : K ⊆ O := (closedBall_subset_ball ((half_lt_self (lt_min hr hs)).trans_le (min_le_left ..))).trans hrO
  have hRS : ball y R ⊆ T :=
    (ball_subset_ball ((half_lt_self (lt_min hr hs)).le.trans (min_le_right ..))).trans hsT
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A,_⟩ := exists_admCompactExtension hO hK hKO hB hN hV
    (fun p hp => (hh p hp).inv) hn
  obtain ⟨χ,hχ,_,hχO,_,hχone⟩ := exists_admNeighborhoodCutoff hO hK hKO
  let f (i : ι) : Function4 := fun p => χ p * u i p
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ O
    · exact hχ.contDiffAt.mul ((hu i).contDiffAt (hO.mem_nhds hp))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        (show p ∉ tsupport χ from fun hh => hp (hχO hh))] with q hq
      simp [f, image_eq_zero_of_notMem_tsupport hq]
  have hfu (i : ι) (p : Four) (hp : p ∈ K) : f i =ᶠ[𝓝 p] u i :=
    (hχone p hp).mono fun q hq => by simp [f,hq]
  let H : Four → Mat3 := fun p => (A.inverseSpatial p)⁻¹
  let U (p : Four) (i : ι) := admScalarWaveState A.lapse A.shift (f i) p
  have hH (p : Four) : (H p).PosDef := (A.inverseSpatial_pos p).inv
  have hHi (i j : Axis) : ContDiff ℝ 1 (fun p => (H p)⁻¹ i j) := by
    have hEq (p : Four) : (H p)⁻¹ = A.inverseSpatial p := Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (A.inverseSpatial_pos p).isUnit)
    simp_rw [hEq]
    exact (A.inverseSpatial_smooth i j).of_le (by simp)
  have hUs (i : ι) : ContDiff ℝ 1 (fun p => U p i) :=
    (state_smooth A.lapse_smooth A.shift_smooth (fun p => (A.lapse_pos p).ne') (hf i)).of_le (by simp)
  obtain ⟨B,hB0,hBn⟩ := lower_norm_on_compact hK A
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn A.lapse_smooth.continuous.continuousOn
  have hP (p : Four) (hp : p ∈ K) (i : ι) :
      ‖fderiv ℝ (fun q => U q i) p (unit4 0) + ∑ k : Axis, admWaveSymbol (H p)
        (A.lapse p) (A.shift p) (fun j => axis k j) (fderiv ℝ (fun q => U q i) p (unit4 k.succ))‖ ≤
        (B + |M| * L) * ‖U p‖ := by
    have hD := stateDeriv_eq_fderiv ((hUs i).differentiable one_ne_zero p)
    simp_rw [← hD]
    rw [admScalarWaveState_equation_lower hH
      (fun j => (A.shift_smooth j).of_le (by simp)) (A.lapse_smooth.of_le (by simp))
      A.lapse_pos ((hf i).of_le (by simp))]
    have hG := A.near p hp
    have hHg : H =ᶠ[𝓝 p] h :=
      (hG.1.and (hO.mem_nhds (hKO hp))).mono fun q hq => by
        change (A.inverseSpatial q)⁻¹ = h q
        rw [hq.1, Matrix.nonsing_inv_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (hh q hq.2).isUnit)]
    have hgg : A.metric =ᶠ[𝓝 p] fun q => assemble (h q) (N q) (V q) :=
      (hHg.and (hG.2.1.and hG.2.2)).mono fun q hq => by
        change assemble (H q) (A.lapse q) (A.shift q) = _
        rw [hq.1,hq.2.1,hq.2.2]
    have hUg : U p = fun j => admScalarWaveState N V (u j) p := funext fun j =>
      (state_germ hG.2.1 hG.2.2 (hfu j p hp)).eq_of_nhds
    have hb := hbox p (hKO hp) i
    rw [← box_eq_of_germ hgg (hfu i p hp), ← hUg] at hb
    have hLower : ‖admScalarLower A.metric A.lapse A.shift p (U p i)‖ ≤ B * ‖U p‖ :=
      (hBn p hp _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U p) i) hB0)
    have hForce : ‖admScalarForcing (A.lapse p) (box A.metric (f i) p)‖ ≤ (|M| * L) * ‖U p‖ := by
      simp only [admScalarForcing, Prod.norm_def, norm_zero, max_self]
      rw [max_eq_left (norm_nonneg _),norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs]
      have hM' : |A.lapse p| ≤ |M| := by
        simpa only [← Real.norm_eq_abs] using (hM p hp).trans (le_abs_self M)
      calc
        _ ≤ |M| * (L * ‖U p‖) := mul_le_mul hM' hb (abs_nonneg _) (abs_nonneg _)
        _ = _ := by ring
    exact (norm_add_le _ _).trans ((add_le_add hLower hForce).trans_eq (by ring))
  obtain ⟨C,_,hbulk⟩ := admWaveSystem_bulk_on_compact isOpen_univ hK (subset_univ _)
    (fun p _ => hH p) (fun i j => (hHi i j).contDiffOn) (A.lapse_smooth.of_le (by simp)).contDiffOn
    (fun j => ((A.shift_smooth j).of_le (by simp)).contDiffOn)
    (fun i => ((hUs i).differentiable one_ne_zero).differentiableOn)
    (add_nonneg hB0 (mul_nonneg (abs_nonneg _) hL)) hP
  obtain ⟨v,hv,hflux⟩ := admWaveSystem_flux_on_compact (ι := ι) hK (fun p _ => hH p)
    (fun i j => (hHi i j).contDiffOn) (A.lapse_smooth.of_le (by simp)).contDiffOn
    (fun j => ((A.shift_smooth j).of_le (by simp)).contDiffOn)
  obtain ⟨hE,hF⟩ := admWaveSystem_energy_flux_smooth (U := U) (O := univ)
    (fun i j => (hHi i j).contDiffOn) (A.lapse_smooth.of_le (by simp)).contDiffOn
    (fun j => ((A.shift_smooth j).of_le (by simp)).contDiffOn) (fun i => (hUs i).contDiffOn)
  let E (p : Four) := admWaveSystemEnergy (H p) (U p)
  let F (k : Axis) (p : Four) := admWaveSystemFlux (H p) (A.lapse p) (A.shift p) (U p) k
  have hCauchy (x : Space3) (hx : x ∈ ball y R) : E (0,x) = 0 := by
    apply (admWaveSystemEnergy_eq_zero (hH _)).mpr
    have hxK : (0,x) ∈ K := by
      simpa [K, mem_closedBall, Prod.dist_eq, max_le_iff, hR.le] using (mem_ball.mp hx).le
    funext i
    obtain ⟨h0,h1⟩ := hinit x (hRS hx) i
    rw [show U (0,x) i = admScalarWaveState N V (u i) (0,x) from
      (state_germ (A.near (0,x) hxK).2.1 (A.near (0,x) hxK).2.2 (hfu i (0,x) hxK)).eq_of_nhds]
    simp [admScalarWaveState, admUnitNormalD, admNormalD, d4, h0, h1, Pi.zero_def]
  have hLocalBulk (p : Four) (hp : p ∈ ball (0,y) R) :
      |d4 E 0 p + ∑ k, partialD (fun z => F k (p.1,z)) k p.2| ≤ C * E p := by
    have he (k : Axis) : partialD (fun z => F k (p.1,z)) k p.2 = d4 (F k) k.succ p := by
      have hd : DifferentiableAt ℝ (F k) p :=
        ((hF k).differentiableOn one_ne_zero p (mem_univ _)).differentiableAt
          (isOpen_univ.mem_nhds (mem_univ _))
      exact (ADM.d4_space (t := p.1) (r := p.2) hd k).symm
    simp_rw [he]
    exact hbulk p (ball_subset_closedBall hp)
  obtain ⟨τ,hτ,ρ,hρ,hzero⟩ := local_wave_energy_unique (E := E) (F := F)
    hR hv (hE.mono (subset_univ _)) (fun k => (hF k).mono (subset_univ _))
    (fun p _ => admWaveSystemEnergy_nonneg (hH p) _) hCauchy hLocalBulk fun p hp z =>
      hflux p (ball_subset_closedBall hp) (U p) z
  let D := (Ioo (-τ) τ ×ˢ ball y ρ) ∩ ball (0,y) R
  refine ⟨D,(isOpen_Ioo.prod isOpen_ball).inter isOpen_ball,
    ⟨⟨⟨by linarith,hτ⟩,mem_ball_self hρ⟩,mem_ball_self hR⟩,
    fun p hp => hKO (ball_subset_closedBall hp.2),?_⟩
  intro p hp i
  have hz := congrFun ((admWaveSystemEnergy_eq_zero (hH p)).mp (hzero p hp.1)) i
  exact (hfu i p (ball_subset_closedBall hp.2)).eq_of_nhds.symm.trans (congrArg (fun w : ADMFirstOrderState => w.2.2) hz)

end QG.Scalar.Geometry
