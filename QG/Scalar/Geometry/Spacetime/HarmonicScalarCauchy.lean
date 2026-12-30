import QG.Scalar.Geometry.Spacetime.WaveInteriorCauchy
import QG.Scalar.Geometry.Spacetime.HarmonicGradientConstraint
import QG.Scalar.Geometry.Spacetime.FrameCurvature
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! The actual scalar wave with prescribed value and normal derivative
at an interior date of the compact ADM extension. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields Gauge

private theorem d4_eventuallyEq_of_germ {u v : Function4} {p : Four}
    (he : u =ᶠ[𝓝 p] v) (i : Index) : d4 u i =ᶠ[𝓝 p] d4 v i :=
  he.fderiv.mono fun _ h => congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) h

theorem box_eq_of_germ {g h : Metric4} {u v : Function4} {p : Four}
    (hg : g =ᶠ[𝓝 p] h) (hu : u =ᶠ[𝓝 p] v) :
    box g u p = box h v p := by
  have h₁ (i : Index) : d4 u i p = d4 v i p := (d4_eventuallyEq_of_germ hu i).eq_of_nhds
  have h₂ (i j : Index) : d4 (d4 u j) i p = d4 (d4 v j) i p :=
    (d4_eventuallyEq_of_germ (d4_eventuallyEq_of_germ hu j) i).eq_of_nhds
  have h₃ (k i j : Index) : connection g p k i j = connection h p k i j := by
    unfold connection
    rw [hg.eq_of_nhds]
    apply congrArg (fun z : ℝ => z / 2)
    apply Finset.sum_congr rfl
    intro l _
    rw [← matrixD_apply (f := g), ADM.matrixD_congr_at hg i,
      ← matrixD_apply (f := g), ADM.matrixD_congr_at hg j,
      ← matrixD_apply (f := g), ADM.matrixD_congr_at hg l]
    rfl
  simp only [box, hg.eq_of_nhds, h₁, h₂, h₃]

private theorem framedState_eq_of_germ {R : Four → Mat3}
    {U W : Four → ADMFirstOrderState} {p : Four} (he : U =ᶠ[𝓝 p] W) (i : Index) :
    admFrameStateD R U i p = admFrameStateD R W i p := by
  funext j
  exact (d4_eventuallyEq_of_germ (he.mono fun q h => congrArg (fun u => admFrameState (R q) u j) h) i).eq_of_nhds

private theorem exists_boundedTimeData {ι : Type*} (t : ℝ) (q : ι → Space3 → ℝ)
    (hq : ∀ i, ContDiff ℝ ∞ (q i)) (hqK : ∀ i, HasCompactSupport (q i)) :
    ∃ g : ι → Function4, (∀ i x, g i (t,x) = q i x) ∧
      (∀ i, ContDiff ℝ ∞ (g i)) ∧ (∀ i, HasCompactSupport (g i)) := by
  let χ : ContDiffBump t := ⟨1,2,by norm_num,by norm_num⟩
  have hχ : χ t = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  refine ⟨fun i p => χ p.1 * q i p.2, fun i x => by simp only [hχ, one_mul], fun i =>
    (χ.contDiff.comp contDiff_fst).mul ((hq i).comp contDiff_snd), fun i => ?_⟩
  refine HasCompactSupport.intro (χ.hasCompactSupport.prod (hqK i)) ?_
  intro p hp
  change χ p.1 * q i p.2 = 0
  by_cases h : p.1 ∈ tsupport χ
  · rw [image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport (q i) from fun hx => hp ⟨h,hx⟩),mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

private theorem exists_framedInterior {G : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {K : Set Four} (A : ADMCompactExtension G N V K)
    {a t b : ℝ} (hat : a < t) (htb : t < b) (g : ADMWaveSlot → Function4) (F : Function4)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgK : ∀ i, HasCompactSupport (g i))
    (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F) :
    ∃ z : Four → ADMWaveSlot → ℝ,
      (∀ i x, z (t,x) i = g i (t,x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p => z p i) (Ioo a b ×ˢ univ)) ∧
      ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), A.FramedScalarEquation F z p := by
  let f (i : ADMWaveSlot) (p : Four) := admFrameForcing (A.lapse p) (F p) i
  obtain ⟨v,hI,hS,hX,hT⟩ := exists_smoothWave_interiorCauchy A.scalarWaveSystem hat htb g f
    A.scalarWaveSystem_principal_smooth A.scalarWaveSystem_lower_smooth hg
    (fun i => (A.forcing_smoothCompact hF hFK i).1) hgK
    (fun i => (A.forcing_smoothCompact hF hFK i).2)
  let z (p : Four) (i : ADMWaveSlot) := v [] i p
  refine ⟨z,hI,hS [],fun p hp => ?_⟩
  have hO : IsOpen (Ioo a b ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hd (i : ADMWaveSlot) : DifferentiableAt ℝ (fun q => z q i) p :=
    ((hS [] i).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hx (i : ADMWaveSlot) (k : Axis) : d4 (fun q => z q i) k.succ p = v [k] i p :=
    (ADM.d4_space (hd i) k).trans (hX p.1 hp.1 [] i k p.2)
  unfold ADMCompactExtension.FramedScalarEquation
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct, hx]
  rw [ADM.d4_time (hd i), (hT p.1 hp.1 i p.2).deriv]
  simp only [ADMCompactExtension.scalarWaveSystem_principal, ADMCompactExtension.scalarWaveSystem_lower,
    neg_mul, Finset.sum_neg_distrib, f, z]
  ring

private theorem unframe_smooth {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {K S : Set Four} (A : ADMCompactExtension G N V K) {z : Four → ADMWaveSlot → ℝ}
    (hz : ∀ i, ContDiffOn ℝ ∞ (fun p => z p i) S) :
    ContDiffOn ℝ ∞ (fun p => admUnframeState (A.frame p) (z p)) S := by
  unfold admUnframeState
  refine (hz _).prodMk ((contDiffOn_pi.mpr fun j => ?_).prodMk (hz _))
  change ContDiffOn ℝ ∞ (fun p => ∑ k : Axis, (A.frame p)⁻¹ j k * z p (some (some k))) S
  exact ContDiffOn.sum fun k _ => (A.frameInverse_smooth j k).contDiffOn.mul (hz _)

set_option maxHeartbeats 1000000 in
/-- Solve the covariant wave equation of the compact extension with
prescribed compact smooth scalar data at any interior date. -/
theorem exists_admScalarInteriorCauchy {G : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {K : Set Four} (A : ADMCompactExtension G N V K)
    {a t b : ℝ} (hat : a < t) (htb : t < b) (g B : Space3 → ℝ) (F : Function4)
    (hg : ContDiff ℝ ∞ g) (hB : ContDiff ℝ ∞ B)
    (hgK : HasCompactSupport g) (hBK : HasCompactSupport B)
    (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F) :
    ∃ u : Function4,
      (∀ x, u (t,x) = g x ∧ admUnitNormalD A.lapse A.shift u (t,x) = B x) ∧
      ContDiffOn ℝ ∞ u (Ioo a b ×ˢ univ) ∧
      ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), box A.metric u p = F p := by
  let init (x : Space3) : ADMFirstOrderState := (B x, fun j => fderiv ℝ g x (axis j), g x)
  let q (i : ADMWaveSlot) (x : Space3) := admFrameState (A.frame (t,x)) (init x) i
  have hq (i : ADMWaveSlot) : ContDiff ℝ ∞ (q i) := by
    rcases i with _ | (_ | i)
    · exact hg
    · exact hB
    · change ContDiff ℝ ∞ (fun x => ∑ j : Axis, A.frame (t,x) i j * fderiv ℝ g x (axis j))
      exact ContDiff.sum fun j _ =>
        ((A.frame_smooth i j).comp (contDiff_const.prodMk contDiff_id)).mul
          ((hg.fderiv_right (by simp)).clm_apply contDiff_const)
  have hqK (i : ADMWaveSlot) : HasCompactSupport (q i) := by
    rcases i with _ | (_ | i)
    · exact hgK
    · exact hBK
    · refine HasCompactSupport.intro hgK fun x hx => ?_
      have he : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        Filter.mem_of_superset ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun y hy =>
          image_eq_zero_of_notMem_tsupport hy
      change ∑ j : Axis, A.frame (t,x) i j * fderiv ℝ g x (axis j) = 0
      simp only [he.fderiv_eq, fderiv_const_apply, _root_.zero_apply, mul_zero, Finset.sum_const_zero]
  obtain ⟨q',hq'I,hq'S,hq'K⟩ := exists_boundedTimeData t q hq hqK
  obtain ⟨z,hI,hS,hEq⟩ := exists_framedInterior A hat htb q' F hq'S hq'K hF hFK
  let S : Set Four := Ioo a b ×ˢ univ
  have hO : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let U (p : Four) := admUnframeState (A.frame p) (z p)
  let u : Function4 := fun p => (U p).2.2
  have hU : ContDiffOn ℝ ∞ U S := unframe_smooth A hS
  have hu : ContDiffOn ℝ ∞ u S := contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hU)
  have hFrame (p : Four) : IsUnit (A.frame p).det := isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne'
  have hInv (p : Four) : ((A.inverseSpatial p)⁻¹)⁻¹ = A.inverseSpatial p :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.inverseSpatial_pos p).det_pos.ne')
  have hRep (p : Four) : (A.frame p)ᵀ * A.frame p = ((A.inverseSpatial p)⁻¹)⁻¹ :=
    (A.frame_transpose_mul p).trans (hInv p).symm
  have hRd (p : Four) (j k : Axis) : DifferentiableAt ℝ (fun q => A.frame q j k) p :=
    (A.frame_smooth j k).differentiable (by simp) p
  have hInit (x : Space3) : U (t,x) = init x := by
    have h : z (t,x) = admFrameState (A.frame (t,x)) (init x) := funext fun i =>
      (hI i x).trans (hq'I i x)
    exact (congrArg (admUnframeState (A.frame (t,x))) h).trans (admUnframeState_frame (hFrame _) _)
  have hZ (p : Four) : admFrameState (A.frame p) (U p) = z p := admFrameState_unframe (hFrame p) _
  have hFrameD (i : Index) (p : Four) :
      admFrameStateD A.frame U i p = fun j => d4 (fun q => z q j) i p := by
    unfold admFrameStateD
    simp_rw [hZ]
  have hRaw (p : Four) (hp : p ∈ S) :
      admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol (A.inverseSpatial p)⁻¹
        (A.lapse p) (A.shift p) (fun i => axis k i) (admWaveStateD U k.succ p) =
        admScalarLower A.metric A.lapse A.shift p (U p) + admScalarForcing (A.lapse p) (F p) := by
    have hUd (j : Axis) : DifferentiableAt ℝ (fun q => (U q).2.1 j) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis => ℝ) j).differentiableAt.comp p
        ((hU.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).snd.fst
    apply (admFrameLower_equation_iff (hRep p) (hFrame p) (hRd p) hUd (F p)).mp
    simpa only [ADMCompactExtension.FramedScalarEquation, ADMCompactExtension.framePrincipal, hFrameD, hZ] using hEq p hp
  have hCauchy (x : Space3) (j : Axis) : (U (t,x)).2.1 j = d4 u j.succ (t,x) := by
    rw [hInit]
    have hp : (t,x) ∈ S := ⟨⟨hat,htb⟩,mem_univ _⟩
    have hd := (hu.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    rw [ADM.d4_space hd]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis j))
      (congrArg (fun f : Space3 → ℝ => fderiv ℝ f x)
        (funext fun y => (congrArg (fun W : ADMFirstOrderState => W.2.2) (hInit y)).symm))
  have hState := admHarmonic_recoverState A hat htb hU hCauchy hRaw
  refine ⟨u, fun x => ⟨congrArg (fun W : ADMFirstOrderState => W.2.2) (hInit x), ?_⟩, hu, ?_⟩
  · exact (congrArg (fun W : ADMFirstOrderState => W.1)
      (hState (t,x) ⟨⟨hat,htb⟩,mem_univ _⟩)).symm.trans
        (congrArg (fun W : ADMFirstOrderState => W.1) (hInit x))
  · intro p hp
    obtain ⟨θ,hθ,hθrange,hθid⟩ := exists_smooth_strip_parameter hp.1.1 le_rfl hp.1.2
    let u' (q : Four) := u (θ q.1,q.2)
    have hu' : ContDiff ℝ 2 u' := contDiffOn_univ.mp
      ((hu.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp
        (((hθ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun q _ => ⟨hθrange q.1,mem_univ _⟩))
    have hGerm : u' =ᶠ[𝓝 p] u :=
      ((hθid p.1 ⟨le_rfl,le_rfl⟩).comp_tendsto continuous_fst.continuousAt).mono fun q hq =>
        congrArg u (Prod.ext hq rfl)
    have hGermState : admScalarWaveState A.lapse A.shift u' =ᶠ[𝓝 p] U := by
      have hx (i : Index) := d4_eventuallyEq_of_germ hGerm i
      filter_upwards [hGerm, Filter.eventually_all.mpr hx, hO.mem_nhds hp] with q hq hd hs
      calc
        admScalarWaveState A.lapse A.shift u' q = admScalarWaveState A.lapse A.shift u q := by
          simp only [admScalarWaveState, admUnitNormalD, admNormalD, hd, hq]
        _ = U q := (hState q hs).symm
    rw [← box_eq_of_germ (Filter.EventuallyEq.refl _ _) hGerm]
    apply (admFramedScalarWave_equation_iff (fun q => (A.inverseSpatial_pos q).inv)
      (fun j => (A.shift_smooth j).of_le (by simp)) (A.lapse_smooth.of_le (by simp))
      A.lapse_pos hu' p (hRep p) (hFrame p) (hRd p) (F p)).mp
    have hFramed := hEq p hp
    unfold ADMCompactExtension.FramedScalarEquation ADMCompactExtension.framePrincipal
      ADMCompactExtension.metric at hFramed
    simpa only [framedState_eq_of_germ hGermState, hGermState.eq_of_nhds, hFrameD, hZ] using hFramed

end QG.Scalar.Geometry
