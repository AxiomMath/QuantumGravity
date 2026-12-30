import QG.Scalar.Geometry.Flow.KernelCalculus
import QG.Scalar.Geometry.Flow.ParameterIntegral
import QG.Scalar.Geometry.Flow.ScaleSlope

/-! Identification of parameter derivatives of a solved family with
its homogeneous tangent. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

theorem hasDerivAt_signedIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r s t : ℝ} {f g : ℝ × ℝ → V} (hr : 0 < r)
    (hf : ContinuousOn f (Icc (-r) r ×ˢ uIcc s t))
    (hg : ContinuousOn g (Icc (-r) r ×ˢ uIcc s t))
    (hd : ∀ h ∈ Icc (-r) r, ∀ u ∈ uIcc s t, HasDerivAt (fun k => f (k,u)) (g (h,u)) h) :
    HasDerivAt (fun h => ∫ u in s..t, f (h,u)) (∫ u in s..t, g (0,u)) 0 := by
  let O := Icc (-r) r
  have ho : O ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have hzero : (0 : ℝ) ∈ O := mem_of_mem_nhds ho
  have hi (h : ℝ) (hh : h ∈ O) : IntervalIntegrable (fun u => f (h,u)) volume s t :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hh,hu⟩)).intervalIntegrable
  have hg₀ : IntervalIntegrable (fun u => g (0,u)) volume s t :=
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hzero,hu⟩)).intervalIntegrable
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image hg.norm
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun h u => f (h,u)) (F' := fun h u => g (h,u)) (bound := fun _ => M) (μ := volume) ho
    ?_ (hi 0 hzero) (intervalIntegrable_iff.mp hg₀).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [ho] with h hh
    exact (intervalIntegrable_iff.mp (hi h hh)).aestronglyMeasurable
  · exact Eventually.of_forall fun u hu h hh => hM ⟨(h,u), ⟨hh,uIoc_subset_uIcc hu⟩, rfl⟩
  · exact Eventually.of_forall fun u hu h hh => hd h hh u (uIoc_subset_uIcc hu)

/-- In the weighted coordinates the derivative of the physical velocity
is exactly the linearized Hamiltonian velocity. -/
theorem PhaseGradient.velocity_direction {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {z : ℝ → Amp} {v : Amp} {h : ℝ}
    (hz : ∀ᶠ k in 𝓝 h, inBall G.radius (z k) ∧ SmoothEnergy (z k))
    (hv : SmoothEnergy v)
    (hd : ∀ m, HasDerivAt (coordinates m ∘ z) (coordinates m v) h) (m : ℕ) :
    HasDerivAt (fun k => coordinates m (vectorField (G.grad (z k))))
      (coordinates m (vectorField (G.linearization (z h) v))) h := by
  let q := 2 + (m + 1)
  let L := scaleHamiltonian ∘L scaleBase ∘L scaleBase
  have hball : scaleDrop (m + 1) (coordinates q (z h)) ∈ Metric.ball (0 : Phase) G.radius := by
    rw [scaleDrop_coordinates (m + 1) hz.self_of_nhds.2]
    exact G.coordinates_mem hz.self_of_nhds.1
  have hD := (G.gradScale_analyticAt (m + 1) hball).differentiableAt.hasFDerivAt
  have hpath := L.hasFDerivAt.comp_hasDerivAt h (hD.comp_hasDerivAt h (hd q))
  have hl (a : Amp) (ha : SmoothEnergy a) :
      L (coordinates q a) = coordinates m (vectorField a) := by
    change scaleHamiltonian (scaleBase (scaleBase (coordinates q a))) = _
    dsimp only [q]
    rw [Nat.add_comm 2 (m+1), ← coordinates_lower (ha (m+1+2)),
      ← coordinates_lower (ha (m+1+1)), coordinates_vectorField (ha (m+1))]
  rw [← G.linearization_coordinates_succ (m + 1) hz.self_of_nhds.1 hz.self_of_nhds.2 hv,
    hl _ (G.linearization_smoothEnergy hz.self_of_nhds.1 hz.self_of_nhds.2 hv)] at hpath
  apply hpath.congr_of_eventuallyEq
  filter_upwards [hz] with k hk
  change coordinates m (vectorField (G.grad (z k))) = L (G.gradScale (m+1) (coordinates q (z k)))
  rw [G.gradScale_coordinates (m+1) hk.1 hk.2, hl _ (G.grad_smoothEnergy hk.1 hk.2)]

end QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T : ℝ}

/-- The parameter derivative of a jointly C¹ solution on an open slab
is the actual tangent initialized by the derivative of the data. -/
theorem family_direction (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hT : T < F.time / δ)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x a : P → Amp} {O : Set P} (hO : IsOpen O)
    (hx : ∀ p ∈ O, SmoothEnergy (x p) ∧ xNorm 6 (x p) ≤ δ)
    (ha : ∀ p ∈ O, SmoothEnergy (a p))
    (cx : ∀ m, ContDiffOn ℝ 1 (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2))
      (O ×ˢ Ioo (-T) T))
    (e : P) (hd : ∀ p ∈ O, ∀ m,
      HasDerivAt (fun h : ℝ => coordinates m (x (p + h • e))) (coordinates m (a p)) 0)
    (p : P) (hp : p ∈ O) (t : ℝ) (ht : |t| < T) (m : ℕ) :
    HasDerivAt (fun h : ℝ => coordinates m (F.flow (x (p + h • e)) t))
      (coordinates m (F.tangent (x p) (a p) t)) 0 := by
  let J := Ioo (-T) T
  let U := O ×ˢ J
  let y (q : P × ℝ) := F.flow (x q.1) q.2
  let line (h : ℝ) := p+h • e
  have hU : IsOpen U := hO.prod isOpen_Ioo
  have hT₀ : 0 < T := (abs_nonneg t).trans_lt ht
  have hzero : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hT₀, hT₀⟩
  have hline : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : line 0 = p := by simp [line]
  have I (p : P) (hp : p ∈ O) := W.interval hδ (hx p hp).1 (hx p hp).2
  have hy (q : P × ℝ) (hq : q ∈ U) : inBall F.gradient.radius (y q) ∧ SmoothEnergy (y q) := by
    obtain ⟨hb,hS,_⟩ := (I q.1 hq.1).solved.2 q.2 (abs_le.mp ((abs_lt.mpr hq.2).trans hT).le)
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hS⟩
  obtain ⟨b,hb,cb,hdb⟩ := scale_direction (n := 0) hU (fun q hq => (hy q hq).2)
    (fun j => by simpa only [zero_add, Nat.cast_one, Function.comp_def, y, U, J] using cx j) (e,0)
  have hd₀ (p : P) (hp : p ∈ O) (j : ℕ) :
      coordinates j (b (p,0)) = coordinates j (a p) := by
    have h := hdb (p,0) ⟨hp,hzero⟩ j
    apply h.unique
    apply (hd p hp j).congr_of_eventuallyEq
    have hc : Continuous (fun u : ℝ => p + u • e) := continuous_const.add (continuous_id.smul continuous_const)
    have he : ∀ᶠ u in 𝓝 (0 : ℝ), p + u • e ∈ O :=
      hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa only [zero_smul,add_zero] using hp))
    filter_upwards [he] with u hu
    have H := (I _ hu).solved.1
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
      (SmallBranch.coordinates_congr ((hy _ ⟨hu,hzero⟩).2 j) ((hx _ hu).1 j) H)
  let V (q : P × ℝ) := vectorField (F.gradient.grad (y q))
  let B (q : P × ℝ) := vectorField (F.gradient.linearization (y q) (b q))
  have cV (j : ℕ) : ContinuousOn (coordinates j ∘ V) U := by
    apply (scaleHamiltonian.continuous.comp_continuousOn
      (F.gradient.contDiffOn_grad hy cx (j+1)).continuousOn).congr
    intro q hq
    exact coordinates_vectorField (F.gradient.grad_smoothEnergy (hy q hq).1 (hy q hq).2 (j+1))
  have cB (j : ℕ) : ContinuousOn (coordinates j ∘ B) U :=
    (F.gradient.contDiffOn_linearized_velocity hy hb (fun j => (cx j).of_le (by simp)) cb j).continuousOn
  have hdB (u : ℝ) (hu : u ∈ J) (q : P) (hq : q ∈ O) (j : ℕ) :
      HasDerivAt (fun h : ℝ => coordinates j (V (q+h • e,u))) (coordinates j (B (q,u))) 0 := by
    have hc : Continuous (fun h : ℝ => q+h • e) := continuous_const.add (continuous_id.smul continuous_const)
    have he : ∀ᶠ h in 𝓝 (0 : ℝ), q+h • e ∈ O :=
      hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa only [zero_smul,add_zero] using hq))
    let z (h : ℝ) := y (q+h • e,u)
    have hdz (i : ℕ) : HasDerivAt (coordinates i ∘ z) (coordinates i (b (q,u))) 0 := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Function.comp_def, z] using
        hdb (q,u) ⟨hq,hu⟩ i
    have h := F.gradient.velocity_direction (z := z) (v := b (q,u))
      (he.mono fun h hh => hy _ ⟨hh,hu⟩) (hb _ ⟨hq,hu⟩) hdz j
    simpa only [z, zero_smul, add_zero, V, B] using h
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (hline.continuousAt.eventually_mem (hO.mem_nhds (show line 0 ∈ O from hline0 ▸ hp)))
  let D := Icc (-(r/2)) (r/2)
  have hD : D ⊆ Metric.ball (0 : ℝ) r := fun _ hh => by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (abs_le.mpr hh).trans_lt (half_lt_self hr)
  have hR' : MapsTo line D O := fun _ hh => hR (hD hh)
  have hD₀ : D ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr (half_pos hr)) (half_pos hr)
  have hInt (u : ℝ) (hu : u ∈ J) : uIcc 0 u ⊆ J := ordConnected_Ioo.uIcc_subset hzero hu
  have hFTC (q : P) (hq : q ∈ O) (u : ℝ) (hu : u ∈ J) (j : ℕ) :
      coordinates j (y (q,u)) - coordinates j (y (q,0)) =
        ∫ v in (0 : ℝ)..u, coordinates j (V (q,v)) := by
    have hc := (cV j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hv => ⟨hq,hInt u hu hv⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv => solves_coordinates_hasDerivAt (I q hq).solved j v
        (abs_le.mp ((abs_lt.mpr (hInt u hu hv)).trans hT).le)) hc.intervalIntegrable).symm
  have hEq (u : ℝ) (hu : u ∈ J) (j : ℕ) :
      coordinates j (b (p,u)) - coordinates j (b (p,0)) =
        ∫ v in (0 : ℝ)..u, coordinates j (B (p,v)) := by
    have hmap : MapsTo (fun k : ℝ × ℝ => (line k.1,k.2)) (D ×ˢ uIcc 0 u) U :=
      fun _ hk => ⟨hR' hk.1,hInt u hu hk.2⟩
    have hc : Continuous (fun k : ℝ × ℝ => (line k.1,k.2)) := (hline.comp continuous_fst).prodMk continuous_snd
    have hI := hasDerivAt_signedIntegral (half_pos hr)
      ((cV j).comp hc.continuousOn hmap) ((cB j).comp hc.continuousOn hmap)
      (fun h hh v hv => by
        have hhD := (hdB v (hInt u hu hv) (line h) (hR' hh) j).scomp_of_eq h ((hasDerivAt_id' h).sub_const h) (sub_self h).symm
        have heq (k : ℝ) : line h + (k - h) • e = line k := by
          dsimp only [line]
          rw [sub_smul]
          abel
        simpa only [Function.comp_def, one_smul, heq] using hhD)
    have hx₁ (v : ℝ) (hv : v ∈ J) :
        HasDerivAt (fun h => coordinates j (y (line h,v))) (coordinates j (b (p,v))) 0 := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Function.comp_apply, line] using hdb (p,v) ⟨hp,hv⟩ j
    have hsub := (hx₁ u hu).sub (hx₁ 0 hzero)
    have he : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ D := hD₀
    have hI' := hI.congr_of_eventuallyEq (he.mono fun h hh => hFTC (line h) (hR' hh) u hu j)
    simpa only [Function.comp_apply, hline0] using hsub.unique hI'
  have hbD (u : ℝ) (hu : u ∈ J) (j : ℕ) :
      HasDerivAt (fun u => coordinates j (b (p,u))) (coordinates j (B (p,u))) u := by
    let g (v : ℝ) := coordinates j (B (p,v))
    have hcont : ContinuousOn g J := (cB j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hv => ⟨hp,hv⟩)
    have hf : IntervalIntegrable g volume 0 u := (hcont.mono (hInt u hu)).intervalIntegrable
    have hN := isOpen_Ioo.mem_nhds hu
    have hD := intervalIntegral.integral_hasDerivAt_right hf
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont u hu)
      ((hcont u hu).continuousAt hN)
    apply (hD.const_add (coordinates j (b (p,0)))).congr_of_eventuallyEq
    filter_upwards [hN] with v hv
    exact (sub_eq_iff_eq_add.mp (hEq v hv j)).trans (add_comm _ _)
  let S := (|t|+T)/2
  have hSt : |t| ≤ S := by dsimp [S]; linarith
  have hST : S < T := by dsimp [S]; linarith
  have hTa : F.gradient.Tangent (F.flow (x p)) (fun u => b (p,u)) S := by
    intro u hu
    have hu' := abs_lt.mp (hu.trans_lt hST)
    exact ⟨hb _ ⟨hp,hu'⟩, hbD u hu'⟩
  have hInit : b (p,0) =ᵐ[volume] a p :=
    SmallBranch.ae_eq_of_coordinates_eq (hb _ ⟨hp,hzero⟩ 2) (ha p hp 2) (hd₀ p hp 2)
  have hI := I p hp
  have hTan := hI.equation (a p) (ha p hp)
  have hExact := hI.unique (hST.trans hT).le hTa
    (F.gradient.tangent_mono hTan (hST.trans hT).le)
    (hInit.trans (hI.initial (a p) (ha p hp)).symm) t hSt
  rw [← SmallBranch.coordinates_congr (hb _ ⟨hp,abs_lt.mp ht⟩ m) ((hTan t (ht.trans hT).le).1 m) hExact]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Function.comp_apply] using
    hdb (p,t) ⟨hp,abs_lt.mp ht⟩ m

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
