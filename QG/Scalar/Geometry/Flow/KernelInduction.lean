import QG.Scalar.Geometry.Flow.KernelRegularity

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T : ℝ}

/-- The flow and input of order n+1 give a two-date kernel of order n+1,
using the order-n kernel to propagate the differentiated input and forcing. -/
theorem kernel_regular_succ (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hT : 4 * T < F.time / δ) {n : ℕ} (ih : F.KernelRegular δ T n) :
    F.KernelRegular δ T (n+1) := by
  unfold KernelRegular
  classical
  intro P _ _ _ x v O hO hx hv cx cv m
  let J := Ioo (-T) T
  let U := O ×ˢ (J ×ˢ J)
  let y (q : P × ℝ) := F.flow (x q.1) q.2
  let f (q : P × (ℝ × ℝ)) := F.tangent (y (q.1,q.2.1)) (v q.1) (q.2.2-q.2.1)
  have hJ : IsOpen J := isOpen_Ioo
  have hU : IsOpen U := hO.prod (hJ.prod hJ)
  have hn : (n : ℕ∞ω) ≤ ((n+1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ n
  have h1 : (1 : ℕ∞ω) ≤ ((n+1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have cy (j : ℕ) : ContDiffOn ℝ n (coordinates j ∘ y) (O ×ˢ J) := (cx j).of_le hn
  have cv' (j : ℕ) : ContDiffOn ℝ n (coordinates j ∘ v) O := (cv j).of_le hn
  have hy (q : P × ℝ) (hq : q ∈ O ×ˢ J) : inBall F.gradient.radius (y q) ∧ SmoothEnergy (y q) := by
    obtain ⟨hS, hsize, _⟩ := hx _ hq.1
    have ht := abs_lt.mpr hq.2
    have hh : |q.2| ≤ F.time / δ := by linarith [abs_nonneg q.2]
    obtain ⟨hb, hsm, _⟩ := (W.interval hδ hS hsize).solved.2 q.2 (abs_le.mp hh)
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hsm⟩
  have hf (q : P × (ℝ × ℝ)) (hq : q ∈ U) : SmoothEnergy (f q) := by
    obtain ⟨hS, hsize, hbound⟩ := hx _ hq.1
    exact W.kernel_smooth hδ hS hsize hT hbound (abs_lt.mpr hq.2.1).le (abs_lt.mpr hq.2.2).le (hv _ hq.1)
  have cf (j : ℕ) : ContDiffOn ℝ n (coordinates j ∘ f) U :=
    ih hO hx hv cy cv' j
  let X (q : P × (ℝ × ℝ)) := x q.1
  have hX : F.KernelDomain X U δ T := fun q hq => hx _ hq.1
  have cX (j : ℕ) : ContDiffOn ℝ n (fun q : (P × (ℝ × ℝ)) × ℝ =>
      coordinates j (F.flow (X q.1) q.2)) (U ×ˢ J) :=
    (cy j).comp (f := fun q : (P × (ℝ × ℝ)) × ℝ => (q.1.1,q.2)) (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun q hq => ⟨hq.1.1, hq.2⟩)
  have hSource (q : P × (ℝ × ℝ)) (hq : q ∈ U) :
      inBall F.gradient.radius (y (q.1,q.2.1)) ∧ SmoothEnergy (y (q.1,q.2.1)) :=
    hy _ ⟨hq.1,hq.2.1⟩
  have hTarget (q : P × (ℝ × ℝ)) (hq : q ∈ U) :
      inBall F.gradient.radius (y (q.1,q.2.2)) ∧ SmoothEnergy (y (q.1,q.2.2)) :=
    hy _ ⟨hq.1,hq.2.2⟩
  have cSource (j : ℕ) : ContDiffOn ℝ n (fun q : P × (ℝ × ℝ) => coordinates j (y (q.1,q.2.1))) U :=
    (cy j).comp (f := fun q : P × (ℝ × ℝ) => (q.1,q.2.1)) (contDiffOn_fst.prodMk contDiffOn_snd.fst) (fun q hq => ⟨hq.1,hq.2.1⟩)
  have cTarget (j : ℕ) : ContDiffOn ℝ n (fun q : P × (ℝ × ℝ) => coordinates j (y (q.1,q.2.2))) U :=
    (cy j).comp (f := fun q : P × (ℝ × ℝ) => (q.1,q.2.2)) (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun q hq => ⟨hq.1,hq.2.2⟩)
  let velS (q : P × (ℝ × ℝ)) := vectorField (F.gradient.linearization (y (q.1,q.2.1)) (v q.1))
  let velT (q : P × (ℝ × ℝ)) := vectorField (F.gradient.linearization (y (q.1,q.2.2)) (f q))
  have hvelS (q : P × (ℝ × ℝ)) (hq : q ∈ U) : SmoothEnergy (velS q) :=
    kernel_velocity_smooth F.gradient (hSource q hq).1 (hSource q hq).2 (hv _ hq.1)
  have cvelS (j : ℕ) : ContDiffOn ℝ n (coordinates j ∘ velS) U :=
    F.gradient.contDiffOn_linearized_velocity hSource (fun q hq => hv _ hq.1) cSource
      (fun i => (cv' i).comp (f := Prod.fst) contDiffOn_fst (fun q hq => hq.1)) j
  have cvelT : ContDiffOn ℝ n (coordinates m ∘ velT) U :=
    F.gradient.contDiffOn_linearized_velocity hTarget hf cTarget cf m
  let Dₛ (q : P × (ℝ × ℝ)) := coordinates m (F.tangent (y (q.1,q.2.1))
    ((-1 : ℝ) • velS q) (q.2.2-q.2.1))
  have cDₛ : ContDiffOn ℝ n Dₛ U := by
    refine ih.moving (x := X) (v := fun q => (-1 : ℝ) • velS q)
      (s := fun q => q.2.1) (t := fun q => q.2.2)
      hU hX (fun q hq j => x_smul _ (hvelS q hq j)) cX ?_
      contDiffOn_snd.fst contDiffOn_snd.snd (fun _ hq => hq.2.1) (fun _ hq => hq.2.2) m
    intro j
    have c : ContDiffOn ℝ n (fun _ : P × (ℝ × ℝ) => (-1 : ℝ)) U := contDiffOn_const
    apply (c.smul (cvelS j)).congr
    intro q hq
    exact coordinates_smul (-1) (hvelS q hq j)
  have hparam (e : P) : ∃ D : P × (ℝ × ℝ) → Phase, ContDiffOn ℝ n D U ∧
      ∀ q ∈ U, HasDerivAt (fun h : ℝ => coordinates m (f (q.1 + h • e,q.2))) (D q) 0 := by
    obtain ⟨a, ha, ca, hda⟩ := scale_direction (hO.prod hJ) (fun q hq => (hy q hq).2) cx (e,0)
    obtain ⟨w, hw, cw, hdw⟩ := scale_direction hO hv cv e
    let k (q : (P × (ℝ × ℝ)) × ℝ) := (q.1.1, q.1.2.1, q.2)
    let Y (q : (P × (ℝ × ℝ)) × ℝ) := y (q.1.1,q.2)
    let A (q : (P × (ℝ × ℝ)) × ℝ) := a (q.1.1,q.2)
    let V (q : (P × (ℝ × ℝ)) × ℝ) := f (k q)
    have hk : MapsTo k (U ×ˢ J) U := fun q hq => ⟨hq.1.1,hq.1.2.1,hq.2⟩
    have ck : ContDiffOn ℝ n k (U ×ˢ J) :=
      contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.fst.prodMk contDiffOn_snd)
    have hmap : MapsTo (fun q : (P × (ℝ × ℝ)) × ℝ => (q.1.1,q.2)) (U ×ˢ J) (O ×ˢ J) :=
      fun _ hq => ⟨hq.1.1,hq.2⟩
    have cmap : ContDiffOn ℝ n (fun q : (P × (ℝ × ℝ)) × ℝ => (q.1.1,q.2)) (U ×ˢ J) :=
      contDiffOn_fst.fst.prodMk contDiffOn_snd
    obtain ⟨b, hb, cb, hbr⟩ := F.gradient.velocity_rate
      (y := Y) (a := A) (v := V) (fun q hq => hy _ (hmap hq)) (fun q hq => ha _ (hmap hq))
      (fun q hq => hf _ (hk hq)) (fun j => (cy j).comp (f := fun q : (P × (ℝ × ℝ)) × ℝ => (q.1.1,q.2)) cmap hmap) (fun j => (ca j).comp (f := fun q : (P × (ℝ × ℝ)) × ℝ => (q.1.1,q.2)) cmap hmap)
      (fun j => (cf j).comp (f := k) ck hk)
    let l (q : (P × (ℝ × ℝ)) × ℝ) :=
      coordinates m (F.tangent (y (q.1.1,q.2)) (b q) (q.1.2.2-q.2))
    let X' (q : (P × (ℝ × ℝ)) × ℝ) := x q.1.1
    have cX' (j : ℕ) : ContDiffOn ℝ n
        (fun q : ((P × (ℝ × ℝ)) × ℝ) × ℝ => coordinates j (F.flow (X' q.1) q.2))
        ((U ×ˢ J) ×ˢ J) :=
      (cy j).comp (f := fun q : ((P × (ℝ × ℝ)) × ℝ) × ℝ => (q.1.1.1,q.2))
        (contDiffOn_fst.fst.fst.prodMk contDiffOn_snd) (fun _ hq => ⟨hq.1.1.1,hq.2⟩)
    have cl : ContDiffOn ℝ n l (U ×ˢ J) := by
      have H := KernelRegular.moving ih (hU.prod hJ) (x := X') (v := b)
        (s := Prod.snd) (t := fun q => q.1.2.2) (fun q hq => hx _ hq.1.1) hb cX' cb
        contDiffOn_snd contDiffOn_fst.snd.snd (fun _ hq => hq.2) (fun _ hq => hq.1.2.2) m
      simpa only [l, y, X'] using H
    let L (q : P × (ℝ × ℝ)) := ∫ u in q.2.1..q.2.2, l (q,u)
    have cL : ContDiffOn ℝ n L U := contDiffOn_signedParameterIntegral hU hJ ordConnected_Ioo cl
      contDiffOn_snd.fst contDiffOn_snd.snd (fun _ hq => hq.2.1) (fun _ hq => hq.2.2)
    let D (q : P × (ℝ × ℝ)) := coordinates m (F.tangent (y (q.1,q.2.1)) (w q.1) (q.2.2-q.2.1))
    have cD : ContDiffOn ℝ n D U := ih hO hx hw cy cw m
    refine ⟨fun q => D q + L q, cD.add cL, ?_⟩
    intro q hq
    let line (h : ℝ) := q.1 + h • e
    have hline : ContDiff ℝ 1 line := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hline0 : line 0 = q.1 := by simp [line]
    obtain ⟨r, hr, hlin⟩ := Metric.mem_nhds_iff.mp
      (hline.continuous.continuousAt.eventually_mem (hO.mem_nhds (show line 0 ∈ O from hline0 ▸ hq.1)))
    have hsmall (h : ℝ) (hh : h ∈ Ioo (-r) r) : line h ∈ O :=
      hlin (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hh)
    have hhalf : Icc (-(r/2)) (r/2) ⊆ Ioo (-r) r :=
      fun _ hh => abs_lt.mp ((abs_le.mpr hh).trans_lt (half_lt_self hr))
    have hd₀ (u : ℝ) (hu : u ∈ J) (j : ℕ) :
        HasDerivAt (fun h => coordinates j (y (line h,u))) (coordinates j (a (q.1,u))) 0 := by
      simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, line] using hda (q.1,u) ⟨hq.1,hu⟩ j
    have hb₀ (u : ℝ) (hu : u ∈ J) : SmoothEnergy (b (q,u)) ∧ ∀ j,
        HasDerivAt (fun h => coordinates j (vectorField (F.gradient.linearization
          (y (line h,u)) (F.tangent (y (line 0,q.2.1)) (v q.1) (u-q.2.1)))))
          (coordinates j (b (q,u))) 0 := by
      refine ⟨hb (q,u) ⟨hq,hu⟩, ?_⟩
      have hh : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (y (line h,u)) ∧ SmoothEnergy (y (line h,u)) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with h hh
        exact hy _ ⟨hsmall h hh,hu⟩
      simpa only [hline0] using hbr (q,u) ⟨hq,hu⟩ (fun h => y (line h,u))
        (by simp only [hline0]; rfl) hh (hd₀ u hu)
    have hcy (j : ℕ) : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates j (y (line p.1,p.2))) (Ioo (-r) r ×ˢ J) :=
      ((cx j).of_le h1).comp (f := fun p : ℝ × ℝ => (line p.1,p.2)) ((hline.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd)
        (fun _ hp => ⟨hsmall _ hp.1,hp.2⟩)
    have hs := abs_lt.mpr hq.2.1
    have ht := abs_lt.mpr hq.2.2
    have hbase := W.kernel_base_derivative hδ hr hT hs ht (fun h hh => hx _ (hsmall h hh))
      (hv _ hq.1) hcy hb₀ m
    have hcbase : HasDerivAt (fun h => coordinates m (F.tangent (y (line h,q.2.1))
        (v q.1) (q.2.2-q.2.1))) (L q) 0 := by
      simpa only [hline0, L, l] using hbase
    have hdir := W.direction_derivative hδ (y := fun h => y (line h,q.2.1))
      (v := v ∘ line) (half_pos hr) (sub_date_lt hT hs.le ht.le)
      (fun h hh => ⟨(hy _ ⟨hsmall h (hhalf hh),hq.2.1⟩).2, (hx _ (hsmall h (hhalf hh))).2.2 _ hs.le⟩)
      (fun h hh => hv _ (hsmall h (hhalf hh)))
      (fun j => (cy j).continuousOn.comp (f := fun h : ℝ => (line h,q.2.1)) (hline.continuous.prodMk continuous_const).continuousOn
        (fun h hh => ⟨hsmall h (hhalf hh),hq.2.1⟩))
      (fun j => (cv j).continuousOn.comp (f := line) hline.continuous.continuousOn (fun h hh => hsmall h (hhalf hh)))
      (hw _ hq.1) (hdw _ hq.1) m
    rw [hline0] at hdir
    apply (hdir.add hcbase).congr_of_eventuallyEq
    exact Eventually.of_forall fun h => by simp only [Function.comp_apply, Pi.add_apply, hline0, sub_add_cancel, f, line]
  let b := Module.finBasis ℝ P
  let bt := Module.Basis.singleton Unit ℝ
  let B := b.prod (bt.prod bt)
  apply contDiffOn_of_basis_directions B hU (f := coordinates m ∘ f)
  intro i
  rcases i with i | i | i
  · obtain ⟨D,cD,hd⟩ := hparam (b i)
    have he : B (Sum.inl i) = (b i,0) :=
      Prod.ext (b.prod_apply_inl_fst (bt.prod bt) i) (b.prod_apply_inl_snd (bt.prod bt) i)
    exact ⟨D,cD,fun q hq => by
      obtain ⟨p,s,t⟩ := q
      simpa only [he, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Function.comp_apply] using hd (p,s,t) hq⟩
  · refine ⟨Dₛ,cDₛ,?_⟩
    intro q hq
    obtain ⟨hS,hsize,hbound⟩ := hx _ hq.1
    have hd := W.kernel_source_derivative hδ hS hsize hT hbound (abs_lt.mpr hq.2.1)
      (abs_lt.mpr hq.2.2) (hv _ hq.1) m
    have hline : HasDerivAt (fun h : ℝ => q.2.1+h) 1 0 := (hasDerivAt_id' 0).const_add _
    have hcomp := hd.scomp_of_eq 0 hline (add_zero _).symm
    have he : B (Sum.inr (Sum.inl i)) = (0,(1,0)) := by simp [B, bt]
    obtain ⟨p,s,t⟩ := q
    simpa only [he, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one, mul_zero,
      one_smul, Function.comp_def, f, y, velS, Dₛ] using hcomp
  · refine ⟨coordinates m ∘ velT,cvelT,?_⟩
    intro q hq
    obtain ⟨hS,hsize,hbound⟩ := hx _ hq.1
    have hd := W.kernel_target_derivative hδ hS hsize hT hbound (abs_lt.mpr hq.2.1).le
      (abs_lt.mpr hq.2.2).le (hv _ hq.1) m
    have hline : HasDerivAt (fun h : ℝ => q.2.2+h) 1 0 := (hasDerivAt_id' 0).const_add _
    have hcomp := hd.scomp_of_eq 0 hline (add_zero _).symm
    have he : B (Sum.inr (Sum.inr i)) = (0,(0,1)) := by simp [B, bt]
    obtain ⟨p,s,t⟩ := q
    simpa only [he, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one, mul_zero,
      one_smul, Function.comp_def, f, y, velT] using hcomp

theorem kernel_regular (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hT : 4 * T < F.time / δ) (n : ℕ) : F.KernelRegular δ T n := by
  induction n with
  | zero => exact W.kernel_regular_zero hδ hT
  | succ n ih => exact W.kernel_regular_succ hδ hT ih

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
