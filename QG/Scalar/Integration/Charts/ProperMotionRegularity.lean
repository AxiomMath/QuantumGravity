import QG.Scalar.Integration.Charts.ProperGaugeConfiguration
import QG.Scalar.Integration.Charts.ProperShiftEnd

/-! The marked coordinate time is constant along the actual proper motion lines. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel ProperGauge
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply linear_expansion)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G : ConstrainedFamily c Z u old new p}

private theorem tendsto_profile_zero {f : Space3 → ℝ} {R C : ℝ}
    (h : ∀ r, R < ‖r‖ → bracket r * ‖f r‖ ≤ C) :
    Tendsto f (cocompact Space3) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (max R (C / ε))] with r hr
  have hnorm : ‖r‖ ≤ bracket r := by
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hc := h r ((le_max_left _ _).trans_lt hr)
  have hεr := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hr)
  rw [dist_zero_right]
  by_contra! hf
  exact (not_lt_of_ge ((mul_le_mul hnorm hf hε.le (Real.sqrt_nonneg _)).trans hc))
    (by simpa only [mul_comm] using hεr)

/-- The full base spacetime metric tends to its Minkowski value on the marked slice. -/
theorem movedMetric_tendsto_flat (G : ConstrainedFamily c Z u old new p) :
    Tendsto (fun r => (pullback u Z).1 (basePoint u p r)) (cocompact Space3) (𝓝 flat4) := by
  obtain ⟨I, _, _, h₀, R, _, _, h⟩ := G.ends
  change Tendsto (fun r i j => (pullback u Z).1 (basePoint u p r) i j)
    (cocompact Space3) (𝓝 (fun i j => flat4 i j))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨C, hC⟩ := (h.metric i j).decay 0
  have hf : Tendsto (fun r => (pullback u Z).1 (basePoint u p r) i j - flat4 i j)
      (cocompact Space3) (𝓝 0) := by
    apply tendsto_profile_zero (R := R) (C := C)
    intro r hr
    simpa only [G.base.1, G.base.2.1, G.base.2.2, basePoint, norm_iteratedFDeriv_zero,
      Nat.zero_add, pow_one] using (hC 0 h₀ r hr).1
  simpa only [sub_add_cancel, zero_add] using hf.add_const (flat4 i j)

private def flatDiagonal : Index → ℝ := Fin.cases (-1) (fun _ : Axis => 1)

private theorem flat4_diagonal : flat4 = diagonal flatDiagonal := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  all_goals simp [flat4, flatDiagonal, assemble, Matrix.one_apply, Matrix.diagonal_apply,
    Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private theorem flat4_inv_time : flat4⁻¹ 0 0 = -1 := by
  rw [flat4_diagonal, Matrix.inv_diagonal, Matrix.diagonal_apply_eq]
  have h : flatDiagonal * flatDiagonal = 1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [flatDiagonal, Pi.mul_apply]
  let e : (Index → ℝ)ˣ := ⟨flatDiagonal, flatDiagonal, h, h⟩
  change Ring.inverse (e : Index → ℝ) 0 = -1
  rw [Ring.inverse_unit]
  rfl

private theorem lapseOf_flat_continuous : ContinuousAt lapseOf flat4 := by
  have hdet : flat4.det ≠ 0 := by
    rw [flat4_diagonal, Matrix.det_diagonal, Fin.prod_univ_succ]
    norm_num [flatDiagonal]
  have hInv : ContinuousAt (fun M : Tensor => M⁻¹) flat4 :=
    continuousAt_matrix_inv flat4 (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet)
  have hEntry : Continuous (fun M : Tensor => M 0 0) := continuous_apply_apply 0 0
  have h0 : flat4⁻¹ 0 0 ≠ 0 := by rw [flat4_inv_time]; norm_num
  exact Real.continuous_sqrt.continuousAt.comp ((hEntry.continuousAt.comp hInv).inv₀ h0).neg

private theorem lapseOf_flat : lapseOf flat4 = 1 := by
  rw [lapseOf, flat4_inv_time]
  norm_num

private theorem chartDerivative_tendsto (h : SmoothEnd u (movedMark u p).1) :
    Tendsto (fun r => fderiv ℝ u (basePoint u p r)) (cocompact Space3)
      (𝓝 (1 : Four →L[ℝ] Four)) := by
  have hsum (L : Four →L[ℝ] Four) : (∑ i : Index, (coordinate i).smulRight (L (unit4 i))) = L := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, coordinate_apply]
    exact (linear_expansion L v).symm
  have ht (i : Index) : Tendsto
      (fun r => (coordinate i).smulRight (fderiv ℝ u (basePoint u p r) (unit4 i)))
      (cocompact Space3) (𝓝 ((coordinate i).smulRight ((1 : Four →L[ℝ] Four) (unit4 i)))) := by
    let e := ContinuousLinearMap.smulRightL ℝ Four Four (coordinate i)
    exact e.continuous.continuousAt.tendsto.comp (h.endDerivative (unit4 i))
  simpa only [hsum] using tendsto_finsetSum (Finset.univ : Finset Index) (fun i _ => ht i)

private theorem relativeVelocity_formula (hG : GaugeVariation G) (r : Space3) :
    let q := basePoint u p r
    let v : Four := (deriv (fun a => (movedMark (G.changes a) (G.marks a)).1) 0, 0)
    fderiv ℝ u q (gaugeVelocity G r - v) = deriv (fun a => G.changes a q) 0 := by
  intro q v
  let f := fun s : ℝ × Four => G.changes s.1 s.2
  let L := fderiv ℝ f (0, q)
  have hMem := ((G.domainOpen.prod (baseOverlap G).newOpen).mem_nhds
    (show ((0 : ℝ), q) ∈ G.domain ×ˢ new from ⟨G.zero_mem, basePoint_mem hG r⟩))
  have hF : HasFDerivAt f L (0, q) :=
    (((G.changeSmooth 1).contDiffAt hMem).differentiableAt_one).hasFDerivAt
  have hFixed : HasDerivAt (fun a => G.changes a q) (L (1, 0)) 0 := by
    simpa only [f, Function.comp_def, id_eq] using
      hF.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 q))
  have hSpace : HasFDerivAt (fun z : Four => u z)
      (L.comp ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four))) q := by
    simpa only [f, Function.comp_def, G.base.2.1] using
      hF.comp q ((hasFDerivAt_const (0 : ℝ) q).prodMk (hasFDerivAt_id q))
  have hPoint : HasDerivAt (fun a => movingPoint G (a, r)) v 0 :=
    ((movedMark_smoothAt G.zero_mem 1).fst.differentiableAt_one.hasDerivAt).prodMk
      (hasDerivAt_const 0 r)
  have hMove := (hasDerivAt_id (0 : ℝ)).prodMk hPoint
  have hMove₀ : (0, q) = (id (0 : ℝ), movingPoint G (0, r)) := by rw [id_eq, movingPoint_zero]
  have hY := hF.comp_hasDerivAt_of_eq 0 hMove hMove₀
  have ho := baseOverlap G
  have hU := (G.overlap 0 G.zero_mem).1.smooth 1
  rw [G.base.2.1] at hU
  have hD := (hU.contDiffAt (u.open_source.mem_nhds (ho.newSubset (basePoint_mem hG r))))
  have hR := hD.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (gaugeVelocity_deriv hG r) (relativeSlice_zero hG r).symm
  have hEq : (fun a : ℝ => G.changes a (movingPoint G (a, r))) =ᶠ[𝓝 0]
      (u : Four → Four) ∘ fun a : ℝ => relativeSlice G (a, r) := by
    have hPath : ContinuousAt (fun a : ℝ => (a, r)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hPath.eventually (originalSlice_mem hG r)] with a ha
    exact (u.right_inv (ho.oldSubset ha)).symm
  have he := hR.unique (hY.congr_of_eventuallyEq hEq.symm)
  rw [map_sub, he, hSpace.fderiv, hFixed.deriv]
  change L (1, v) - L (0, v) = L (1, 0)
  rw [← map_sub]
  simp

private theorem velocity_tendsto_zero_of_chartDerivative
    {w : Space3 → Four} {J : Space3 → Four →L[ℝ] Four}
    (hT : Tendsto J (cocompact Space3) (𝓝 1))
    (hFixed : Tendsto (fun r => J r (w r)) (cocompact Space3) (𝓝 0)) :
    Tendsto w (cocompact Space3) (𝓝 0) := by
  have hNear : Tendsto (fun r => ‖1 - J r‖) (cocompact Space3) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (tendsto_const_nhds (x := (1 : Four →L[ℝ] Four))).sub hT |>.norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := hNear.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsmall' := Metric.tendsto_nhds.mp hFixed (ε / 2) (half_pos hε)
  filter_upwards [hsmall, hsmall'] with r hr hf
  rw [dist_zero_right] at hf ⊢
  have he : w r = J r (w r) + (1 - J r) (w r) := by
    simp only [_root_.sub_apply, one_apply_eq_self, add_sub_cancel]
  have hnorm := (norm_add_le (J r (w r)) ((1 - J r) (w r))).trans
    (add_le_add_right ((ContinuousLinearMap.le_opNorm (1 - J r) (w r)).trans
      (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))) _)
  rw [← he] at hnorm
  linarith

/-- At the spatial end the actual relative gauge velocity retains only the
rate of the moved marked time. -/
theorem gaugeVelocity_tendsto_movedTimeRate (hG : GaugeVariation G) :
    Tendsto (gaugeVelocity G) (cocompact Space3)
      (𝓝 ((deriv (fun a => (movedMark (G.changes a) (G.marks a)).1) 0, 0) : Four)) := by
  let v : Four := (deriv (fun a => (movedMark (G.changes a) (G.marks a)).1) 0, 0)
  let J := fun r => fderiv ℝ u (basePoint u p r)
  let w := fun r => gaugeVelocity G r - v
  have hFixed : Tendsto (fun r => J r (w r)) (cocompact Space3) (𝓝 0) := by
    exact G.infinitesimal.1.congr' (.of_forall fun r => (relativeVelocity_formula hG r).symm)
  have hs := (G.overlap 0 G.zero_mem).1
  rw [G.base.2.1, G.base.2.2] at hs
  have hw := velocity_tendsto_zero_of_chartDerivative (chartDerivative_tendsto hs) hFixed
  simpa only [w, sub_add_cancel, zero_add] using hw.add_const v

/-- Change of the chart alone at the frozen base slice time. -/
def fixedTimeChartVelocity (G : ConstrainedFamily c Z u old new p) (r : Space3) : Four :=
  deriv (fun a => u.symm (G.changes a (basePoint u p r))) 0

/-- The isolated chart component of any regular slice variation decays
at spatial infinity. This keeps both the original data and time fixed
when differentiating the chart. -/
theorem fixedTimeChartVelocity_tendsto_zero (hF : SliceVariation G) :
    Tendsto (fixedTimeChartVelocity G) (cocompact Space3) (𝓝 0) := by
  have hs := (G.overlap 0 G.zero_mem).1
  rw [G.base.2.1, G.base.2.2] at hs
  apply velocity_tendsto_zero_of_chartDerivative (chartDerivative_tendsto hs)
  apply G.infinitesimal.1.congr'
  filter_upwards [] with r
  let q := basePoint u p r
  let f := fun a : ℝ => G.changes a q
  have ho := baseOverlap G
  have hq : q ∈ new := by
    simpa only [q, basePoint, G.base.2.1, G.base.2.2] using hF.inside.self_of_nhds r
  have hf₀ : f 0 = u q := by simp only [f, G.base.2.1]
  have hT : IsOpen u.target := u.open_target
  have hf : DifferentiableAt ℝ f 0 := by
    have h := ((G.changeSmooth 1).contDiffAt ((G.domainOpen.prod ho.newOpen).mem_nhds
      (show ((0 : ℝ),q) ∈ G.domain ×ˢ new from ⟨G.zero_mem,hq⟩))).differentiableAt_one
    have hi : DifferentiableAt ℝ (fun a : ℝ => (a,q)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const q)
    exact h.comp 0 hi
  have hI : DifferentiableAt ℝ (u.symm : Four → Four) (f 0) :=
    ((hs.smoothInverse 1).contDiffAt (hT.mem_nhds (hf₀ ▸ ho.oldSubset (ho.maps hq)))).differentiableAt_one
  have hx₀ : u.symm (f 0) = q := by rw [hf₀, u.left_inv (ho.newSubset hq)]
  have hU : DifferentiableAt ℝ (u : Four → Four) (u.symm (f 0)) := by
    rw [hx₀]
    exact ((hs.smooth 1).contDiffAt (u.open_source.mem_nhds (ho.newSubset hq))).differentiableAt_one
  have hComp := hU.hasFDerivAt.comp_hasDerivAt 0
    ((hI.comp 0 hf).hasDerivAt : HasDerivAt (u.symm ∘ f) (fixedTimeChartVelocity G r) 0)
  have he : (u : Four → Four) ∘ u.symm ∘ f =ᶠ[𝓝 0] f := by
    have hPt : f 0 ∈ u.target := hf₀ ▸ ho.oldSubset (ho.maps hq)
    filter_upwards [hf.continuousAt.eventually (hT.mem_nhds hPt)] with a ha
    exact u.right_inv ha
  have hRate : HasDerivAt f (fderiv ℝ u (u.symm (f 0)) (fixedTimeChartVelocity G r)) 0 :=
    hComp.congr_of_eventuallyEq he.symm
  rw [hx₀] at hRate
  change deriv f 0 = _
  exact hRate.deriv

/-- A vertical variation has zero instantaneous motion of the marked time. -/
theorem movedTime_hasDerivAt_zero (hG : Vertical G) :
    HasDerivAt (fun a => (movedMark (G.changes a) (G.marks a)).1) 0 0 := by
  have hn := lapseOf_flat_continuous.tendsto.comp (movedMetric_tendsto_flat G)
  rw [lapseOf_flat] at hn
  have hX := (continuous_fst.continuousAt.tendsto.comp (gaugeVelocity_tendsto_movedTimeRate hG.1))
  have hS := hn.mul hX
  simp only [one_mul] at hS
  have hL := hS.congr' (.of_forall fun r => (smearing_lapse hG.1 r).symm)
  have hzero := tendsto_nhds_unique hL hG.2.1
  have hd := (movedMark_smoothAt G.zero_mem 1).fst.differentiableAt_one.hasDerivAt
  exact hd.congr_deriv hzero

variable {M : Motion Z u p} {y : MotionParameter} {i : Axis}

/-- The representative's zero time derivative transfers to the actual proper-motion line. -/
theorem regularPair_movedTime_hasDerivAt (h : M.regularPair c y i) :
    HasDerivAt (fun s : ℝ => (movedMark (M.changes (s, y.2)) (M.mark y.2.1 y.2.2)).1) 0 y.1 := by
  obtain ⟨old, new, _, G, _, hG, _, hRep, _⟩ := h
  have ht : HasDerivAt (fun a => (movedMark (M.changes (y.1 + a, y.2)) (M.mark y.2.1 y.2.2)).1)
      0 0 := by
    apply (movedTime_hasDerivAt_zero hG).congr_of_eventuallyEq
    filter_upwards [hRep] with a ha
    rw [ha.2.1, ha.2.2]
    simp [parameterLine]
  simpa only [Function.comp_def, id_eq, add_sub_cancel, zero_mul] using
    ht.comp_of_eq y.1 ((hasDerivAt_id y.1).sub_const y.1) (sub_self y.1).symm

/-- On every qualifying proper interval at fixed transverse parameters,
the actual moved marked time equals its value at the initial endpoint. -/
theorem regularPair_movedTime_eq_on_interval {a b : ℝ} {z : ℝ × ℝ}
    (h : ∀ s ∈ Set.Icc a b, M.regularPair c (s, z) i) (s : ℝ) (hs : s ∈ Set.Icc a b) :
    (movedMark (M.changes (s, z)) (M.mark z.1 z.2)).1 =
      (movedMark (M.changes (a, z)) (M.mark z.1 z.2)).1 := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) := regularPair_movedTime_hasDerivAt (h t ht)
  exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) s hs

/-- The qualifying patch freezes the moved marked time to the original
marked time on the entire proper interval and a common transverse neighborhood. -/
theorem regularPatch_movedTime_eq_original {O : Set MotionParameter} (hO : IsOpen O)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s, 0, 0) ∈ O)
    (h : ∀ y ∈ O, M.regularPair c y i) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
      ∀ z ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (movedMark (M.changes (s, z)) (M.mark z.1 z.2)).1 = (M.mark z.1 z.2).1 := by
  have hProd : Set.Icc (0 : ℝ) 1 ×ˢ ({(0, 0)} : Set (ℝ × ℝ)) ⊆ O := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    cases Set.mem_singleton_iff.mp hz
    exact hpath s hs
  obtain ⟨V, U, _, hU, hV, h₀, hVU⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton hO hProd
  refine ⟨U, hU, h₀ rfl, fun z hz s hs => ?_⟩
  rw [regularPair_movedTime_eq_on_interval (fun t ht => h (t, z) (hVU ⟨hV ht, hz⟩)) s hs,
    M.sourceChart]
  rfl

/-- A represented motion line has joint line-parameter and spatial
regularity in each actual canonical slot. -/
theorem representedSlice_smoothAt {Z₀ : Development} {u₀ : OpenPartialHomeomorph Four Four}
    {p₀ : Four} {F : ConstrainedFamily c Z₀ u₀ old new p₀} (hF : SliceVariation F)
    (hRep : M.Represents F y i) (r : Space3) (n : ℕ) :
    (∀ k l, ContDiffAt ℝ n (fun q : ℝ × Space3 => (M.slice c (parameterLine y i q.1)).1 q.2 k l)
      (0, r)) ∧
    (∀ k l, ContDiffAt ℝ n (fun q : ℝ × Space3 => (M.slice c (parameterLine y i q.1)).2.1 q.2 k l)
      (0, r)) ∧
    ContDiffAt ℝ n (fun q : ℝ × Space3 => (M.slice c (parameterLine y i q.1)).2.2.1 q.2) (0, r) ∧
    ContDiffAt ℝ n (fun q : ℝ × Space3 => (M.slice c (parameterLine y i q.1)).2.2.2 q.2) (0, r) := by
  obtain ⟨A, hA, _, hSmooth⟩ := exists_smooth_movedSlice hF
  have he := hA.trans (hRep.slice_eq M)
  have hJoint : ∀ᶠ q : ℝ × Space3 in 𝓝 ((0 : ℝ), r), A q.1 = M.slice c (parameterLine y i q.1) :=
    (continuousAt_fst : Tendsto (Prod.fst : ℝ × Space3 → ℝ) (𝓝 (0, r)) (𝓝 0)).eventually he
  have hTransfer (f : SliceData → Space3 → ℝ)
      (hf : ContDiff ℝ n (fun q : ℝ × Space3 => f (A q.1) q.2)) :
      ContDiffAt ℝ n (fun q : ℝ × Space3 => f (M.slice c (parameterLine y i q.1)) q.2) (0, r) :=
    hf.contDiffAt.congr_of_eventuallyEq (hJoint.mono fun q hq => congrArg (fun B => f B q.2) hq.symm)
  exact ⟨fun k l => hTransfer (fun B x => B.1 x k l) ((hSmooth n).1 k l),
    fun k l => hTransfer (fun B x => B.2.1 x k l) ((hSmooth n).2.1 k l),
    hTransfer (fun B => B.2.2.1) (hSmooth n).2.2.1,
    hTransfer (fun B => B.2.2.2) (hSmooth n).2.2.2⟩

private theorem profile_zeroth_uniform {I : Set ℝ} {R : ℝ} {k : ℕ} {f : ℝ → Function3}
    (h : QG.Canonical.EndFamily.Profile I R k f) :
    ∃ C : ℝ, ∀ a ∈ I, ∀ r, R < ‖r‖ → bracket r ^ k * ‖f a r‖ ≤ C ∧
      bracket r ^ k * ‖deriv (fun b => f b r) a‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.decay 0
  exact ⟨C, fun a ha r hr => by
    simpa only [zero_add, norm_iteratedFDeriv_zero] using hC a ha r hr⟩

private theorem movedSlice_eventually_exterior (G : ConstrainedFamily c Z u old new p) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ℝ),
      MovedSliceExterior (G.movedSlice a) (sliceDerivative (fun b => G.movedSlice (a + b))) R C := by
  obtain ⟨I, _, hI, h₀, R, hR, _, h⟩ := G.ends
  choose g hg using fun i j : Axis => profile_zeroth_uniform (h.metric i.succ j.succ)
  choose P hP using fun i j : Axis => profile_zeroth_uniform (h.momentum i j)
  obtain ⟨S, hS⟩ := profile_zeroth_uniform h.scalar
  obtain ⟨T, hT⟩ := profile_zeroth_uniform h.scalarMomentum
  obtain ⟨Cg, hCg⟩ := (Set.finite_range fun a : Axis × Axis => g a.1 a.2).bddAbove
  obtain ⟨CP, hCP⟩ := (Set.finite_range fun a : Axis × Axis => P a.1 a.2).bddAbove
  let C := max 1 (max (max Cg CP) (max S T))
  have hCg' : Cg ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCP' : CP ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hS' : S ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT' : T ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R, hR, C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hI.mem_nhds h₀] with a ha
  have hShift (f : SliceData → ℝ) : deriv (fun b => f (G.movedSlice (a + b))) 0 =
      deriv (fun b => f (G.movedSlice b)) a := by
    simpa only [add_zero] using deriv_comp_const_add (fun b => f (G.movedSlice b)) a (0 : ℝ)
  constructor
  · intro r hr i j
    have hb : g i j ≤ C := (hCg ⟨(i,j),rfl⟩).trans hCg'
    have hB := hg i j a ha r hr
    rw [deriv_sub_const] at hB
    refine ⟨?_, ?_⟩
    · simpa only [ConstrainedFamily.movedSlice, sliceData, QG.Canonical.Lab.sliceMetric,
        spatialBlock, Matrix.submatrix_apply, pow_one] using hB.1.trans hb
    · simp only [sliceDerivative, Matrix.of_apply, hShift (fun A => A.1 r i j)]
      simpa only [ConstrainedFamily.movedSlice, sliceData, QG.Canonical.Lab.sliceMetric,
        spatialBlock, Matrix.submatrix_apply, pow_one] using hB.2.trans hb
  · intro r hr i j
    have hb : P i j ≤ C := (hCP ⟨(i,j),rfl⟩).trans hCP'
    have hB := hP i j a ha r hr
    simp only [sliceDerivative, Matrix.of_apply, hShift (fun A => A.2.1 r i j)]
    exact ⟨hB.1.trans hb, hB.2.trans hb⟩
  · intro r hr
    have hB := hS a ha r hr
    simp only [sliceDerivative, hShift (fun A => A.2.2.1 r)]
    simpa only [pow_one, ConstrainedFamily.movedSlice, sliceData] using
      And.intro (hB.1.trans hS') (hB.2.trans hS')
  · intro r hr
    have hB := hT a ha r hr
    simp only [sliceDerivative, hShift (fun A => A.2.2.2 r)]
    exact ⟨hB.1.trans hT', hB.2.trans hT'⟩

private theorem parameterLine_shift (y : MotionParameter) (j : Axis) (s a : ℝ) :
    parameterLine (parameterLine y j s) j a = parameterLine y j (s + a) := by
  fin_cases j <;> simp [parameterLine, add_assoc]

private theorem represented_exterior_loc {y : MotionParameter} {j : Axis} {s : ℝ}
    {Z₀ : Development} {u₀ : OpenPartialHomeomorph Four Four} {p₀ : Four}
    {old new : Set Four} {F : ConstrainedFamily c Z₀ u₀ old new p₀}
    (hRep : M.Represents F (parameterLine y j s) j) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 s,
      MovedSliceExterior (M.slice c (parameterLine y j t)) (M.tangent c (parameterLine y j t) j) R C := by
  obtain ⟨R, hR, C, hC, hB⟩ := movedSlice_eventually_exterior F
  obtain ⟨V, hVE, hVO, hV0⟩ := mem_nhds_iff.mp (hRep.slice_eq M)
  have hEq (a : ℝ) (ha : a ∈ V) : F.movedSlice a = M.slice c (parameterLine y j (s+a)) := by
    have h := hVE ha
    change F.movedSlice a = M.slice c (parameterLine (parameterLine y j s) j a) at h
    rw [parameterLine_shift] at h
    exact h
  have hA : ∀ᶠ a in 𝓝 (0 : ℝ),
      MovedSliceExterior (M.slice c (parameterLine y j (s+a)))
        (M.tangent c (parameterLine y j (s+a)) j) R C := by
    filter_upwards [hVO.mem_nhds hV0, hB] with a ha hEx
    have hTang : (fun b => F.movedSlice (a+b)) =ᶠ[𝓝 0]
        fun b => M.slice c (parameterLine (parameterLine y j (s+a)) j b) := by
      have hc : ContinuousAt (fun b : ℝ => a + b) 0 := continuousAt_const.add continuousAt_id
      have hVn : V ∈ 𝓝 ((fun b : ℝ => a+b) 0) := by simpa only [add_zero] using hVO.mem_nhds ha
      filter_upwards [hc.eventually hVn] with b hb
      rw [hEq _ hb, parameterLine_shift, add_assoc]
    rw [hEq a ha, sliceDerivative_congr hTang] at hEx
    exact hEx
  refine ⟨R, hR, C, hC, ?_⟩
  have hShift : ContinuousAt (fun t : ℝ => t - s) s := continuousAt_id.sub continuousAt_const
  have hA' : ∀ᶠ a in 𝓝 ((fun t : ℝ => t - s) s),
      MovedSliceExterior (M.slice c (parameterLine y j (s+a)))
        (M.tangent c (parameterLine y j (s+a)) j) R C := by
    simpa only [sub_self] using hA
  simpa only [add_comm s (_ - s), sub_add_cancel] using hShift.eventually hA'

private theorem exterior_mono {A T : SliceData} {R C R' C' : ℝ}
    (h : MovedSliceExterior A T R C) (hR : R ≤ R') (hC : C ≤ C') :
    MovedSliceExterior A T R' C' := by
  have hb {a b : ℝ} (h : a ≤ C ∧ b ≤ C) : a ≤ C' ∧ b ≤ C' :=
    ⟨h.1.trans hC, h.2.trans hC⟩
  exact ⟨fun r hr i j => hb (h.metric r (hR.trans_lt hr) i j),
    fun r hr i j => hb (h.momentum r (hR.trans_lt hr) i j),
    fun r hr => hb (h.scalar r (hR.trans_lt hr)),
    fun r hr => hb (h.scalarMomentum r (hR.trans_lt hr))⟩

set_option maxHeartbeats 400000 in
/-- On a compact subset of one parameter line, one exterior radius and
constant control the actual slices and the tangents along that line. -/
theorem regularPair_lineExterior_uniform {K : Set ℝ} {y : MotionParameter} {j : Axis}
    (hK : IsCompact K) (h : ∀ s ∈ K, M.regularPair c (parameterLine y j s) j) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ s ∈ K,
      MovedSliceExterior (M.slice c (parameterLine y j s)) (M.tangent c (parameterLine y j s) j) R C := by
  classical
  have hL (s : K) : ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 (s : ℝ),
      MovedSliceExterior (M.slice c (parameterLine y j t)) (M.tangent c (parameterLine y j t) j) R C := by
    obtain ⟨_, _, _, _, _, _, _, _, hRep⟩ := h s s.property
    exact represented_exterior_loc hRep
  choose R hR C hC hL using hL
  let V (s : K) := {t : ℝ |
    MovedSliceExterior (M.slice c (parameterLine y j t)) (M.tangent c (parameterLine y j t) j) (R s) (C s)}
  have hV : K ⊆ ⋃ s : K, interior (V s) := by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.mpr (hL ⟨s, hs⟩)⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover (fun s : K => interior (V s)) (fun _ => isOpen_interior) hV
  let R' := 1 + ∑ s ∈ J, R s
  let C' := 1 + ∑ s ∈ J, C s
  have hR' : 0 < R' := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ => (hR s).le)
  have hC' : 0 < C' := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ => (hC s).le)
  refine ⟨R', hR', C', hC', fun s hs => ?_⟩
  obtain ⟨t, ht, hVt⟩ := Set.mem_iUnion₂.mp (hJ hs)
  have hRt : R t ≤ R' := (Finset.single_le_sum (fun a _ => (hR a).le) ht).trans (by simp [R'])
  have hCt : C t ≤ C' := (Finset.single_le_sum (fun a _ => (hC a).le) ht).trans (by simp [C'])
  have htV : s ∈ V t := interior_subset hVt
  exact exterior_mono htV hRt hCt

/-- On a compact set of proper times at fixed transverse parameters, a
single exterior radius and constant control the actual slices and their
proper-motion tangents. -/
theorem regularPair_gaugeExterior_uniform {K : Set ℝ} {z : ℝ × ℝ} (hK : IsCompact K)
    (h : ∀ s ∈ K, M.regularPair c (s,z) i) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ s ∈ K,
      MovedSliceExterior (M.slice c (s,z)) (M.tangent c (s,z) 0) R C := by
  have hReg (s : ℝ) (hs : s ∈ K) : M.regularPair c (s,z) 0 := by
    obtain ⟨old, new, hP, G, _, hG, _, hRG, _⟩ := h s hs
    exact ⟨old, new, hP, G, G, hG, hG.1.toSliceVariation, hRG, hRG⟩
  have hLine (s : ℝ) : parameterLine (0,z) 0 s = (s,z) := by simp [parameterLine]
  simpa only [hLine] using
    regularPair_lineExterior_uniform (M := M) (c := c) (y := (0,z)) (j := 0) hK
      (fun s hs => (hLine s).symm ▸ hReg s hs)

end QG.Scalar.Integration
