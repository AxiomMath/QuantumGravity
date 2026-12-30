import QG.Scalar.Integration.Charts.ProperMotionRegularity

/-! Joint local jets obtained by freezing each actual central chart transversely. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four}

/-- Use the chart of one family and the original development and marked time of the other. -/
def frozenFamilySlice (G F : ConstrainedFamily c Z u old new p) (a b : ℝ) : SliceData :=
  sliceData c (pullback (G.changes a) (F.developments b)) (F.marks b).1

theorem spacePartial_smoothAt {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P × Four → E} {q : P × Four} {n : ℕ}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f q) (v : Four) :
    ContDiffAt ℝ n (fun a : P × Four => fderiv ℝ (fun x => f (a.1, x)) a.2 v) q := by
  let I := (0 : Four →L[ℝ] P).prod (ContinuousLinearMap.id ℝ Four)
  apply ((h.fderiv_right le_rfl).clm_apply (g := fun _ => (0, v)) contDiffAt_const).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with a ha
  have hI : HasFDerivAt (fun x : Four => (a.1, x)) I a.2 :=
    (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id a.2)
  exact DFunLike.congr_fun (((ha.differentiableAt (by positivity)).hasFDerivAt.comp a.2 hI).fderiv) v

private theorem det_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} {n : WithTop ℕ∞}
    {g : E → Matrix ι ι ℝ} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) q) :
    ContDiffAt ℝ n (fun x => (g x).det) q := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg (σ i) i)

private theorem matrixInv_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} {n : WithTop ℕ∞}
    {g : E → Matrix ι ι ℝ} (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) q)
    (hd : (g q).det ≠ 0) (i j : ι) : ContDiffAt ℝ n (fun x => (g x)⁻¹ i j) q := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_smoothAt hg).inv hd).mul (det_smoothAt ?_)
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hk] using hg k l

private theorem admLapse_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Tensor} {q : E} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) q)
    (hpos : 0 < (spatialBlock (g q)).det) (hneg : (g q).det < 0) :
    ContDiffAt ℝ n (fun x => lapseOf (g x)) q ∧ 0 < lapseOf (g q) := by
  have he : (g q)⁻¹ 0 0 = (spatialBlock (g q)).det / (g q).det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]
  have hi : (g q)⁻¹ 0 0 < 0 := he ▸ div_neg_of_pos_of_neg hpos hneg
  have hp : 0 < -((g q)⁻¹ 0 0)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hi)
  exact ⟨(((matrixInv_smoothAt hg hneg.ne 0 0).inv hi.ne).neg).sqrt hp.ne', Real.sqrt_pos.mpr hp⟩

theorem admMomentum_smoothAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → Development} {q : P × Four} {n : ℕ}
    (hg : ∀ (m : ℕ) i j, ContDiffAt ℝ m (fun x : P × Four => (A x.1).1 x.2 i j) q)
    (hφ : ∀ m : ℕ, ContDiffAt ℝ m (fun x : P × Four => (A x.1).2 x.2) q)
    (hpos : 0 < (spatialBlock ((A q.1).1 q.2)).det) (hneg : ((A q.1).1 q.2).det < 0) :
    (∀ i j, ContDiffAt ℝ n (fun x : P × Four => densitized c (A x.1).1 x.2 i j) q) ∧
      ContDiffAt ℝ n (fun x : P × Four => scalarPi (A x.1) x.2) q := by
  let g : P × Four → Tensor := fun x => (A x.1).1 x.2
  let h : P × Four → Mat3 := fun x => spatialBlock (g x)
  let K : P × Four → Mat3 := fun x => Kslice (A x.1).1 x.2
  have hh (m : ℕ) (i j : Axis) : ContDiffAt ℝ m (fun x => h x i j) q := hg m i.succ j.succ
  have hInv (m : ℕ) (i j : Axis) : ContDiffAt ℝ m (fun x => (h x)⁻¹ i j) q :=
    matrixInv_smoothAt (hh m) hpos.ne' i j
  have hShift (m : ℕ) (i : Axis) : ContDiffAt ℝ m (fun x => shiftOf (g x) i) q :=
    ContDiffAt.sum fun j _ => (hInv m i j).mul (hg m 0 j.succ)
  have hN := admLapse_smoothAt (g := g) (hg n) hpos hneg
  have hVol : ContDiffAt ℝ n (fun x => Real.sqrt (h x).det) q :=
    (det_smoothAt (hh n)).sqrt hpos.ne'
  have hdg (k i j : Index) : ContDiffAt ℝ n
      (fun x : P × Four => d4 (fun y => (A x.1).1 y i j) k x.2) q :=
    spacePartial_smoothAt (f := fun x : P × Four => g x i j)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hg (n + 1) i j) _
  have hdV (k : Index) (i : Axis) : ContDiffAt ℝ n
      (fun x : P × Four => d4 (fun y => shiftOf ((A x.1).1 y) i) k x.2) q :=
    spacePartial_smoothAt (f := fun x : P × Four => shiftOf (g x) i)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hShift (n + 1) i) _
  have hK (i j : Axis) : ContDiffAt ℝ n (fun x => K x i j) q := by
    apply ContDiffAt.div _ (contDiffAt_const.mul hN.1) (mul_ne_zero (by norm_num) hN.2.ne')
    exact (hdg 0 i.succ j.succ).sub (ContDiffAt.sum fun k _ =>
      (((hShift n k).mul (hdg k.succ i.succ j.succ)).add ((hh n k j).mul (hdV i.succ k))).add
        ((hh n i k).mul (hdV j.succ k)))
  have hDot : ContDiffAt ℝ n (fun x => dot3 (h x)⁻¹ (K x)) q :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hInv n i j).mul (hK i j)
  have hGrad (i : Index) : ContDiffAt ℝ n
      (fun x : P × Four => d4 (A x.1).2 i x.2) q :=
    spacePartial_smoothAt (f := fun x : P × Four => (A x.1).2 x.2)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hφ (n + 1)) _
  refine ⟨fun i j => ?_, ?_⟩
  · have hm : ContDiffAt ℝ n (fun x => ((h x)⁻¹ * K x * (h x)⁻¹) i j) q := by
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ => (hInv n i b).mul (hK b a)).mul
        (hInv n a j)
    exact (hVol.div_const c.gamma).mul (hm.sub (hDot.mul (hInv n i j)))
  · exact (hVol.div hN.1 hN.2.ne').mul
      ((hGrad 0).sub (ContDiffAt.sum fun i _ => (hShift n i).mul (hGrad i.succ)))

/-- Joint finite-order jets for the two independent line parameters and space.
Both representatives share their base chart and open overlap. -/
theorem frozenFamilySlice_jets (G F : ConstrainedFamily c Z u old new p) (r : Space3)
    (hInside : ProperGauge.basePoint u p r ∈ new) (hTime : (movedMark u p).1 = p.1) (n : ℕ) :
    (∀ i j, ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenFamilySlice G F q.1.1 q.1.2).1 q.2 i j) (0, r)) ∧
    (∀ i j, ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenFamilySlice G F q.1.1 q.1.2).2.1 q.2 i j) (0, r)) ∧
    ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenFamilySlice G F q.1.1 q.1.2).2.2.1 q.2) (0, r) ∧
    ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenFamilySlice G F q.1.1 q.1.2).2.2.2 q.2) (0, r) := by
  let x := ProperGauge.basePoint u p r
  let A : ℝ × ℝ → Development := fun a => pullback (G.changes a.1) (F.developments a.2)
  let q₀ : (ℝ × ℝ) × Four := (0, x)
  have ho := ProperGauge.baseOverlap G
  have hChart (m : ℕ) : ContDiffAt ℝ m (fun q : ℝ × Four => G.changes q.1 q.2) (0, x) :=
    (G.changeSmooth m).contDiffAt ((G.domainOpen.prod ho.newOpen).mem_nhds ⟨G.zero_mem, hInside⟩)
  have hxOld : G.changes 0 x ∈ old := by rw [G.base.2.1]; exact ho.maps hInside
  let Y : (ℝ × ℝ) × Four → ℝ × Four := fun q => (q.1.2, G.changes q.1.1 q.2)
  have hY (m : ℕ) : ContDiffAt ℝ m Y q₀ :=
    contDiffAt_fst.snd.prodMk ((hChart m).comp q₀ (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have hYN : F.domain ×ˢ old ∈ 𝓝 (Y q₀) :=
    (F.domainOpen.prod ho.oldOpen).mem_nhds ⟨F.zero_mem, hxOld⟩
  have hg (m : ℕ) (i j : Index) : ContDiffAt ℝ m (fun q => (A q.1).1 q.2 i j) q₀ := by
    let D (k : Index) : (ℝ × ℝ) × Four → Four := fun q => fderiv ℝ (G.changes q.1.1) q.2 (unit4 k)
    have hD (k : Index) : ContDiffAt ℝ m (D k) q₀ := by
      have hC := spacePartial_smoothAt
        (by simpa only [Nat.cast_add, Nat.cast_one] using hChart (m + 1)) (unit4 k)
      exact hC.comp q₀ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    change ContDiffAt ℝ m (fun q => metricPair ((F.developments q.1.2).1 (G.changes q.1.1 q.2))
      (D i q) (D j q)) q₀
    simp only [metricPair]
    refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
    have hField := ((F.metricSmooth k l m).contDiffAt hYN).comp q₀ (hY m)
    have hI := (coordinate k).contDiff.contDiffAt.comp q₀ (hD i)
    have hJ := (coordinate l).contDiff.contDiffAt.comp q₀ (hD j)
    simpa only [Function.comp_def, coordinate_apply] using (hField.mul hI).mul hJ
  have hφ (m : ℕ) : ContDiffAt ℝ m (fun q => (A q.1).2 q.2) q₀ :=
    ((F.scalarSmooth m).contDiffAt hYN).comp q₀ (hY m)
  have hSig : (spatialBlock ((A q₀.1).1 q₀.2)).PosDef ∧ ((A q₀.1).1 q₀.2).det < 0 := by
    simpa only [A, q₀, Prod.fst_zero, Prod.snd_zero, G.base.2.1, F.base.1] using
      (ho.moved.signature x hInside).2
  have hMom := admMomentum_smoothAt (c := c) (n := n) hg hφ hSig.1.det_pos hSig.2
  let V : (ℝ × ℝ) × Space3 → (ℝ × ℝ) × Four := fun q => (q.1, (F.marks q.1.2).1, q.2)
  have hV₀ : V (0, r) = q₀ := by simp [V, q₀, x, ProperGauge.basePoint, F.base.2.2, hTime]
  have hMark : ContDiffAt ℝ n (fun b => (F.marks b).1) 0 :=
    ((F.markSmooth n).contDiffAt (F.domainOpen.mem_nhds F.zero_mem)).fst
  have hPar : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 => q.1.2) (0, r) := contDiffAt_fst.snd
  have hArg : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 => (F.marks q.1.2).1) (0, r) :=
    hMark.comp (f := fun q : (ℝ × ℝ) × Space3 => q.1.2) (0,r) hPar
  have hV : ContDiffAt ℝ n V (0, r) :=
    contDiffAt_fst.prodMk (hArg.prodMk contDiffAt_snd)
  rw [← hV₀] at hg hφ hMom
  exact ⟨fun i j => (hg n i.succ j.succ).comp (0,r) hV,
    fun i j => (hMom.1 i j).comp (0,r) hV, (hφ n).comp (0,r) hV, hMom.2.comp (0,r) hV⟩

variable (M : Motion Z u p)

/-- Keep the actual central chart while varying the original fields and their mark. -/
def frozenTransverseSlice (c : Constants) (s b : ℝ) (i : Axis) : SliceData :=
  let q := parameterLine (0, 0, 0) i b
  sliceData c (pullback (M.changes (s, 0, 0)) (M.original q.2.1 q.2.2)) (M.mark q.2.1 q.2.2).1

/-- The transported original transverse tangent in the actual central chart. -/
def frozenTransverseTangent (c : Constants) (s : ℝ) (i : Axis) : SliceData :=
  sliceDerivative (fun b => frozenTransverseSlice M c s b i)

theorem frozenTransverseSlice_base {s : ℝ} {i : Axis}
    (hTime : (movedMark (M.changes (s,0,0)) (M.mark 0 0)).1 = (M.mark 0 0).1) :
    frozenTransverseSlice M c s 0 i = M.slice c (s,0,0) := by
  simp only [frozenTransverseSlice, parameterLine_zero, Motion.slice, hTime]

/-- On the source section the frozen tangent is the actual transverse variation. -/
theorem frozenTransverseTangent_source {i : Axis} (hi : i ≠ 0) :
    frozenTransverseTangent M c 0 i = M.tangent c (0,0,0) i := by
  unfold frozenTransverseTangent Motion.tangent
  congr 1
  funext b
  let q := parameterLine (0,0,0) i b
  have hq : q.1 = 0 := by simp [q, parameterLine, hi]
  simp only [frozenTransverseSlice, Motion.slice]
  change sliceData c (pullback (M.changes (0,0,0)) (M.original q.2.1 q.2.2)) (M.mark q.2.1 q.2.2).1 =
    sliceData c (pullback (M.changes q) (M.original q.2.1 q.2.2))
      (movedMark (M.changes q) (M.mark q.2.1 q.2.2)).1
  have he : M.changes q = OpenPartialHomeomorph.refl Four := by
    rw [← Prod.eta q, hq, M.sourceChart]
  rw [he, M.sourceChart]
  rfl

private theorem frozenFamilySlice_represents {s : ℝ} {i : Axis}
    {G F : ConstrainedFamily c (M.original 0 0) (M.changes (s,0,0)) old new (M.mark 0 0)}
    (hG : M.Represents G (s,0,0) 0) (hF : M.Represents F (s,0,0) i) (r : Space3) :
    ∀ᶠ q : (ℝ × ℝ) × Space3 in 𝓝 ((0 : ℝ × ℝ), r),
      frozenFamilySlice G F q.1.1 q.1.2 = frozenTransverseSlice M c (s + q.1.1) q.1.2 i := by
  have ha : Tendsto (fun q : (ℝ × ℝ) × Space3 => q.1.1) (𝓝 (0,r)) (𝓝 0) :=
    continuousAt_fst.fst
  have hb : Tendsto (fun q : (ℝ × ℝ) × Space3 => q.1.2) (𝓝 (0,r)) (𝓝 0) :=
    continuousAt_fst.snd
  filter_upwards [ha.eventually hG, hb.eventually hF] with q hGA hFB
  have hChart : G.changes q.1.1 = M.changes (s + q.1.1,0,0) := by
    simpa [parameterLine] using hGA.2.1
  simp only [frozenFamilySlice, frozenTransverseSlice, hChart, hFB.1, hFB.2.2]
  rfl

/-- The actual central chart and the original transverse family supply
joint local jets of the frozen slice. -/
theorem frozenTransverseSlice_jets {s : ℝ} {i : Axis}
    (h : M.regularPair c (s,0,0) i)
    (hTime : (movedMark (M.changes (s,0,0)) (M.mark 0 0)).1 = (M.mark 0 0).1)
    (r : Space3) (n : ℕ) :
    (∀ k l, ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenTransverseSlice M c q.1.1 q.1.2 i).1 q.2 k l) ((s,0),r)) ∧
    (∀ k l, ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenTransverseSlice M c q.1.1 q.1.2 i).2.1 q.2 k l) ((s,0),r)) ∧
    ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenTransverseSlice M c q.1.1 q.1.2 i).2.2.1 q.2) ((s,0),r) ∧
    ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
      (frozenTransverseSlice M c q.1.1 q.1.2 i).2.2.2 q.2) ((s,0),r) := by
  obtain ⟨old, new, _, G, F, hG, _, hGRep, hFRep⟩ := h
  have hJ := frozenFamilySlice_jets G F r (ProperGauge.basePoint_mem hG.1 r) hTime n
  let V : (ℝ × ℝ) × Space3 → (ℝ × ℝ) × Space3 := fun q => ((q.1.1 - s, q.1.2), q.2)
  have hV₀ : V ((s,0),r) = (0,r) := by simp [V]
  have hV : ContDiffAt ℝ n V ((s,0),r) :=
    ((contDiffAt_fst.fst.sub contDiffAt_const).prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd
  have he := hV.continuousAt.eventually (hV₀.symm ▸ frozenFamilySlice_represents M hGRep hFRep r)
  have hTransfer (f : SliceData → Space3 → ℝ)
      (hf : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 => f (frozenFamilySlice G F q.1.1 q.1.2) q.2)
        (0,r)) : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × Space3 =>
          f (frozenTransverseSlice M c q.1.1 q.1.2 i) q.2) ((s,0),r) := by
    apply ((hV₀.symm ▸ hf).comp ((s,0),r) hV).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    simpa only [Function.comp_def, V, add_comm s, sub_add_cancel] using congrArg (fun B => f B q.2) hq.symm
  exact ⟨fun k l => hTransfer (fun B x => B.1 x k l) (hJ.1 k l),
    fun k l => hTransfer (fun B x => B.2.1 x k l) (hJ.2.1 k l),
    hTransfer (fun B => B.2.2.1) hJ.2.2.1, hTransfer (fun B => B.2.2.2) hJ.2.2.2⟩

private theorem transversePartial_smoothAt {f : (ℝ × ℝ) × Space3 → ℝ} {s : ℝ} {r : Space3}
    {n : ℕ} (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f ((s,0),r)) :
    ContDiffAt ℝ n (fun q : ℝ × Space3 => deriv (fun b => f ((q.1,b),q.2)) 0) (s,r) := by
  let V : ℝ × Space3 → (ℝ × ℝ) × Space3 := fun q => ((q.1,0),q.2)
  let v : (ℝ × ℝ) × Space3 := ((0,1),0)
  have hV : ContDiffAt ℝ n V (s,r) := (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have hD := ((h.fderiv_right le_rfl).clm_apply (g := fun _ => v) contDiffAt_const).comp (s,r) hV
  apply hD.congr_of_eventuallyEq
  have hNear : ∀ᶠ q : ℝ × Space3 in 𝓝 (s,r), ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f (V q) :=
    hV.continuousAt.eventually (h.eventually (by simp))
  filter_upwards [hNear] with q hq
  have hb : HasDerivAt (fun b : ℝ => ((q.1,b),q.2)) v 0 :=
    ((hasDerivAt_const 0 q.1).prodMk (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 q.2)
  exact ((hq.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt 0 hb).deriv

/-- The differentiated frozen slots form one locally smooth family in the
proper parameter and space, using the same original transverse curve at each point. -/
theorem frozenTransverseTangent_jets {s : ℝ} {i : Axis}
    (h : M.regularPair c (s,0,0) i)
    (hTime : (movedMark (M.changes (s,0,0)) (M.mark 0 0)).1 = (M.mark 0 0).1)
    (r : Space3) (n : ℕ) :
    (∀ k l, ContDiffAt ℝ n (fun q : ℝ × Space3 =>
      (frozenTransverseTangent M c q.1 i).1 q.2 k l) (s,r)) ∧
    (∀ k l, ContDiffAt ℝ n (fun q : ℝ × Space3 =>
      (frozenTransverseTangent M c q.1 i).2.1 q.2 k l) (s,r)) ∧
    ContDiffAt ℝ n (fun q : ℝ × Space3 => (frozenTransverseTangent M c q.1 i).2.2.1 q.2) (s,r) ∧
    ContDiffAt ℝ n (fun q : ℝ × Space3 => (frozenTransverseTangent M c q.1 i).2.2.2 q.2) (s,r) := by
  have hJ := frozenTransverseSlice_jets M h hTime r (n+1)
  refine ⟨fun k l => ?_, fun k l => ?_, ?_, ?_⟩
  · simpa only [frozenTransverseTangent, sliceDerivative, Matrix.of_apply] using
      transversePartial_smoothAt (n := n) (by simpa only [Nat.cast_add, Nat.cast_one] using hJ.1 k l)
  · simpa only [frozenTransverseTangent, sliceDerivative, Matrix.of_apply] using
      transversePartial_smoothAt (n := n) (by simpa only [Nat.cast_add, Nat.cast_one] using hJ.2.1 k l)
  · simpa only [frozenTransverseTangent, sliceDerivative] using
      transversePartial_smoothAt (n := n) (by simpa only [Nat.cast_add, Nat.cast_one] using hJ.2.2.1)
  · simpa only [frozenTransverseTangent, sliceDerivative] using
      transversePartial_smoothAt (n := n) (by simpa only [Nat.cast_add, Nat.cast_one] using hJ.2.2.2)

/-- The pairing density of the two frozen transverse tangents is jointly
smooth in the proper parameter and space along the qualifying segment. -/
theorem frozenTransversePairing_smoothAt {O : Set MotionParameter} (hO : IsOpen O)
    (hPath : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s,0,0) ∈ O)
    (hReg : ∀ y ∈ O, M.regularPair c y 1 ∧ M.regularPair c y 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (r : Space3) (n : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × Space3 => pairingDensity
      (frozenTransverseTangent M c q.1 1) (frozenTransverseTangent M c q.1 2) q.2) (s,r) := by
  obtain ⟨U, _, h₀, hT⟩ := regularPatch_movedTime_eq_original hO hPath (fun y hy => (hReg y hy).1)
  have hTime := hT (0,0) h₀ s hs
  have h := hReg _ (hPath s hs)
  have h₁ := frozenTransverseTangent_jets M h.1 hTime r n
  have h₂ := frozenTransverseTangent_jets M h.2 hTime r n
  simp only [pairingDensity, directionAt, QG.Geometry.Hamiltonian.pairing, dot3]
  have h01 := ContDiffAt.sum (s := Finset.univ) fun i : Axis => fun _ =>
    ContDiffAt.sum (s := Finset.univ) fun j : Axis => fun _ => (h₁.1 i j).mul (h₂.2.1 i j)
  have h10 := ContDiffAt.sum (s := Finset.univ) fun i : Axis => fun _ =>
    ContDiffAt.sum (s := Finset.univ) fun j : Axis => fun _ => (h₁.2.1 i j).mul (h₂.1 i j)
  exact (((h01.sub h10).add (h₁.2.2.1.mul h₂.2.2.2)).sub (h₁.2.2.2.mul h₂.2.2.1))

end QG.Scalar.Integration
