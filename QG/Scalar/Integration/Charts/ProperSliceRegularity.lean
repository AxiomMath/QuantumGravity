import QG.Scalar.Integration.Charts.ProperCompactSmearing

/-! Joint jets of the actual metric on a regular proper overlap. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {F : ConstrainedFamily c Z u old new p}

private def spacetimeInclusion : Four →L[ℝ] ℝ × Four :=
  (0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)

private theorem fderiv_spacetime_slot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Four → E} {q : ℝ × Four} (h : DifferentiableAt ℝ f q) (v : Four) :
    fderiv ℝ (fun x => f (q.1, x)) q.2 v = fderiv ℝ f q (0, v) := by
  have hι : HasFDerivAt (fun x : Four => (q.1, x)) spacetimeInclusion q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp q.2 hι).fderiv v

private theorem spacetimePartial_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Four → E} {q : ℝ × Four} {n : ℕ}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f q) (v : Four) :
    ContDiffAt ℝ n (fun a : ℝ × Four => fderiv ℝ (fun x => f (a.1, x)) a.2 v) q := by
  apply ((h.fderiv_right le_rfl).clm_apply (g := fun _ => (0, v)) contDiffAt_const).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with a ha
  exact fderiv_spacetime_slot (ha.differentiableAt (by positivity)) v

private theorem coordinate_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Four} {a : E} {n : ℕ} (hU : ContDiffAt ℝ n U a) (i : Index) :
    ContDiffAt ℝ n (fun x => at4 (U x) i) a := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hU.fst
  · exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp a hU.snd

/-- Smoothness of a jointly varying spacetime chart at its actual moving mark. -/
theorem movedMark_smoothAt {a : ℝ} (ha : a ∈ F.domain) (n : ℕ) :
    ContDiffAt ℝ n (fun s => movedMark (F.changes s) (F.marks s)) a := by
  have ho := (F.overlap a ha).2
  have hm := (F.markSmooth n).contDiffAt (F.domainOpen.mem_nhds ha)
  have hmem : (a, F.marks a) ∈ F.domain ×ˢ old := ⟨ha, ho.mark⟩
  have hi := (F.inverseSmooth n).contDiffAt ((F.domainOpen.prod ho.oldOpen).mem_nhds hmem)
  exact hi.comp a (contDiffAt_id.prodMk hm)

/-- The pulled back metric is smooth jointly in the actual family parameter
and the spacetime location on the common open overlap. -/
theorem movedMetric_smoothAt {q : ℝ × Four} (ha : q.1 ∈ F.domain) (hx : q.2 ∈ new)
    (n : ℕ) (i j : Index) :
    ContDiffAt ℝ n (fun a : ℝ × Four => (pullback (F.changes a.1) (F.developments a.1)).1 a.2 i j) q := by
  have ho := (F.overlap q.1 ha).2
  have hq := (F.domainOpen.prod ho.newOpen).mem_nhds (show q ∈ F.domain ×ˢ new from ⟨ha, hx⟩)
  have hU := (F.changeSmooth n).contDiffAt hq
  have hU' : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (fun a : ℝ × Four => F.changes a.1 a.2) q := by
    simpa only [Nat.cast_add, Nat.cast_one] using (F.changeSmooth (n + 1)).contDiffAt hq
  have hmem : (q.1, F.changes q.1 q.2) ∈ F.domain ×ˢ old := ⟨ha, ho.maps hx⟩
  have hg (k l : Index) : ContDiffAt ℝ n
      (fun a : ℝ × Four => (F.developments a.1).1 a.2 k l) (q.1, F.changes q.1 q.2) :=
    (F.metricSmooth k l n).contDiffAt ((F.domainOpen.prod ho.oldOpen).mem_nhds hmem)
  change ContDiffAt ℝ n (fun a : ℝ × Four => metricPair ((F.developments a.1).1 (F.changes a.1 a.2))
    (fderiv ℝ (F.changes a.1) a.2 (unit4 i)) (fderiv ℝ (F.changes a.1) a.2 (unit4 j))) q
  refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
  have hG : ContDiffAt ℝ n
      (fun a : ℝ × Four => (F.developments a.1).1 (F.changes a.1 a.2) k l) q := by
    have hcomp := (hg k l).comp q (contDiffAt_fst.prodMk hU)
    exact hcomp
  exact (hG.mul (coordinate_smoothAt (spacetimePartial_smoothAt hU' (unit4 i)) k)).mul
    (coordinate_smoothAt (spacetimePartial_smoothAt hU' (unit4 j)) l)

/-- The pulled back scalar has joint jets of every finite order on the same overlap. -/
theorem movedScalar_smoothAt {q : ℝ × Four} (ha : q.1 ∈ F.domain) (hx : q.2 ∈ new)
    (n : ℕ) :
    ContDiffAt ℝ n (fun a : ℝ × Four => (pullback (F.changes a.1) (F.developments a.1)).2 a.2) q := by
  have ho := (F.overlap q.1 ha).2
  have hq := (F.domainOpen.prod ho.newOpen).mem_nhds (show q ∈ F.domain ×ˢ new from ⟨ha, hx⟩)
  have hU := (F.changeSmooth n).contDiffAt hq
  have hp := (F.scalarSmooth n).contDiffAt
    ((F.domainOpen.prod ho.oldOpen).mem_nhds (show (q.1, F.changes q.1 q.2) ∈ F.domain ×ˢ old from
      ⟨ha, ho.maps hx⟩))
  exact hp.comp q (contDiffAt_fst.prodMk hU)

private theorem matrixDet_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E} {n : WithTop ℕ∞}
    {g : E → Matrix ι ι ℝ} (hg : ∀ i j, ContDiffAt ℝ n (fun b => g b i j) a) :
    ContDiffAt ℝ n (fun b => (g b).det) a := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod (s : Finset ι) : ContDiffAt ℝ n (fun b => ∏ i ∈ s, g b (σ i) i) a := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hg (σ i) i).mul ih
  exact hprod _

private theorem matrixInv_smoothAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E} {n : WithTop ℕ∞}
    {g : E → Matrix ι ι ℝ} (hg : ∀ i j, ContDiffAt ℝ n (fun b => g b i j) a)
    (hdet : (g a).det ≠ 0) (i j : ι) : ContDiffAt ℝ n (fun b => (g b)⁻¹ i j) a := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((matrixDet_smoothAt hg).inv hdet).mul (matrixDet_smoothAt ?_)
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hk] using hg k l

private theorem lapse_smoothAt {g : ℝ × Four → Tensor} {q : ℝ × Four} {n : ℕ}
    (hg : ∀ i j, ContDiffAt ℝ n (fun b => g b i j) q)
    (hpos : 0 < (spatialBlock (g q)).det) (hneg : (g q).det < 0) :
    ContDiffAt ℝ n (fun b => lapseOf (g b)) q ∧ 0 < lapseOf (g q) := by
  have hei : (g q)⁻¹ 0 0 = (spatialBlock (g q)).det / (g q).det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]
  have hi : (g q)⁻¹ 0 0 < 0 := hei ▸ div_neg_of_pos_of_neg hpos hneg
  have hp : 0 < -((g q)⁻¹ 0 0)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hi)
  exact ⟨(((matrixInv_smoothAt hg hneg.ne 0 0).inv hi.ne).neg).sqrt hp.ne', Real.sqrt_pos.mpr hp⟩

/-- Smoothness of the actual ADM gravitational momentum density on the moving overlap. -/
theorem movedDensitized_smoothAt {q : ℝ × Four} (ha : q.1 ∈ F.domain) (hx : q.2 ∈ new)
    (n : ℕ) (i j : Axis) :
    ContDiffAt ℝ n (fun a : ℝ × Four => densitized c
      (pullback (F.changes a.1) (F.developments a.1)).1 a.2 i j) q := by
  let g : ℝ → Metric4 := fun a => (pullback (F.changes a) (F.developments a)).1
  let h : ℝ × Four → Mat3 := fun a => spatialBlock (g a.1 a.2)
  let K : ℝ × Four → Mat3 := fun a => Kslice (g a.1) a.2
  have hSig := ((F.overlap q.1 ha).2.moved.signature q.2 hx)
  have hpos : 0 < (h q).det := hSig.2.1.det_pos
  have hneg : (g q.1 q.2).det < 0 := hSig.2.2
  have hg (a b : Index) := movedMetric_smoothAt (F := F) ha hx n a b
  have hh' (a b : Axis) (m : ℕ) : ContDiffAt ℝ m (fun x => h x a b) q :=
    movedMetric_smoothAt ha hx m a.succ b.succ
  have hInv (a b : Axis) := matrixInv_smoothAt (fun k l => hh' k l n) hpos.ne' a b
  have hshift (m : ℕ) (a : Axis) : ContDiffAt ℝ m (fun b => shiftOf (g b.1 b.2) a) q :=
    ContDiffAt.sum fun k _ => (matrixInv_smoothAt (fun i j => hh' i j m) hpos.ne' a k).mul
      (movedMetric_smoothAt ha hx m 0 k.succ)
  have hN := lapse_smoothAt (g := fun a => g a.1 a.2) hg hpos hneg
  have hdg (k a b : Index) : ContDiffAt ℝ n (fun x : ℝ × Four => d4 (fun y => g x.1 y a b) k x.2) q :=
    spacetimePartial_smoothAt (f := fun x => g x.1 x.2 a b)
      (by simpa only [Nat.cast_add, Nat.cast_one] using movedMetric_smoothAt (F := F) ha hx (n+1) a b) _
  have hdV (k : Index) (a : Axis) : ContDiffAt ℝ n
      (fun x : ℝ × Four => d4 (fun y => shiftOf (g x.1 y) a) k x.2) q :=
    spacetimePartial_smoothAt (f := fun x => shiftOf (g x.1 x.2) a)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hshift (n+1) a) _
  have hK (a b : Axis) : ContDiffAt ℝ n (fun x => K x a b) q := by
    apply ContDiffAt.div _ (contDiffAt_const.mul hN.1) (mul_ne_zero (by norm_num) hN.2.ne')
    exact (hdg 0 a.succ b.succ).sub (ContDiffAt.sum fun k _ =>
      (((hshift n k).mul (hdg k.succ a.succ b.succ)).add ((hh' k b n).mul (hdV a.succ k))).add
        ((hh' a k n).mul (hdV b.succ k)))
  have hdot : ContDiffAt ℝ n (fun x => dot3 (h x)⁻¹ (K x)) q :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hInv a b).mul (hK a b)
  have hmul : ContDiffAt ℝ n (fun x => ((h x)⁻¹ * K x * (h x)⁻¹) i j) q := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ => (hInv i b).mul (hK b a)).mul (hInv a j)
  have hvol := ((matrixDet_smoothAt (fun a b => hh' a b n)).sqrt hpos.ne').div_const c.gamma
  exact hvol.mul (hmul.sub (hdot.mul (hInv i j)))

/-- Smoothness of the actual ADM scalar momentum density on the moving overlap. -/
theorem movedScalarPi_smoothAt {q : ℝ × Four} (ha : q.1 ∈ F.domain) (hx : q.2 ∈ new)
    (n : ℕ) :
    ContDiffAt ℝ n (fun a : ℝ × Four => scalarPi (pullback (F.changes a.1) (F.developments a.1)) a.2) q := by
  let g : ℝ × Four → Tensor := fun a => (pullback (F.changes a.1) (F.developments a.1)).1 a.2
  let φ : ℝ × Four → ℝ := fun a => (pullback (F.changes a.1) (F.developments a.1)).2 a.2
  let h : ℝ × Four → Mat3 := fun a => spatialBlock (g a)
  have hSig := ((F.overlap q.1 ha).2.moved.signature q.2 hx)
  have hpos : 0 < (h q).det := hSig.2.1.det_pos
  have hneg : (g q).det < 0 := hSig.2.2
  have hg (i j : Index) := movedMetric_smoothAt (F := F) ha hx n i j
  have hh (i j : Axis) : ContDiffAt ℝ n (fun a => h a i j) q := hg i.succ j.succ
  have hN := lapse_smoothAt (g := g) hg hpos hneg
  have hS (i : Axis) : ContDiffAt ℝ n (fun a => shiftOf (g a) i) q :=
    ContDiffAt.sum fun j _ => (matrixInv_smoothAt hh hpos.ne' i j).mul (hg 0 j.succ)
  have hφ (i : Index) : ContDiffAt ℝ n (fun a : ℝ × Four => d4 (fun x => φ (a.1,x)) i a.2) q :=
    spacetimePartial_smoothAt (f := φ)
      (by simpa only [Nat.cast_add, Nat.cast_one] using movedScalar_smoothAt (F := F) ha hx (n+1)) _
  exact (((matrixDet_smoothAt hh).sqrt hpos.ne').div hN.1 hN.2.ne').mul
    ((hφ 0).sub (ContDiffAt.sum fun i _ => (hS i).mul (hφ i.succ)))

private def markedPoint (F : ConstrainedFamily c Z u old new p) (q : ℝ × Space3) : ℝ × Four :=
  (q.1, (movedMark (F.changes q.1) (F.marks q.1)).1, q.2)

private theorem markedPoint_smoothAt {q : ℝ × Space3} (h : q.1 ∈ F.domain) (n : ℕ) :
    ContDiffAt ℝ n (markedPoint F) q :=
  contDiffAt_fst.prodMk ((((movedMark_smoothAt h n).fst).comp q contDiffAt_fst).prodMk contDiffAt_snd)

/-- The four actual slice slots are jointly smooth at every parameter
and spatial point whose time slice lies in the regular overlap. -/
theorem movedSlice_jets {q : ℝ × Space3} (h : q.1 ∈ F.domain)
    (hq : ((movedMark (F.changes q.1) (F.marks q.1)).1, q.2) ∈ new) (n : ℕ) :
    (∀ i j, ContDiffAt ℝ n (fun a : ℝ × Space3 => (F.movedSlice a.1).1 a.2 i j) q) ∧
    (∀ i j, ContDiffAt ℝ n (fun a : ℝ × Space3 => (F.movedSlice a.1).2.1 a.2 i j) q) ∧
    ContDiffAt ℝ n (fun a : ℝ × Space3 => (F.movedSlice a.1).2.2.1 a.2) q ∧
    ContDiffAt ℝ n (fun a : ℝ × Space3 => (F.movedSlice a.1).2.2.2 a.2) q := by
  have hp := markedPoint_smoothAt h n
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
  · have hm := (movedMetric_smoothAt (F := F) (q := markedPoint F q) h hq n i.succ j.succ).comp q hp
    exact hm
  · have hm := (movedDensitized_smoothAt (F := F) (q := markedPoint F q) h hq n i j).comp q hp
    exact hm
  · have hm := (movedScalar_smoothAt (F := F) (q := markedPoint F q) h hq n).comp q hp
    exact hm
  · have hm := (movedScalarPi_smoothAt (F := F) (q := markedPoint F q) h hq n).comp q hp
    exact hm

private theorem exists_bounded_time_extension {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n τ) ∧ (∀ a, τ a ∈ Metric.ball 0 ε) ∧ τ =ᶠ[𝓝 0] id := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let τ := fun a : ℝ => b a * a
  refine ⟨τ, fun n => b.contDiff.mul contDiff_id, fun a => ?_, ?_⟩
  · by_cases ha : dist a 0 < ε / 2
    · have ha' : |a| < ε := by simpa only [Real.dist_eq, sub_zero] using ha.trans (half_lt_self hε)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt ha'
    · have hb := b.zero_of_le_dist (not_lt.mp ha)
      simpa only [τ, hb, zero_mul, Metric.mem_ball, dist_self] using hε
  · have hc : (0 : ℝ) ∈ Metric.ball (0 : ℝ) b.rIn := by
      simp only [Metric.mem_ball, dist_self, b]
      positivity
    filter_upwards [b.eventuallyEq_one_of_mem_ball hc] with a ha
    simp [τ, ha]

/-- Extend the actual moved slice near the parameter origin to a globally
smooth parameter family by keeping the parameter inside the certified
open overlap. All four slots and the constraint law are preserved there. -/
theorem exists_smooth_movedSlice (hF : SliceVariation F) :
    ∃ A : ℝ → SliceData, A =ᶠ[𝓝 0] F.movedSlice ∧
      (∀ a, SliceConstrained c (A a)) ∧
      ∀ n : ℕ,
        (∀ i j, ContDiff ℝ n (fun a : ℝ × Space3 => (A a.1).1 a.2 i j)) ∧
        (∀ i j, ContDiff ℝ n (fun a : ℝ × Space3 => (A a.1).2.1 a.2 i j)) ∧
        ContDiff ℝ n (fun a : ℝ × Space3 => (A a.1).2.2.1 a.2) ∧
        ContDiff ℝ n (fun a : ℝ × Space3 => (A a.1).2.2.2 a.2) := by
  have hDomain : ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ F.domain := F.domainOpen.mem_nhds F.zero_mem
  have hNear := hDomain.and (hF.inside.and hF.constrained)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨τ, hτ, hτBall, hτid⟩ := exists_bounded_time_extension hε
  let A := F.movedSlice ∘ τ
  refine ⟨A, hτid.mono (fun a ha => congrArg F.movedSlice ha), fun a => (hBall (hτBall a)).2.2, fun n => ?_⟩
  have harg (q : ℝ × Space3) := ((hτ n).contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd
  have hjets (q : ℝ × Space3) := movedSlice_jets (q := (τ q.1, q.2))
    (hBall (hτBall q.1)).1 ((hBall (hτBall q.1)).2.1 q.2) n
  refine ⟨fun i j => contDiff_iff_contDiffAt.mpr fun q => ?_,
    fun i j => contDiff_iff_contDiffAt.mpr fun q => ?_,
    contDiff_iff_contDiffAt.mpr fun q => ?_, contDiff_iff_contDiffAt.mpr fun q => ?_⟩
  · exact (((hjets q).1 i j).comp q (harg q))
  · exact (((hjets q).2.1 i j).comp q (harg q))
  · exact ((hjets q).2.2.1.comp q (harg q))
  · exact ((hjets q).2.2.2.comp q (harg q))

private theorem hamiltonianFamily_of_movedSlice_jets {A : ℝ → SliceData}
    (hg : ∀ i j, ContDiff ℝ 2 (fun a : ℝ × Space3 => (A a.1).1 a.2 i j))
    (hP : ∀ i j, ContDiff ℝ 1 (fun a : ℝ × Space3 => (A a.1).2.1 a.2 i j))
    (hφ : ContDiff ℝ 2 (fun a : ℝ × Space3 => (A a.1).2.2.1 a.2))
    (hπ : ContDiff ℝ 1 (fun a : ℝ × Space3 => (A a.1).2.2.2 a.2)) :
    QG.Scalar.Geometry.HamiltonianFamily c (fun a => sliceFields c (A a))
      (fun _ => slicePotentials) := by
  refine ⟨fun i j => ?_, fun i j => ?_, hφ, hπ⟩
  · simpa [sliceFields_metric] using hg i j
  · simpa [sliceFields_momentum] using hP i j

/-- The actual base slice is a regular Hamiltonian state. -/
theorem movedSlice_baseRegularState (hF : SliceVariation F) :
    QG.Geometry.Hamiltonian.RegularState c (sliceFields c (F.movedSlice 0)) slicePotentials := by
  obtain ⟨A, hA, _, hJets⟩ := exists_smooth_movedSlice hF
  have hJ := hamiltonianFamily_of_movedSlice_jets (c := c)
    (hJets 2).1 (hJets 1).2.1 (hJets 2).2.2.1 (hJets 1).2.2.2
  have hR := (movedSlice_regularState_of_eventuallyEq hF hA hJ).self_of_nhds
  rwa [hA.eq_of_nhds] at hR

/-- Compact Hamiltonian tests on the actual moved constrained family.
The joint family and spatial base regularity follow from the overlap. -/
theorem canonicalPairing_compact_smearing_of_variation (hF : SliceVariation F)
    (m : Potentials) (hn : ContDiff ℝ 3 m.u) (hnK : HasCompactSupport m.u)
    (hY : ∀ i, ContDiff ℝ 2 (m.Y i)) (hYK : ∀ i, HasCompactSupport (m.Y i)) :
    CanonicalPairing .integrable (sliceGenerator c (F.movedSlice 0) m) F.movedTangent 0 := by
  obtain ⟨A, hA, hC, hJets⟩ := exists_smooth_movedSlice hF
  have hJ := hamiltonianFamily_of_movedSlice_jets (c := c)
    (hJets 2).1 (hJets 1).2.1 (hJets 2).2.2.1 (hJets 1).2.2.2
  have hR := movedSlice_regularState_of_eventuallyEq hF hA hJ
  have hline (n : ℕ) : ContDiff ℝ n (fun r : Space3 => ((0 : ℝ), r)) := contDiff_const.prodMk contDiff_id
  have hh : QG.Geometry.MatSmooth 3 (A 0).1 := fun i j => ((hJets 3).1 i j).comp (hline 3)
  have hP : QG.Geometry.MatSmooth 2 (A 0).2.1 := fun i j => ((hJets 2).2.1 i j).comp (hline 2)
  have hφ := (hJets 3).2.2.1.comp (hline 3)
  have hπ := (hJets 2).2.2.2.comp (hline 2)
  have hc := canonicalPairing_compact_smearing_of_curve (.of_forall hC) hR hJ hh hP hφ hπ m hn hnK hY hYK
  rwa [hA.eq_of_nhds, sliceDerivative_congr hA] at hc

private theorem parameterPartial_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Space3 → E} {r : Space3} {n : ℕ}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f (0, r)) :
    ContDiffAt ℝ n (fun x => deriv (fun a : ℝ => f (a, x)) 0) r := by
  have hc : ContDiffAt ℝ n (fun x : Space3 => fderiv ℝ f (0, x) (1, 0)) r :=
    ((h.fderiv_right le_rfl).clm_apply (g := fun _ => (1, 0)) contDiffAt_const).comp r
      (contDiffAt_const.prodMk contDiffAt_id)
  have ht : Continuous (fun x : Space3 => ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
  apply hc.congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually (h.eventually (by simp))] with x hx
  have hv := (hx.differentiableAt (by positivity)).hasFDerivAt
  have hi : HasDerivAt (fun a : ℝ => (a, x)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  exact (hv.comp_hasDerivAt 0 hi).deriv

/-- All four slots of the actual marked tangent are spatially smooth. -/
theorem movedTangent_spatialJets (hF : SliceVariation F) (n : ℕ) :
    (∀ i j, ContDiff ℝ n (fun r => F.movedTangent.1 r i j)) ∧
    (∀ i j, ContDiff ℝ n (fun r => F.movedTangent.2.1 r i j)) ∧
    ContDiff ℝ n F.movedTangent.2.2.1 ∧ ContDiff ℝ n F.movedTangent.2.2.2 := by
  have hInside (r : Space3) : (markedPoint F (0, r)).2 ∈ new := hF.inside.self_of_nhds r
  have hJets (r : Space3) := movedSlice_jets F.zero_mem (hInside r) (n + 1)
  refine ⟨fun i j => contDiff_iff_contDiffAt.mpr fun r => ?_,
    fun i j => contDiff_iff_contDiffAt.mpr fun r => ?_,
    contDiff_iff_contDiffAt.mpr fun r => ?_, contDiff_iff_contDiffAt.mpr fun r => ?_⟩
  · exact parameterPartial_smoothAt (by simpa only [Nat.cast_add, Nat.cast_one] using (hJets r).1 i j)
  · exact parameterPartial_smoothAt (by simpa only [Nat.cast_add, Nat.cast_one] using (hJets r).2.1 i j)
  · exact parameterPartial_smoothAt (by simpa only [Nat.cast_add, Nat.cast_one] using (hJets r).2.2.1)
  · exact parameterPartial_smoothAt (by simpa only [Nat.cast_add, Nat.cast_one] using (hJets r).2.2.2)

/-- The actual velocity of a gauge variation has smooth spatial slots.
The replacement of the moving mark by its fixed value is made only in the
parameter germ, where the gauge definition gives their equality. -/
theorem gaugeSmearing_smooth {G : ConstrainedFamily c Z u old new p} (hG : GaugeVariation G)
    (n : ℕ) : ContDiff ℝ n G.smearing.u ∧ ∀ i, ContDiff ℝ n (G.smearing.Y i) := by
  let q₀ (r : Space3) : ℝ × Four := markedPoint G (0, r)
  let g (r : Space3) := (pullback u Z).1 ((movedMark u p).1, r)
  let A : ℝ × Space3 → Four := fun q => G.changes q.1 (markedPoint G q).2
  let X : Space3 → Four := fun r => deriv (fun a : ℝ => u.symm (A (a, r))) 0
  have hgerm (r : Space3) : X r =
      deriv (fun a : ℝ => u.symm (G.changes a ((movedMark (G.changes a) p).1, r))) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hG.fixed] with a ha
    simp only [A, markedPoint, ha.2]
  have hIn (r : Space3) : (q₀ r).2 ∈ new := hG.toSliceVariation.inside.self_of_nhds r
  have hSig (r : Space3) := (G.overlap 0 G.zero_mem).2.moved.signature (q₀ r).2 (hIn r)
  have hBase (r : Space3) : (pullback (G.changes 0) (G.developments 0)).1 (q₀ r).2 = g r := by
    simp [q₀, markedPoint, g, G.base.1, G.base.2.1, G.base.2.2]
  have hν (r : Space3) : ContDiffAt ℝ n X r := by
    have hq := (G.domainOpen.prod (G.overlap 0 G.zero_mem).2.newOpen).mem_nhds
      (show q₀ r ∈ G.domain ×ˢ new from ⟨G.zero_mem, hIn r⟩)
    have hChart := (G.changeSmooth (n + 1)).contDiffAt hq
    have hA : ContDiffAt ℝ (n + 1 : ℕ) A (0, r) := by
      have hc := hChart.comp (0, r) (markedPoint_smoothAt (F := G) G.zero_mem (n + 1))
      exact hc
    have hO := (G.overlap 0 G.zero_mem).2
    have hT : A (0, r) ∈ u.target := by
      have ht := hO.oldSubset (hO.maps (hIn r))
      simpa only [A, q₀, G.base.2.1] using ht
    have hInverse := ((G.overlap 0 G.zero_mem).1.smoothInverse (n + 1))
    rw [G.base.2.1] at hInverse
    have hComp := (hInverse.contDiffAt (u.open_target.mem_nhds hT)).comp (0, r) hA
    exact parameterPartial_smoothAt (f := u.symm ∘ A)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hComp)
  have hg (r : Space3) (i j : Index) : ContDiffAt ℝ n (fun x => g x i j) r := by
    have hm := movedMetric_smoothAt (F := G) (q := q₀ r) G.zero_mem (hIn r) n i j
    have hh : ContDiffAt ℝ n (fun x : Space3 => q₀ x) r := by
      exact (show ContDiffAt ℝ n (fun x : Space3 => ((0 : ℝ), (q₀ r).2.1, x)) r from
        contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    have he : (fun x : Space3 => g x i j) = fun x =>
        (pullback (G.changes 0) (G.developments 0)).1 (q₀ x).2 i j :=
      funext fun x => congrFun (congrFun (hBase x).symm i) j
    rw [he]
    have hc := hm.comp r hh
    exact hc
  have hGood (r : Space3) : (spatialBlock (g r)).PosDef ∧ (g r).det < 0 := by
    have hs := (hSig r).2
    rwa [hBase] at hs
  have hL (r : Space3) : ContDiffAt ℝ n (fun x => lapseOf (g x)) r := by
    have hJoint := (lapse_smoothAt (g := fun a =>
      (pullback (G.changes a.1) (G.developments a.1)).1 a.2)
      (fun i j => movedMetric_smoothAt (F := G) (q := q₀ r) G.zero_mem (hIn r) n i j)
      (hSig r).2.1.det_pos (hSig r).2.2).1
    have hq : ContDiffAt ℝ n (fun x : Space3 => q₀ x) r :=
      (show ContDiffAt ℝ n (fun x : Space3 => ((0 : ℝ), (q₀ r).2.1, x)) r from
        contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    exact (hJoint.comp r hq).congr_of_eventuallyEq (.of_forall fun x => congrArg lapseOf (hBase x).symm)
  have hS (r : Space3) (i : Axis) : ContDiffAt ℝ n (fun x => shiftOf (g x) i) r :=
    ContDiffAt.sum fun j _ => (matrixInv_smoothAt (g := fun x => spatialBlock (g x))
      (fun a b => hg r a.succ b.succ) (hGood r).1.det_pos.ne' i j).mul (hg r 0 j.succ)
  have hu : G.smearing.u = fun r => lapseOf (g r) * (X r).1 := by
    funext r
    unfold ConstrainedFamily.smearing
    rw [hgerm]
  have hY (i : Axis) : G.smearing.Y i = fun r => (X r).2 i + shiftOf (g r) i * (X r).1 := by
    funext r
    unfold ConstrainedFamily.smearing
    rw [hgerm]
  refine ⟨contDiff_iff_contDiffAt.mpr fun r => ?_, fun i => contDiff_iff_contDiffAt.mpr fun r => ?_⟩
  · rw [hu]
    exact (hL r).mul (hν r).fst
  · rw [hY]
    exact (coordinate_smoothAt (hν r) i.succ).add ((hS r i).mul (hν r).fst)

end QG.Scalar.Integration
