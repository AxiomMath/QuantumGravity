import QG.Scalar.Measurements.Survey.Apparatus.NativeNetworkComparison
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.Kraus

/-! Chronological assembly of normalized countable Kraus families. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory.NativeNetworkAssembly

open QG.ScalarModel QG.Canonical QG.Recognition QG.Witness
open QG.Scalar.Laboratory.NativeNetworkComparison

variable {H K O : Hilbert} {α β ι : Type}

/-- A fixed label space for every outcome and its discarded index. -/
structure Columns (α : Type) (H K : Hilbert) where
  op : α → Between H K
  mass : ∀ v, HasSum (fun j => ‖op j v‖ ^ 2) (‖v‖ ^ 2)

def Columns.pull (A : Columns α H K) : Pull H K :=
  let hs := fun v => (A.mass v).summable
  dilatedPull (stack A.op hs (fun v => (A.mass v).tsum_eq.le))

theorem Columns.read (A : Columns α H K) (B : Op K) (v : H.E) :
    HasSum (fun j => ⟪A.op j v, B (A.op j v)⟫_ℂ) ⟪v, A.pull B v⟫_ℂ :=
  dilatedPair _ _ _ _

theorem Columns.bound (A : Columns α H K) (j : α) : ‖A.op j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact ((A.mass v).summable.le_tsum j (fun n _ => sq_nonneg _)).trans_eq (A.mass v).tsum_eq

def Columns.ofIso (J : Iso H K) : Columns Unit H K where
  op _ := J.toContinuousLinearMap
  mass v := by simpa only [tsum_fintype, Fintype.sum_unique, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using (hasSum_fintype fun _ : Unit => ‖J v‖ ^ 2)

@[simp] theorem Columns.ofIso_pull (J : Iso H K) :
    (Columns.ofIso J).pull = isometry J := by
  funext B
  apply operatorDiag
  intro v
  refine (((Columns.ofIso J).read B v).unique ?_)
  simpa only [isometry, oneKraus, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, Columns.ofIso, LinearIsometry.coe_toContinuousLinearMap] using
    (hasSum_unique (fun _ : Unit => ⟪J v, B (J v)⟫_ℂ))

/-- Assemble a first column and a continuation for each of its outcomes.
Using a constant continuation yields ordinary channel composition. -/
def Columns.join (A : Columns α H K) (B : α → Columns β K O) : Columns (α × β) H O where
  op j := (B j.1).op j.2 ∘SL A.op j.1
  mass v := by
    let f := fun j : α × β => ‖(B j.1).op j.2 (A.op j.1 v)‖ ^ 2
    have hs (i : α) := (B i).mass (A.op i v)
    have hsum (i : α) : ∑' j, f (i,j) = ‖A.op i v‖ ^ 2 := (hs i).tsum_eq
    have hf : Summable f := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (hs i).summable, (A.mass v).summable.congr fun i => (hsum i).symm⟩
    have htotal := hf.tsum_prod
    simp only [hsum] at htotal
    exact (htotal.trans (A.mass v).tsum_eq) ▸ hf.hasSum

theorem Columns.join_read (A : Columns α H K) (B : α → Columns β K O)
    (Q : Op O) (v : H.E) :
    ⟪v, (A.join B).pull Q v⟫_ℂ =
      ∑' a, ⟪A.op a v, (B a).pull Q (A.op a v)⟫_ℂ := by
  let Z := A.join B
  have hf := Summable.of_norm_bounded ((Z.mass v).summable.mul_left ‖Q‖)
    (fun j => diagonalBound (T := Q) le_rfl (Z.op j v))
  rw [(Z.read Q v).tsum_eq.symm, hf.tsum_prod]
  exact tsum_congr fun a => ((B a).read Q (A.op a v)).tsum_eq

theorem Columns.join_const_pull (A : Columns α H K) (B : Columns β K O) :
    (A.join (fun _ => B)).pull = A.pull ∘ B.pull := by
  funext Q
  apply operatorDiag
  intro v
  exact (A.join_read _ Q v).trans (A.read _ v).tsum_eq

/-- Strong convergence transfers across each actual chronological join
with the same labels on both sides. -/
theorem Columns.join_strong {l : Filter ι} {A : ι → Columns α H K} {B : ι → α → Columns β K O}
    {A₀ : Columns α H K} {B₀ : α → Columns β K O}
    (hA : ∀ j v, Tendsto (fun i => (A i).op j v) l (𝓝 (A₀.op j v)))
    (hB : ∀ j k v, Tendsto (fun i => (B i j).op k v) l (𝓝 ((B₀ j).op k v)))
    (j : α × β) (v : H.E) :
    Tendsto (fun i => ((A i).join (B i)).op j v) l (𝓝 ((A₀.join B₀).op j v)) := by
  let Z := fun i => (B i j.1).op j.2
  let y := fun i => (A i).op j.1 v
  let y₀ := A₀.op j.1 v
  have hy := hA j.1 v
  change Tendsto (fun i => Z i (y i)) l (𝓝 ((B₀ j.1).op j.2 y₀))
  apply (hB j.1 j.2 y₀).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => dist y₀ (y i)) l (𝓝 0) by
      simpa only [y, y₀, dist_self] using (tendsto_const_nhds (x := y₀)).dist hy)
  intro i
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((Z i).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((B i j.1).bound j.2))

/-- Exact readings of one fixed component can be supplied by any
countable Kraus representation on the original input and output. -/
structure Fixed (Φ : Pull H K) where
  columns : Columns ℕ H K
  pull_eq : columns.pull = Φ

/-- A normal channel is fixed once the supplier gives its countable
Kraus operators. The channel's unit law supplies normalization. -/
def Fixed.of_read (P : Channel H K) (V : ℕ → Between H K)
    (h : ∀ Q v, HasSum (fun i => ⟪V i v, Q (V i v)⟫_ℂ) ⟪v, P.pull Q v⟫_ℂ) :
    Fixed P.pull := by
  have hm (v : H.E) : HasSum (fun i => ‖V i v‖ ^ 2) (‖v‖ ^ 2) := by
    have hz := Complex.hasSum_re (h 1 v)
    rw [P.total] at hz
    simpa only [one_apply_eq_self, ← RCLike.re_to_complex, inner_self_eq_norm_sq] using hz
  refine ⟨⟨V, hm⟩, funext fun Q => operatorDiag fun v => ?_⟩
  exact (Columns.read ⟨V, hm⟩ Q v).unique (h Q v)

variable {c : Constants} {x : Realized c}

/-- Connect an exactly realized pair of normalized joins to the complete
network comparison using their common label space. -/
def comparison_of_columns [Countable α] {native : Native.Index x → Pull H K} {actual : Pull H K}
    (A : Native.Index x → Columns α H K) (A₀ : Columns α H K)
    (hA : ∀ i, (A i).pull = native i) (hA₀ : A₀.pull = actual)
    (hStrong : ∀ j v ε, 0 < ε → Native.EventuallyBoth fun i => ‖(A i).op j v - A₀.op j v‖ < ε) :
    Comparison native actual :=
  Comparison.ofKraus (fun i => (A i).op) A₀.op (fun i => (A i).mass) A₀.mass
    (fun i Q v => hA i ▸ (A i).read Q v) (fun Q v => hA₀ ▸ A₀.read Q v) hStrong

open QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical.Stations QG.Cutoffs
open QG.Scalar.Laboratory.NativePilotBranches QG.Scalar.Laboratory.NativePilotStrong
open QG.Scalar.Records (swapLegs)

variable {w : Field x} {S : History → Tangent} {e : QG.Canonical.Background x}
  {b : ℝ} {χ : Test} {Harm : Harmonics} {P : Prior e χ b Harm}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}

def recordIso (D : Reader w S A T) (r : ↥T.records) : Iso D.lab.equipment D.output := by
  let J := pairWith (swapLegs D.record) (ket r)
  refine ⟨J.toLinearMap, fun v => ?_⟩
  change ‖(swapLegs D.record).pair v (ket r)‖ = ‖v‖
  rw [pairNorm, show ‖ket r‖ = 1 from (EuclideanSpace.basisFun _ ℂ).norm_eq_one r, mul_one]

theorem blockRead_eq (D : Reader w S A T) (r : ↥T.records) (B : Op D.output) :
    D.blockRead B r = isometry (recordIso D r) B := by
  apply operatorDiag
  intro v
  rw [D.blockSpec]
  exact (sandwichEntry (recordIso D r).toContinuousLinearMap B v v).symm

theorem ofIso_rotation_pull {G : Hilbert} (U : Unitary G G) :
    (Columns.ofIso U.toLinearIsometry).pull = pullOp U := by
  rw [Columns.ofIso_pull]
  funext B
  rw [← rotationPull]
  apply operatorDiag
  intro v
  rw [rotationInner]
  exact sandwichEntry _ _ _ _

private def poweredRead (D : Reader w S A T)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (U : Unitary D.lab.H D.lab.H) (r : ↥T.records) :
    Columns (((ℕ × Unit) × ℕ) × Unit) x.H D.output :=
  (((input.columns.join fun _ => Columns.ofIso U.toLinearIsometry).join
    fun _ => take.columns).join fun _ => Columns.ofIso (recordIso D r))

private theorem poweredRead_pull (D : Reader w S A T)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (U : Unitary D.lab.H D.lab.H) (r : ↥T.records) (B : Op D.output) :
    (poweredRead D input take U r).pull B =
      D.init (pullOp U (D.lab.split.right.pull (D.blockRead B r))) := by
  simp only [poweredRead, Columns.join_const_pull, ofIso_rotation_pull, Function.comp_apply]
  rw [Columns.ofIso_pull, ← blockRead_eq, input.pull_eq, take.pull_eq]

private def nativePilotColumns (T : PilotPlan w P N L C)
    {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) :
    Columns ↥T.records x.H x.H where
  op := outcome F κ
  mass v := (NativePilotTree.outcome_normalized hJ κ v) ▸ hasSum_fintype _

private def actualPilotColumns (T : PilotPlan w P N L C) (h : T.total) :
    Columns ↥T.records x.H x.H where
  op r := T.outcome r.val
  mass v := by
    have hs : ∑ r : ↥T.records, ‖T.outcome r.val v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hh := congrArg (fun Q : Op x.H => ⟪v, Q v⟫_ℂ) h
      simp only [sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
        one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow] at hh
      have hre := congrArg Complex.re hh
      exact (Finset.sum_attach T.records (fun r => ‖T.outcome r v‖ ^ 2)).trans (by
        simpa only [Complex.re_sum, Complex.ofReal_re] using hre)
    exact hs ▸ hasSum_fintype _

private def nativeCollectColumns (D : Reader w S A T)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (drive : NativeStation.Reader.Drive D) {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) (M : Mask) :=
  (nativePilotColumns T hJ κ).join
    fun r => poweredRead D input take ((drive κ M r).U (L*P.time)) r

private theorem nativeCollectColumns_pull (D : Reader w S A T)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (drive : NativeStation.Reader.Drive D) {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) (M : Mask) :
    (nativeCollectColumns D input take drive hJ κ M).pull =
      NativeNetwork.nativeCollect D J drive κ M := by
  funext B
  apply operatorDiag
  intro v
  rw [nativeCollectColumns, Columns.join_read, tsum_fintype,
    NativePilotBranches.nativeCollect_eq D hJ, NativeNetwork.finalRead]
  simp only [sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [dite_eq_left r.property, nativePilotColumns, poweredRead_pull, oneKraus,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

private def actualCollectColumns (D : Reader w S A T)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull) (hTotal : T.total) (M : Mask) :=
  (actualPilotColumns T hTotal).join fun r => poweredRead D input take (D.U M r.val (L*P.time)) r

private theorem actualCollectColumns_pull (D : Reader w S A T)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull) (hTotal : T.total) (M : Mask) :
    (actualCollectColumns D input take hTotal M).pull = (D.collect M).pull := by
  funext B
  apply operatorDiag
  intro v
  rw [actualCollectColumns, Columns.join_read, tsum_fintype, D.read]
  simp only [sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [actualPilotColumns, poweredRead_pull, oneKraus,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

private theorem strongAtLevel {H K : Hilbert} {f : Native.Index x → H.E → K.E}
    {g : H.E → K.E} (h : ∀ v ε, 0 < ε → Native.EventuallyBoth fun i => ‖f i v - g v‖ < ε)
    (bg bs : ℕ) (v : H.E) :
    Tendsto (fun i : LevelSetting bg bs x.Q.cutoff.series.threshold => f ⟨bg, bs, i⟩ v)
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 (g v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, b, hab⟩ := h v ε hε bg bs
  exact (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mpr
    ⟨max a b, fun i hg hs => by
      rw [dist_eq_norm]
      exact hab i ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hs)⟩

private theorem eventuallyBoth_of_strong {H K : Hilbert} {f : Native.Index x → H.E → K.E}
    {g : H.E → K.E}
    (h : ∀ bg bs (v : H.E), Tendsto (fun i : LevelSetting bg bs x.Q.cutoff.series.threshold =>
      f ⟨bg, bs, i⟩ v) (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 (g v)))
    (v : H.E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => ‖f i v - g v‖ < ε := by
  intro bg bs
  have he := Metric.tendsto_nhds.mp (h bg bs v) ε hε
  simp only [dist_eq_norm] at he
  obtain ⟨a, ha⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp he
  exact ⟨a, a, ha⟩

private theorem wait_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed) (bg bs : ℕ)
    (t : ℝ) (v : x.H.E) :
    Tendsto (fun i : LevelSetting bg bs x.Q.cutoff.series.threshold =>
      (Native.Index.wait ⟨bg, bs, i⟩ t) v)
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 (x.wait t v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (QG.Scalar.Integration.nativeWait_uniform fit bg bs (T := {t}) isCompact_singleton v) ε hε] with i hi
  change dist (Native.Index.wait ⟨bg, bs, i⟩ t v) (x.wait t v) < ε
  rw [dist_comm]
  exact hi t (Set.mem_singleton _)

private theorem poweredRead_strong (D : Reader w S A T) {l : Filter ι}
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull) (r : ↥T.records)
    {U : ι → Unitary D.lab.H D.lab.H} {U₀ : Unitary D.lab.H D.lab.H}
    (hU : ∀ v, Tendsto (fun i => U i v) l (𝓝 (U₀ v))) (j) (v : x.H.E) :
    Tendsto (fun i => (poweredRead D input take (U i) r).op j v) l
      (𝓝 ((poweredRead D input take U₀ r).op j v)) := by
  unfold poweredRead
  apply Columns.join_strong _ (fun _ _ _ => tendsto_const_nhds)
  apply Columns.join_strong _ (fun _ _ _ => tendsto_const_nhds)
  exact Columns.join_strong (fun _ _ => tendsto_const_nhds) (fun _ _ u => hU u)

private theorem collect_strong (D : Reader w S A T)
    (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (drive : NativeStation.Reader.Drive D) {F : NativePilot.Flights T}
    {J : NativePilot.Instruments x} (hJ : NativePilot.InstrumentLaw T F J)
    (M : Mask) (hTotal : T.total)
    {ρ : State x.H} {base : ℝ} (price : PilotPrice T ρ base)
    (hRead : ∀ r v ε, 0 < ε → Native.EventuallyBoth fun i =>
      ‖(drive i M r).U (L * P.time) v - D.U M r.val (L * P.time) v‖ < ε)
    (bg bs : ℕ) (j) (v : x.H.E) :
    Tendsto (fun i : LevelSetting bg bs x.Q.cutoff.series.threshold =>
      (nativeCollectColumns D input take drive hJ ⟨bg, bs, i⟩ M).op j v)
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail
      (𝓝 ((actualCollectColumns D input take hTotal M).op j v)) := by
  unfold nativeCollectColumns actualCollectColumns
  apply Columns.join_strong
  · intro r u
    exact strongAtLevel (fun v _ hε => outcome_strong fit price hJ r v hε) bg bs u
  · intro r
    exact poweredRead_strong D input take r (fun v => strongAtLevel (hRead r) bg bs v)

/-- Native and continuum blank channels use the same countable equipment
indices and the same pilot outcomes. Their entrance is a free wait from
the original field input. -/
def blankComparison (D : Reader w S A T) (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (drive : NativeStation.Reader.Drive D) {F : NativePilot.Flights T}
    {J : NativePilot.Instruments x} (hJ : NativePilot.InstrumentLaw T F J)
    (M : Mask) (hTotal : T.total) {ρ : State x.H} {base : ℝ} (price : PilotPrice T ρ base)
    (hRead : ∀ r v ε, 0 < ε → Native.EventuallyBoth fun i =>
      ‖(drive i M r).U (L * P.time) v - D.U M r.val (L * P.time) v‖ < ε) :
    Comparison (fun i => NativeNetwork.nativeBlank D J drive i M) (NativeNetwork.actualBlank D M) := by
  let t := L*T.ready
  let cols (i : Native.Index x) := (Columns.ofIso (i.wait t).toLinearIsometry).join
    fun _ => nativeCollectColumns D input take drive hJ i M
  let cols₀ := (Columns.ofIso (x.wait t).toLinearIsometry).join
    fun _ => actualCollectColumns D input take hTotal M
  refine comparison_of_columns cols cols₀ (fun i => ?_) ?_ (fun j v _ hε => ?_)
  · dsimp only [cols]
    rw [Columns.join_const_pull, ofIso_rotation_pull, nativeCollectColumns_pull]
    rfl
  · dsimp only [cols₀]
    rw [Columns.join_const_pull, ofIso_rotation_pull, actualCollectColumns_pull]
    rfl
  · refine eventuallyBoth_of_strong ?_ v hε
    intro bg bs u
    exact Columns.join_strong (fun _ u => wait_strong fit bg bs t u)
      (fun _ => collect_strong D fit input take drive hJ M hTotal price hRead bg bs) j u

variable {C₅ : Encoder} {E : Code k C₅} {θ : P.box}

private def writeEntrance (W : Writer w S P A E θ L C)
    (start : Fixed W.start) (out : Fixed W.lab.split.left.pull)
    (U : Unitary W.lab.H W.lab.H) (V : Unitary x.H x.H) :
    Columns (((ℕ × Unit) × ℕ) × Unit) k.Message x.H :=
  (((start.columns.join fun _ => Columns.ofIso U.toLinearIsometry).join
    fun _ => out.columns).join fun _ => Columns.ofIso V.toLinearIsometry)

private theorem writeEntrance_pull (W : Writer w S P A E θ L C)
    (start : Fixed W.start) (out : Fixed W.lab.split.left.pull)
    (U : Unitary W.lab.H W.lab.H) (V : Unitary x.H x.H) :
    (writeEntrance W start out U V).pull =
      W.start ∘ pullOp U ∘ W.lab.split.left.pull ∘ pullOp V := by
  simp only [writeEntrance, Columns.join_const_pull, ofIso_rotation_pull, start.pull_eq,
    out.pull_eq, Function.comp_assoc]

private theorem writeEntrance_strong (W : Writer w S P A E θ L C) {l : Filter ι}
    (start : Fixed W.start) (out : Fixed W.lab.split.left.pull)
    {U : ι → Unitary W.lab.H W.lab.H} {U₀ : Unitary W.lab.H W.lab.H}
    {V : ι → Unitary x.H x.H} {V₀ : Unitary x.H x.H}
    (hU : ∀ v, Tendsto (fun i => U i v) l (𝓝 (U₀ v)))
    (hV : ∀ v, Tendsto (fun i => V i v) l (𝓝 (V₀ v))) (j) (v : k.Message.E) :
    Tendsto (fun i => (writeEntrance W start out (U i) (V i)).op j v) l
      (𝓝 ((writeEntrance W start out U₀ V₀).op j v)) := by
  unfold writeEntrance
  apply Columns.join_strong _ (fun _ _ u => hV u)
  apply Columns.join_strong _ (fun _ _ _ => tendsto_const_nhds)
  exact Columns.join_strong (fun _ _ => tendsto_const_nhds) (fun _ _ u => hU u)

/-- The received channel and its native family use the original message
port and each actual writer and receiver wait and unitary, with no
conditioning on the pilot records. -/
def receivedComparison (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (fit : FullFit x.Q.cutoff x.C x.Q.embed) (start : Fixed W.start)
    (out : Fixed W.lab.split.left.pull) (input : Fixed D.init) (take : Fixed D.lab.split.right.pull)
    (writer : NativeStation.Writer.Drive W) (drive : NativeStation.Reader.Drive D)
    {F : NativePilot.Flights T} {J : NativePilot.Instruments x} (hJ : NativePilot.InstrumentLaw T F J)
    (M : Mask) (hTotal : T.total) {ρ : State x.H} {base : ℝ} (price : PilotPrice T ρ base)
    (hWrite : NativeStation.Writer.Strong W writer)
    (hRead : ∀ r v ε, 0 < ε → Native.EventuallyBoth fun i =>
      ‖(drive i M r).U (L * P.time) v - D.U M r.val (L * P.time) v‖ < ε) :
    Comparison (fun i => NativeNetwork.nativeReceived D W writer J drive i M) (received D W M) := by
  let t := L*(T.ready-3*W.σ)
  let cols (i : Native.Index x) :=
    (writeEntrance W start out ((writer i).U (3*L*W.σ)) (i.wait t)).join
      fun _ => nativeCollectColumns D input take drive hJ i M
  let cols₀ :=
    (writeEntrance W start out (W.U (3*L*W.σ)) (x.wait t)).join
      fun _ => actualCollectColumns D input take hTotal M
  refine comparison_of_columns cols cols₀ (fun i => ?_) ?_ (fun j v _ hε => ?_)
  · dsimp only [cols]
    rw [Columns.join_const_pull, writeEntrance_pull, nativeCollectColumns_pull]
    rfl
  · dsimp only [cols₀]
    rw [Columns.join_const_pull, writeEntrance_pull, actualCollectColumns_pull]
    rfl
  · refine eventuallyBoth_of_strong ?_ v hε
    intro bg bs u
    have hEnd (z : W.lab.H.E) (δ : ℝ) (hδ : 0 < δ) :
        Native.EventuallyBoth fun i =>
          ‖(writer i).U (3*L*W.σ) z - W.U (3*L*W.σ) z‖ < δ := by
      intro bg' bs'
      obtain ⟨Ng, Ns, hN⟩ := hWrite z δ hδ bg' bs'
      exact ⟨Ng, Ns, fun i hg hs => hN i hg hs _ ⟨W.actual.1, le_rfl⟩⟩
    exact Columns.join_strong
      (writeEntrance_strong W start out (strongAtLevel hEnd bg bs) (wait_strong fit bg bs t))
      (fun _ => collect_strong D fit input take drive hJ M hTotal price hRead bg bs) j u

theorem reader_pilot_total (D : Reader w S A T) : T.total := by
  have hBlock (r : ↥T.records) : D.blockRead 1 r = 1 := by
    rw [blockRead_eq]
    apply operatorDiag
    intro v
    exact (sandwichEntry _ _ _ _).trans ((recordIso D r).inner_map_map v v)
  obtain ⟨Q, hQ⟩ := D.supply.1
  have hInit : D.init 1 = 1 := (hQ 1).trans Q.total
  have hRead := D.read (∅ : Mask) (1 : Op D.output)
  rw [(D.collect _).total] at hRead
  have hUnit (U : Unitary D.lab.H D.lab.H) : pullOp U 1 = 1 :=
    (rotationPull U 1).symm.trans (rotation U).total
  simp only [hBlock, D.lab.split.right.total, hUnit, hInit] at hRead
  have h := hRead.symm
  unfold PilotPlan.total
  change (∑ r ∈ T.records, (fun r => (T.outcome r).adjoint * T.outcome r) r) = 1
  rw [← Finset.sum_attach T.records]
  exact h

variable {net : Network w S P} {n : ℕ} {scale : ℝ} {hScale : net.scale n ≤ scale}

/-- The two canonical native comparisons follow on the exact installed
hardware once the countable columns of its fixed maps are supplied.
The price witness is the original separate blank at the pilot entrance. -/
theorem wholeLimit_of_admitted_stages
    (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (F : NativeNetwork.Stages (net.system n scale hScale))
    (R : NativeNetwork.Readers (net.system n scale hScale))
    (start : ∀ θ, Fixed ((net.system n scale hScale).write θ).start)
    (out : ∀ θ, Fixed ((net.system n scale hScale).write θ).lab.split.left.pull)
    (input : ∀ d, Fixed ((net.system n scale hScale).get d).init)
    (take : ∀ d, Fixed ((net.system n scale hScale).get d).lab.split.right.pull)
    {writeGrant : NativeStation.Writer.Grant x} {pilotGrant : NativePilot.Grant x}
    (hW : F.writerAdmits writeGrant n) (hP : F.pilotAdmits R pilotGrant n)
    (hR : NativeStation.Reader.Strong net n scale hScale R.drive) :
    NativeNetwork.WholeLimit F R := by
  let I := net.system n scale hScale
  have hRead (d M) (r : ↥(I.pilot d).records) (v : (I.get d).lab.H.E)
      (ε : ℝ) (hε : 0 < ε) :
      Native.EventuallyBoth fun i =>
        ‖(R.drive d i M r).U (scale * P.time) v -
          (I.get d).U M r.val (scale * P.time) v‖ < ε := by
    let col (d' : Fin 5) (_ : Mask) (_ : ↥(I.pilot d').records) : (I.get d').lab.H.E :=
      if h : d' = d then cast (congrArg (fun q => (I.get q).lab.H.E) h.symm) v else 0
    intro bg bs
    obtain ⟨Ng, Ns, hN⟩ := hR col ε hε bg bs
    refine ⟨Ng, Ns, fun i hg hs => ?_⟩
    have hi := hN i hg hs d M r _ ⟨((I.get d).evolve M r.val r.property).1, le_rfl⟩
    simpa only [col, dite_eq_left rfl, cast_eq] using hi
  apply wholeLimit_of_comparisons F R
  · intro θ d M
    have hPrice := ((hP d).2.2.2 θ).2.1
    exact ⟨receivedComparison (I.get d) (I.write θ) fit (start θ) (out θ)
      (input d) (take d) (F.writerDrive θ) (R.drive d) (hP d).2.1 M
      (reader_pilot_total (I.get d)) hPrice (hW θ).2.1 (hRead d M)⟩
  · intro d M
    -- The pilot cost is queried at an installed blank for this fixed design.
    let θ : P.box := ⟨P.center, Metric.mem_closedBall_self P.positive.1.le⟩
    have hPrice := ((hP d).2.2.2 θ).2.1
    exact ⟨blankComparison (I.get d) fit (input d) (take d) (R.drive d) (hP d).2.1 M
      (reader_pilot_total (I.get d)) hPrice (hRead d M)⟩

/-- Separability of the input lets one retain the same countable set of
Kraus operators for every input vector and every output observable. -/
private theorem countableChannelReadings (Q : Channel H K) :
    ∃ V : ℕ → Between H K,
      ∀ B v, HasSum (fun j => ⟪V j v, B (V j v)⟫_ℂ) ⟪v, Q.pull B v⟫_ℂ := by
  obtain ⟨A⟩ := hasKraus Q.toOperation
  obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense H.E
  have hcount_support (v : H.E) : (Function.support fun j => A.V j v).Countable :=
    (A.sum v).countable_support.mono fun j hj =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Function.mem_support.mp hj))
  let active := Function.support A.V
  have hactive : active.Countable := by
    apply (hcount.biUnion (fun v _ => hcount_support v)).mono
    intro j hj
    by_contra hn
    have hz : s ⊆ {v : H.E | A.V j v = 0} := by
      intro v hv
      by_contra hv'
      exact hn (Set.mem_iUnion₂.mpr ⟨v, hv, hv'⟩)
    have hclosed : IsClosed {v : H.E | A.V j v = 0} :=
      isClosed_eq (A.V j).continuous continuous_const
    apply hj
    exact ContinuousLinearMap.ext fun v => closure_minimal hz hclosed (hdense v)
  let : Countable active := hactive.to_subtype
  obtain ⟨encode, hinjective⟩ := Countable.exists_injective_nat active
  let V := Function.extend encode (A.V ∘ Subtype.val) (fun _ => 0)
  refine ⟨V, fun B v => ?_⟩
  have hsupp : Function.support (fun j => ⟪A.V j v, B (A.V j v)⟫_ℂ) ⊆ active := by
    intro j hj
    by_contra hz
    have hzero : A.V j = 0 := not_not.mp hz
    exact hj (by simp [hzero])
  have hzero (n : ℕ) (hn : n ∉ Set.range encode) : ⟪V n v, B (V n v)⟫_ℂ = 0 := by
    have hzV : V n = 0 := Function.extend_apply' _ _ _ hn
    simp [hzV]
  apply (hinjective.hasSum_iff hzero).mp
  apply ((hasSum_subtype_iff_of_support_subset hsupp).mpr (A.reading B v)).congr_fun
  intro j
  simp only [V, hinjective.extend_apply, Function.comp_apply]

private def Fixed.of_channel (Q : Channel H K) : Fixed Q.pull :=
  Fixed.of_read Q (countableChannelReadings Q).choose (countableChannelReadings Q).choose_spec

private def Fixed.of_isChannel {Q : Pull H K} (hQ : IsChannel Q) : Fixed Q := by
  let Q₀ := hQ.choose
  have h : Q = Q₀.pull := funext hQ.choose_spec
  exact h.symm ▸ Fixed.of_channel Q₀

/-- The fixed components come from the existing reader and writer
channels. The two native comparisons use their common countable
representations at every cutoff. -/
theorem wholeLimit_of_installed_stages
    (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (F : NativeNetwork.Stages (net.system n scale hScale))
    (R : NativeNetwork.Readers (net.system n scale hScale))
    {writeGrant : NativeStation.Writer.Grant x} {pilotGrant : NativePilot.Grant x}
    (hW : F.writerAdmits writeGrant n) (hP : F.pilotAdmits R pilotGrant n)
    (hR : NativeStation.Reader.Strong net n scale hScale R.drive) :
    NativeNetwork.WholeLimit F R :=
  wholeLimit_of_admitted_stages fit F R
    (fun θ => Fixed.of_isChannel ((net.system n scale hScale).write θ).initial.1)
    (fun θ => Fixed.of_channel ((net.system n scale hScale).write θ).lab.split.left)
    (fun d => Fixed.of_isChannel ((net.system n scale hScale).get d).supply.1)
    (fun d => Fixed.of_channel ((net.system n scale hScale).get d).lab.split.right)
    hW hP hR

end QG.Scalar.Laboratory.NativeNetworkAssembly
