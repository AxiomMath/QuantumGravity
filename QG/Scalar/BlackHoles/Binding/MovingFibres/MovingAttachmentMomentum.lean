import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

/-! Physical total momentum on the moving-cell attachment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingAttachmentMomentum

open MovingCellCoefficients (State raw_admissible ofAdmissible ofAdmissible_raw)
open MovingFieldGenerators (Base Ordered product)
open private momentum_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private momentum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

set_option maxHeartbeats 1800000

private theorem momentum_measurable (c : Constants) (n : ℕ) :
    Measurable (Body.momentum c : Shell n → Space3) :=
  (vacancyTotals_measurable c n).snd

private def shifted (P : Space3) (S : Set Space3) : Set Space3 :=
  (P + ·) ⁻¹' S

private theorem shifted_measurable (P : Space3) {S : Set Space3} (hS : MeasurableSet S) :
    MeasurableSet (shifted P S) :=
  (measurable_const.add measurable_id) hS

private def jointEvent (c : Constants) (S : Set Space3) (n : ℕ) : Set (Base × Shell n) :=
  {w | w.1.2 + Body.momentum c w.2 ∈ S}

private theorem jointEvent_measurable (c : Constants) {S : Set Space3} (hS : MeasurableSet S) (n : ℕ) :
    MeasurableSet (jointEvent c S n) :=
  (measurable_fst.snd.add ((momentum_measurable c n).comp measurable_snd)) hS

private def cutRaw {a : Cell} {c : Constants} {first N : ℕ}
    (S : Set Space3) (v : State a c first N) (n : ℕ) (i : Internal) (z : Base) :
    Sector n := fun k => if z.2 + Body.momentum c k ∈ S then MovingCellCoefficients.raw v n i z k else 0

private theorem cutRaw_joint {a : Cell} {c : Constants} {first N : ℕ} {S : Set Space3}
    (hS : MeasurableSet S) (v : State a c first N) (n : ℕ) (i : Internal) (σ : Spins n) :
    MemLp (fun w : Base × Shell n => cutRaw S v n i w.1 w.2 σ) 2 volume := by
  have h := ((raw_admissible v).2.2.1 n i σ).indicator (jointEvent_measurable c hS n).nullMeasurableSet
  convert h using 1
  funext w
  by_cases hw : w ∈ jointEvent c S n
  · exact (congrFun (ite_eq_left hw) σ).trans (indicator_of_mem hw (fun z => MovingCellCoefficients.raw v n i z.1 z.2 σ)).symm
  · exact (congrFun (ite_eq_right hw) σ).trans (indicator_of_notMem hw (fun z => MovingCellCoefficients.raw v n i z.1 z.2 σ)).symm

private theorem cutRaw_admissible {a : Cell} {c : Constants} {first N : ℕ} {S : Set Space3}
    (hS : MeasurableSet S) (v : State a c first N) :
    Admissible a c first N (cutRaw S v) := by
  have hv := raw_admissible v
  refine ⟨?_, ?_, cutRaw_joint hS v, ?_⟩
  · intro n i hi
    funext z k
    simp [cutRaw, hv.1 n i hi]
  · intro n i
    have hm := ae_all_iff.mpr fun σ : Spins n =>
      BindingSourceFubini.ae_memLp_fibreSection (cutRaw_joint hS v n i σ)
    filter_upwards [hv.2.1 n i, hm] with z hz hLp
    refine ⟨⟨hLp, ?_, ?_⟩, ?_⟩
    · intro π
      filter_upwards [hz.1.2.1 π] with k hk σ
      simp only [cutRaw, momentum_perm c k π]
      split <;> simp only [hk, Pi.zero_apply]
    · filter_upwards [hz.1.2.2] with k hk σ j
      unfold cutRaw
      split
      · exact hk σ j
      · exact QG.Boson.screen_zero (k j)
    · filter_upwards [hz.2] with k hk hcut
      simp only [cutRaw, hk hcut, ite_self]
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hv.2.2.2
    intro q
    refine integral_mono_ae
      (integrable_finsetSum Finset.univ fun σ _ => (cutRaw_joint hS v q.1 q.2 σ).integrable_norm_pow (by decide))
      (integrable_finsetSum Finset.univ fun σ _ => (hv.2.2.1 q.1 q.2 σ).integrable_norm_pow (by decide)) ?_
    filter_upwards with w
    by_cases hw : w.1.2 + Body.momentum c w.2 ∈ S
    · simp only [cutRaw, ite_eq_left hw, le_refl]
    · simp only [cutRaw, ite_eq_right hw, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cut the moving-cell coefficients by the sum of centre and travelling momentum. -/
def input {a : Cell} {c : Constants} {first N : ℕ} {S : Set Space3}
    (hS : MeasurableSet S) (v : State a c first N) : State a c first N :=
  ofAdmissible (cutRaw_admissible hS v)

theorem input_raw {a : Cell} {c : Constants} {first N : ℕ} {S : Set Space3}
    (hS : MeasurableSet S) (v : State a c first N) (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun w : Base × Shell n => MovingCellCoefficients.raw (input hS v) n i w.1 w.2 σ) =ᵐ[volume]
      fun w => if w.1.2 + Body.momentum c w.2 ∈ S
        then MovingCellCoefficients.raw v n i w.1 w.2 σ else 0 := by
  refine (ofAdmissible_raw (cutRaw_admissible hS v) n i σ).trans (ae_of_all _ fun w => ?_)
  by_cases hw : w.1.2 + Body.momentum c w.2 ∈ S <;> simp only [cutRaw, hw, ite_true, ite_false, Pi.zero_apply]

open private coefficient_allowed travellingWave_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
open MovingShellRepresentative (shellRepresentatives)

/-- At each allowed index the curried coefficient is cut on the translated
travelling event, with a base momentum shared by all indices. -/
theorem curry_input {a : Cell} {c : Constants} {first N : ℕ} (x : Realized c)
    {S : Set Space3} (hS : MeasurableSet S) (v : State a c first N) :
    ∀ᵐ z : Base ∂volume, ∀ i : MovingCellInternal.Allowed N,
      MovingCellSections.curry x (input hS v) z i =
        RowMomentum.cut x (shifted z.2 S) (MovingCellSections.curry x v z i) := by
  let w := MovingCellSections.curry x (input hS v)
  let u := MovingCellSections.curry x v
  have hcoeff (n : ℕ) (i : MovingCellInternal.Allowed N) (σ : Spins n) :
      ∀ᵐ q : Base × Shell n ∂volume,
        MovingCellInternal.coefficient x shellRepresentatives N n (w q.1) i.val q.2 σ =
          if q.1.2 + Body.momentum c q.2 ∈ S then
            MovingCellInternal.coefficient x shellRepresentatives N n (u q.1) i.val q.2 σ else 0 := by
    filter_upwards [MovingCellSections.curry_reads x (input hS v) n i.val σ,
      MovingCellSections.curry_reads x v n i.val σ, input_raw hS v n i.val σ] with q hw hu hr
    exact hw.trans (hr.trans (congrArg (fun t => if q.1.2 + Body.momentum c q.2 ∈ S then t else 0) hu.symm))
  have hs (n : ℕ) (i : MovingCellInternal.Allowed N) (σ : Spins n) :=
    Measure.ae_ae_of_ae_prod (hcoeff n i σ)
  have he := ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun σ => hs n i σ
  filter_upwards [he] with z hz i
  apply (RowTableSpectrum.sectors x).ext
  intro n
  have h := ae_all_iff.mpr (hz n i)
  rw [coefficient_allowed x shellRepresentatives (n := n) (w z) i,
    coefficient_allowed x shellRepresentatives (n := n) (u z) i] at h
  change x.F.wave n (w z i) =ᵐ[volume] x.F.wave n (RowMomentum.cut x (shifted z.2 S) (u z i))
  filter_upwards [h, travellingWave_ae x shellRepresentatives n (w z i),
    travellingWave_ae x shellRepresentatives n (u z i),
    RowMomentum.cut_wave x (shifted_measurable z.2 hS) n (u z i)] with k hk hw hu hr
  funext σ
  refine (congrFun hw σ).symm.trans ((hk σ).trans ?_)
  rw [hr]
  by_cases hmem : z.2 + Body.momentum c k ∈ S
  · rw [ite_eq_left hmem, ite_eq_left (show Body.momentum c k ∈ shifted z.2 S from hmem)]
    exact congrFun hu σ
  · simp only [ite_eq_right hmem, ite_eq_right (show Body.momentum c k ∉ shifted z.2 S from hmem), Pi.zero_apply]

open MovingFillingFamilies
open MovingFieldGenerators (localRead generatorRead generatorRead_ae pairGenerators dense_pairGenerators)
open MovingFieldBridge (bridge physical shellMeasure ae_shell_iff raw_ae)
open HardFibreProduct (remainderMomentum measurable_remainderMomentum)
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private indicatorValue_ae indicatorCLM from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

private theorem occupation_cut {c : Constants} (x : Realized c) (P : Space3)
    {S : Set Space3} (hS : MeasurableSet S) (t : x.H.E) :
    ∀ᵐ e ∂occupationMeasure,
      OccupationRead.read x (RowMomentum.cut x (shifted P S) t) e =
        if P + remainderMomentum c e ∈ S then OccupationRead.read x t e else 0 := by
  have hw : ∀ᵐ e ∂occupationMeasure,
      x.F.wave e.1 (RowMomentum.cut x (shifted P S) t) e.2.1 e.2.2 =
        if P + remainderMomentum c e ∈ S then x.F.wave e.1 t e.2.1 e.2.2 else 0 := by
    apply ae_occupation_iff.mpr
    intro i
    filter_upwards [RowMomentum.cut_wave x (shifted_measurable P hS) i.1 t] with k hk
    change x.F.wave i.1 (RowMomentum.cut x (shifted P S) t) k i.2 =
      if P + Body.momentum c k ∈ S then x.F.wave i.1 t k i.2 else 0
    by_cases h : P + Body.momentum c k ∈ S
    · rw [ite_eq_left h]
      rw [ite_eq_left (show Body.momentum c k ∈ shifted P S from h)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right h]
      rw [ite_eq_right (show Body.momentum c k ∉ shifted P S from h)] at hk
      exact congrFun hk i.2
  filter_upwards [hw, OccupationRead.read_ae x t,
    OccupationRead.read_ae x (RowMomentum.cut x (shifted P S) t)] with e hw hr hl
  exact hl.trans (hw.trans (congrArg (fun w => if P + remainderMomentum c e ∈ S then w else 0) hr.symm))

private abbrev InternalSpace {c : Constants} (x : Realized c) (N : ℕ) :=
  (MovingCellInternal.internal x.H N).E

private def coordinateMap {c : Constants} (x : Realized c) (N : ℕ) (T : Op x.H) :
    InternalSpace x N →L[ℂ] InternalSpace x N := by
  have hcoord (u : InternalSpace x N) (i : MovingCellInternal.Allowed N) :
      ‖T (u i)‖ ≤ ‖((‖T‖ : ℂ) • u : InternalSpace x N) i‖ := by
    change ‖T (u i)‖ ≤ ‖(‖T‖ : ℂ) • u i‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)]
    exact T.le_opNorm (u i)
  let L : InternalSpace x N →ₗ[ℂ] InternalSpace x N :=
    { toFun := fun u => ⟨fun i => T (u i), (lp.memℓp ((‖T‖ : ℂ) • u)).mono' (hcoord u)⟩
      map_add' := fun u v => lp.ext (funext fun i => T.map_add (u i) (v i))
      map_smul' := fun z u => lp.ext (funext fun i => T.map_smul z (u i)) }
  refine L.mkContinuous ‖T‖ fun u => ?_
  have h : ‖L u‖ ≤ ‖(‖T‖ : ℂ) • u‖ := lp.norm_mono (by norm_num) (hcoord u)
  exact h.trans (by
    have hnorm := lp.norm_const_smul_le (by norm_num : (2 : ℝ≥0∞) ≠ 0) (‖T‖ : ℂ) u
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)] using hnorm)

private theorem coordinateMap_pair {c : Constants} (x : Realized c) (N : ℕ) (T : Op x.H)
    (t : x.H.E) (i : MovingCellInternal.Allowed N) :
    coordinateMap x N T ((MovingCellInternal.split x.H N).pair t (MovingCellInternal.basis N i)) =
      (MovingCellInternal.split x.H N).pair (T t) (MovingCellInternal.basis N i) := by
  apply lp.ext
  funext j
  change T (((MovingCellInternal.split x.H N).pair t (MovingCellInternal.basis N i)) j) =
    ((MovingCellInternal.split x.H N).pair (T t) (MovingCellInternal.basis N i)) j
  simp only [MovingCellInternal.split_pair_apply, map_smul]

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private def graphEvent (c : Constants) (a : Cell) (S : Set Space3) : Set (Base × Ordered a) :=
  {ze | ze.1.2 + remainderMomentum c ze.2.1 ∈ S}

private theorem graphEvent_measurable (c : Constants) (a : Cell) {S : Set Space3} (hS : MeasurableSet S) :
    MeasurableSet (graphEvent c a S) :=
  (measurable_fst.snd.add ((measurable_remainderMomentum c).comp measurable_snd.fst)) hS

private theorem localRead_cut {S : Set Space3} (hS : MeasurableSet S) (z : Base)
    (u : (product (first := first) x a hN).internal.E) :
    ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
      localRead (first := first) x F a hN hmargin z
        (coordinateMap x (N (rowCell a)) (RowMomentum.cut x (shifted z.2 S)) u) e =
        if (z,e) ∈ graphEvent c a.val S then localRead (first := first) x F a hN hmargin z u e else 0 := by
  let X := product (first := first) x a hN
  let μ := occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)
  let K := localRead (first := first) x F a hN hmargin z
  let T := RowMomentum.cut x (shifted z.2 S)
  let A : X.internal.E →L[ℂ] X.internal.E := coordinateMap x (N (rowCell a)) T
  let D : Set (Ordered a.val) := {e | (z,e) ∈ graphEvent c a.val S}
  have hD : MeasurableSet D :=
    (graphEvent_measurable c a.val hS).preimage (measurable_const.prodMk measurable_id)
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := indicatorCLM hD
  have hKL : K.comp A = L.comp K := by
    apply ContinuousLinearMap.ext_on (dense_pairGenerators (first := first) x a hN)
    intro v hv
    rcases hv with ⟨⟨t,i⟩,rfl⟩
    let u' := X.split.pair t (X.basis i)
    let w' := X.split.pair (T t) (X.basis i)
    have hp : A u' = w' := coordinateMap_pair x (N (rowCell a)) T t i
    change K (A u') = L (K u')
    rw [hp]
    apply Lp.ext
    filter_upwards [generatorRead_ae (first := first) x F a hN hmargin t i z,
      generatorRead_ae (first := first) x F a hN hmargin (T t) i z,
      indicatorValue_ae hD (K u'),
      Measure.quasiMeasurePreserving_fst.ae (occupation_cut x z.2 hS t)] with e ht hw hI hc
    change K w' e = L (K u') e
    change generatorRead (first := first) x F a t i (z,e) = K u' e at ht
    change generatorRead (first := first) x F a (T t) i (z,e) = K w' e at hw
    change L (K u') e = D.indicator (K u') e at hI
    rw [← hw, hI, indicator_apply]
    unfold generatorRead
    change OccupationRead.read x (T t) e.1 = if e ∈ D then _ else 0 at hc
    by_cases hz : a.val.fibreDomain first z.1 z.2
    · rw [ite_eq_left hz, hc]
      by_cases he : e ∈ D
      · rw [ite_eq_left he, ← ht, generatorRead, ite_eq_left hz, ite_eq_left he]
      · simp only [ite_eq_right he, zero_mul, mul_zero]
    · simp only [ite_eq_right hz, ← ht, generatorRead, ite_self]
  have he : K (A u) = L (K u) := congrArg (fun M : X.internal.E →L[ℂ] Lp ℂ 2 μ => M u) hKL
  filter_upwards [indicatorValue_ae hD (K u)] with e h
  rw [show localRead (first := first) x F a hN hmargin z
    (coordinateMap x (N (rowCell a)) (RowMomentum.cut x (shifted z.2 S)) u) e = (L (K u)) e from
      congrArg (fun f : Lp ℂ 2 μ => f e) he]
  exact h.trans (indicator_apply _ _ _)

/-- Cutting a moving state multiplies its actual graph read by the physical
total-momentum indicator. -/
theorem graph_read_cut {S : Set Space3} (hS : MeasurableSet S)
    (v : State a.val c first (N (rowCell a))) :
    let B := bridge (first := first) x F a hN hmargin
    ∀ᵐ ze ∂B.graphMeasure,
      B.read (MovingCellSections.curry x (input hS v)) ze =
        if ze ∈ graphEvent c a.val S then B.read (MovingCellSections.curry x v) ze else 0 := by
  let X := product (first := first) x a hN
  let B := bridge (first := first) x F a hN hmargin
  let u : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x v
  let w : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x (input hS v)
  let D := graphEvent c a.val S
  let g (ze : Base × Ordered a.val) := if ze ∈ D then B.read u ze else 0
  have hm : Measurable g :=
    Measurable.ite (graphEvent_measurable c a.val hS)
      (Lp.stronglyMeasurable (B.read u)).measurable measurable_const
  change ∀ᵐ ze ∂B.graphMeasure, B.read w ze = g ze
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read w)).measurable hm)
  filter_upwards [B.slices u, B.slices w, curry_input x hS v] with z hu hw hz
  have hz' : w z = coordinateMap x (N (rowCell a)) (RowMomentum.cut x (shifted z.2 S)) (u z) :=
    lp.ext (funext hz)
  have hc := localRead_cut x F a hN hmargin hS z (u z)
  filter_upwards [hu, hw, hc] with e h₁ h₂ h₃
  exact h₂.trans ((congrArg (fun y => localRead (first := first) x F a hN hmargin z y e) hz').trans
    (h₃.trans (congrArg (fun y => if (z,e) ∈ D then y else 0) h₁.symm)))

open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly
open MovingBlockSymmetrization (orderedCoefficient assemble occupationSector OccupationCoefficients Counts)

/-- The physical coefficient on each fixed occupation branch carries the
indicator of total momentum in the appended shell. -/
theorem raw_cut {S : Set Space3} (hS : MeasurableSet S)
    (v : State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        MovingFieldBridge.raw x F a hN hmargin (input hS v) n l q t f =
          if Body.momentum c (appendBlocks n a.val.hardCount l q) ∈ S
            then MovingFieldBridge.raw x F a hN hmargin v n l q t f else 0 := by
  let B := bridge (first := first) x F a hN hmargin
  have hg := B.physicalLaw.quasiMeasurePreserving.ae (graph_read_cut x F a hN hmargin hS v)
  have hbranch := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  filter_upwards [hbranch t f, raw_ae x F a hN hmargin (input hS v) t f, raw_ae x F a hN hmargin v t f]
    with q hq hL hR
  let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
  change B.read (MovingCellSections.curry x (input hS v)) (physical c a.val e) =
    if physical c a.val e ∈ graphEvent c a.val S
      then B.read (MovingCellSections.curry x v) (physical c a.val e) else 0 at hq
  have hm : Body.momentum c (appendBlocks n a.val.hardCount l q) =
      (physical c a.val e).1.2 + remainderMomentum c e.1 := by
    change Body.momentum c (Fin.append q.1 (Fin.append q.2.1 q.2.2)) =
      (Body.momentum c q.2.1 + Body.momentum c q.2.2) + Body.momentum c q.1
    rw [momentum_append, momentum_append, add_comm]
  exact hL.trans (hq.trans (by
    change (if (physical c a.val e).1.2 + remainderMomentum c e.1 ∈ S
      then B.read (MovingCellSections.curry x v) (physical c a.val e) else 0) = _
    rw [hm, hR]))

private theorem ordered_cut {S : Set Space3} (hS : MeasurableSet S)
    (v : State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin (input hS v) n l) k σ =
        if Body.momentum c k ∈ S
          then orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l) k σ else 0 := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  filter_upwards [raw_cut x F a hN hmargin hS v n l] with q hq σ
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin (input hS v) n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) =
      if Body.momentum c (appendBlocks n a.val.hardCount l q) ∈ S
        then orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l)
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) else 0
  simp only [orderedCoefficient, Equiv.symm_apply_apply]
  by_cases hh : s.2.1 = fun _ => sc
  · simp only [ite_eq_left hh]
    exact hq s.1 s.2.2
  · simp only [ite_eq_right hh, ite_self]

private theorem assemble_cut {c : Constants} {S : Set Space3} {n h l : ℕ}
    {u w : Sector (n + (h + l))}
    (he : ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      w k σ = if Body.momentum c k ∈ S then u k σ else 0) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      assemble w k σ = if Body.momentum c k ∈ S then assemble u k σ else 0 := by
  have hp (π : Equiv.Perm (Fin (n + (h + l)))) :=
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  have hπ (π : Equiv.Perm (Fin (n + (h + l)))) :
      w (k ∘ π) (σ ∘ π) = if Body.momentum c k ∈ S then u (k ∘ π) (σ ∘ π) else 0 := by
    simpa only [momentum_perm c k π] using hk π (σ ∘ π)
  by_cases hS : Body.momentum c k ∈ S
  · simp only [MovingBlockSymmetrization.assemble, symmetrize, Pi.smul_apply, hπ, ite_eq_left hS]
  · simp only [MovingBlockSymmetrization.assemble, symmetrize, Pi.smul_apply, hπ, ite_eq_right hS, Finset.sum_const_zero,
      zero_div, smul_zero]

private theorem occupationSector_cut {c : Constants} {S : Set Space3} {h : ℕ}
    {g f : OccupationCoefficients h}
    (he : ∀ n l, ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      orderedCoefficient (f n l) k σ =
        if Body.momentum c k ∈ S then orderedCoefficient (g n l) k σ else 0)
    (d : ℕ) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      occupationSector f d k σ =
        if Body.momentum c k ∈ S then occupationSector g d k σ else 0 := by
  have hp (q : Counts h d) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      piece f q k σ = if Body.momentum c k ∈ S then piece g q k σ else 0 := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_cut (he n l)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  by_cases hS : Body.momentum c k ∈ S
  · simp only [occupationSector, Finset.sum_apply, hk, ite_eq_left hS]
  · simp only [occupationSector, Finset.sum_apply, hk, ite_eq_right hS, Finset.sum_const_zero]

/-- The physical total-momentum projection intertwines the actual attachment
with multiplication by the centre-plus-travelling indicator on its source. -/
theorem attach_cut
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    {S : Set Space3} (hS : MeasurableSet S) (v : State a.val c first (N (rowCell a))) :
    MovingPhysicalAttachment.attach x F a hN hmargin ho (input hS v) =
      RowMomentum.cut x S (MovingPhysicalAttachment.attach x F a hN hmargin ho v) := by
  let w := MovingPhysicalAttachment.attach x F a hN hmargin ho v
  let w' := MovingPhysicalAttachment.attach x F a hN hmargin ho (input hS v)
  change w' = RowMomentum.cut x S w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (RowMomentum.cut x S w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (MovingFieldBridge.raw x F a hN hmargin v) d :=
    MovingBlockSymmetrization.attachOccupations_wave x.F
      (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho v) d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (MovingFieldBridge.raw x F a hN hmargin (input hS v)) d :=
    MovingBlockSymmetrization.attachOccupations_wave x.F
      (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho (input hS v)) d
  have hp := occupationSector_cut (ordered_cut x F a hN hmargin hS v) d
  filter_upwards [hL, hR, hp, RowMomentum.cut_wave x hS d w] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₂, h₃ σ, h₄, h₁]
  by_cases hmem : Body.momentum c k ∈ S <;> simp [hmem]

/-- Every physical momentum event preserves the range of a moving-cell attachment. -/
theorem attach_range_cut
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    {S : Set Space3} (hS : MeasurableSet S) :
    MapsTo (RowMomentum.cut x S) (Set.range (MovingPhysicalAttachment.attach x F a hN hmargin ho))
      (Set.range (MovingPhysicalAttachment.attach x F a hN hmargin ho)) := by
  rintro _ ⟨v,rfl⟩
  exact ⟨input hS v, attach_cut x F a hN hmargin ho hS v⟩

end QG.Scalar.Binding.MovingAttachmentMomentum
