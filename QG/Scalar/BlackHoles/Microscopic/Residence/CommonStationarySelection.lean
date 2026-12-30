import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalWalk
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitMenuSelection
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedNonterminalMean

/-! The physical stationary selection retains an extra finite family on
the same dyadic draw that passes the scalar and whole-clock menu. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators Topology ENNReal ComplexOrder Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

section Menu

variable {Level : Type*} [Fintype Level] {dim : Level → ℕ}
variable {frame : Measure ScalarModel.Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert}
variable {κ : Type*} [Fintype κ]

/-- The original dyadic finite menu also admits a finite family of
supplemental tests, with enough unused Haar mass to impose all margins on
one open set. The additional tests can majorize a physical error. -/
theorem strictVisitMenu_with_extra (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple dim → ℝ)
    (scalarInner scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (herror : ∀ j p, Continuous (error j p))
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple dim) frame fibre)
    (clockInner clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (hclockCont : ∀ j p, Continuous ((clock p).loss j))
    (hscalarSlack : ∀ j p, scalarInner j p < scalarOuter j p)
    (hclockSlack : ∀ j p, clockInner j p < clockOuter j p)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hr' : r ≠ ∞) (b k : ℕ)
    (hmesh : ∀ w ∈ G.widths P, (w : ℝ≥0∞) ≤ r ^ b)
    (hscalar : ∀ j p, mixerTupleHaar dim {U | scalarInner j p < error j p U} ≤
      QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k)
    (hclockPos : ∀ j p, 0 < clockInner j p)
    (hclock : ∀ j p,
      (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂mixerTupleHaar dim) ≤
        ENNReal.ofReal ((clockInner j p) ^ 2) *
          QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k)
    (extra : κ → MixerTuple dim → ℝ) (extraInner extraOuter : κ → ℝ)
    (hextraCont : ∀ a, Continuous (extra a))
    (hextraSlack : ∀ a, extraInner a < extraOuter a)
    (budget : κ → ℝ≥0∞)
    (hextra : ∀ a, mixerTupleHaar dim {U | extraInner a < extra a U} ≤ budget a)
    (hroom : ∑ a, budget a < 1 - (r ^ (k + 2))⁻¹) :
    let good := strictVisitMenu P G error scalarOuter clock clockOuter ∩
      {U | ∀ a, extra a U < extraOuter a}
    IsOpen good ∧ good.Nonempty := by
  let base := QG.Scalar.Evaporation.testMenu P G error scalarInner (fun j p => (herror j p).measurable)
    clock clockInner
  let addon := QG.Scalar.Evaporation.FiniteMenu.ofErrors extra extraInner (fun a => (hextraCont a).measurable)
  have hbase : 1 - (r ^ (k + 2))⁻¹ ≤ mixerTupleHaar dim base.good :=
    (mixerTestMenu_dyad_good P G error scalarInner (fun j p => (herror j p).measurable)
      clock clockInner r hr hr' b k hmesh hscalar hclockPos hclock).1
  have hpass : ∃ U ∈ base.good, U ∈ addon.good := by
    by_contra! h
    have hsub : base.good ⊆ ⋃ a, addon.bad a := by
      intro U hU
      have hn := h U hU
      simpa only [QG.Scalar.Evaporation.FiniteMenu.good, Set.mem_compl_iff, not_not] using hn
    have hsum := (addon.measure_bad_le (mixerTupleHaar dim)).trans
      (Finset.sum_le_sum fun a _ => hextra a)
    exact (not_lt_of_ge (hbase.trans ((measure_mono hsub).trans hsum))) hroom
  constructor
  · apply (strictVisitMenu_open P G error scalarOuter clock clockOuter herror hclockCont).inter
    have he : {U | ∀ a, extra a U < extraOuter a} = ⋂ a, {U | extra a U < extraOuter a} := by
      ext U
      simp
    rw [he]
    exact isOpen_iInter_of_finite fun a => isOpen_lt (hextraCont a) continuous_const
  · obtain ⟨U, hU, hUa⟩ := hpass
    have h := (base.mem_good U).mp hU
    have ha := (addon.mem_good U).mp hUa
    refine ⟨U, ⟨?_, ?_⟩, ?_⟩
    · intro j p
      exact (not_lt.mp (h ⟨Sum.inl j,p⟩)).trans_lt (hscalarSlack j p)
    · intro j p
      exact (not_lt.mp (h ⟨Sum.inr j,p⟩)).trans_lt
        (pow_lt_pow_left₀ (hclockSlack j p) (hclockPos j p).le (by decide : 2 ≠ 0))
    · intro a
      exact (not_lt.mp (ha a)).trans_lt (hextraSlack a)

/-- A supplemental family with the same cardinality exponent as the
original menu fits inside the unused mass under the same per-test budget. -/
theorem commonStationarySelection_extra_room (r : ℝ≥0∞) (hr : 2 ≤ r)
    (hr' : r ≠ ∞) (C k : ℕ) (hcard : (Fintype.card κ : ℝ≥0∞) ≤ r ^ C)
    {budget : κ → ℝ≥0∞} (hbudget : ∀ a, budget a ≤ QG.Scalar.Evaporation.selectionAllowance r C k) :
    ∑ a, budget a < 1 - (r ^ (k + 2))⁻¹ := by
  have hr1 : (1 : ℝ≥0∞) < r := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hr
  have hsum := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hbudget a).trans
    (QG.Scalar.Evaporation.sum_selectionAllowance r hr1 hr' C k hcard)
  have hp : (4 : ℝ≥0∞) ≤ r ^ (k + 2) := by
    calc
      (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 := by norm_num
      _ ≤ r ^ 2 := by gcongr
      _ ≤ r ^ (k + 2) := pow_le_pow_right₀ hr1.le (by omega)
  have hq : (r ^ (k + 2))⁻¹ ≤ (4 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
  have hquarter : (4 : ℝ≥0∞)⁻¹ < 1 - (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity : (0 : ℝ) ≤ 4⁻¹)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact (hsum.trans hq).trans_lt (hquarter.trans_le (tsub_le_tsub_left hq 1))

end Menu


section StrictPrefix

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*}
  {start : Level} {dim : Level → ℕ}

/-- A continuous majorant for the physical frequency deviation, with its
deterministic bias kept separate from the random finite path loss. -/
def nonterminalSelectionError (T : StrictHaarTree Level Edge start)
    (A : ∀ v w, Edge v w → Matrix (Fin (dim w)) (Fin (dim v)) ℂ)
    (ρ : Matrix (Fin (dim start)) (Fin (dim start)) ℂ)
    (keep : Level → Prop) (hfit : T.Substochastic A) (N : ℕ)
    (bias : ℝ) (U : MixerTuple dim) : ℝ :=
  bias + T.discrepancy A ρ keep hfit N U

theorem nonterminalSelectionError_continuous (T : StrictHaarTree Level Edge start)
    (A : ∀ v w, Edge v w → Matrix (Fin (dim w)) (Fin (dim v)) ℂ)
    (ρ : Matrix (Fin (dim start)) (Fin (dim start)) ℂ)
    (keep : Level → Prop) (hfit : T.Substochastic A) (N : ℕ) (bias : ℝ) :
    Continuous (nonterminalSelectionError T A ρ keep hfit N bias) := by
  refine continuous_const.add (continuous_finsetSum _ fun v _ => ?_)
  exact ((T.continuous_mass A ρ N v).sub continuous_const).abs

variable [Fintype Level]

/-- The real inequality
`N² (2B) r^(C+k+2) ≤ floor (δ-bias)²`
pays for one strict-prefix test at the same per-test exceptional-mass
budget used by the dyadic menu. Here `floor` bounds the actual dimensions
at retained source nodes, and `B` bounds their retained word counts. -/
theorem nonterminalSelectionError_bad_le (T : StrictHaarTree Level Edge start)
    (A : ∀ v w, Edge v w → Matrix (Fin (dim w)) (Fin (dim v)) ℂ)
    (ρ : Matrix (Fin (dim start)) (Fin (dim start)) ℂ)
    (keep : Level → Prop) (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N B : ℕ) {floor : ℝ} (hfloor : 0 < floor)
    (hd : ∀ i < N, ∀ a, keep (T.level i a) → 2 ≤ dim (T.level i a))
    (hdim : ∀ i < N, ∀ a, keep (T.level i a) → floor ≤ (dim (T.level i a) : ℝ))
    (hwords : ∀ i < N, ∀ a, keep (T.level i a) → Fintype.card (T.Child i a) ≤ B)
    (r : ℝ) (hr : 0 < r) (C k : ℕ) {bias δ : ℝ} (hδ : bias < δ)
    (hbudget : (N : ℝ)^2 * (2 * B) * r^(C+k+2) ≤ floor * (δ-bias)^2) :
    mixerTupleHaar dim {U | δ < nonterminalSelectionError T A ρ keep hfit N bias U} ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) C k := by
  refine QG.Scalar.Evaporation.strictPrefix_measure_bad_le T A ρ keep hkeep hfit hρ htrace N B hfloor hd hdim hwords
    _ (K := 1) hδ (fun U => by simp [nonterminalSelectionError]) _ ?_
  have hp : 0 < r ^ (C+k+2) := pow_pos hr _
  have hreal : (N : ℝ)^2 * (2 * B / floor) ≤ (δ - bias)^2 / r^(C+k+2) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hfloor hp).2
    exact hbudget.trans_eq (mul_comm _ _)
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_pow hr.le] at h
  simpa only [one_pow, one_mul, QG.Scalar.Evaporation.selectionAllowance, div_eq_mul_inv] using h

end StrictPrefix

section PhysicalRead

open QG.Canonical QG.Canonical.BH.IdleLaw
open QG.Scalar.Evaporation.SortedSectionClock (Section)
open QG.Scalar.Evaporation.SortedNonterminalMean (conditionalScalar)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {S : QG.Canonical.BH.System w f J F} {T : Table S}
variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*}
  {start : Level} {dim : Level → ℕ}

/-- A selected majorant bound transfers to the same physical scalar comparison. The
deterministic uniform bias is the comparison to the original strict-path columns, with
their conditional old marginals unchanged. This step uses the unit conditional frequency
test. -/
theorem nonterminalRead_of_common_margin
    (s : Live S) (tree : StrictHaarTree Level Edge start)
    (A : ∀ v w, Edge v w → Matrix (Fin (dim w)) (Fin (dim v)) ℂ)
    (ρ : Matrix (Fin (dim start)) (Fin (dim start)) ℂ)
    (keep : Level → Prop) (hfit : tree.Substochastic A) (N : ℕ)
    (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R) (u : tree.Node N → Section T s)
    (physical : MixerTuple dim → ℝ) (U : MixerTuple dim) {bias δ : ℝ}
    (hphysical : |physical U - ∑ a ∈ Finset.univ.filter (fun a => keep (tree.level N a)),
      conditionalScalar s R E (u a) * tree.mass A ρ N a U| ≤ bias)
    (hselect : nonterminalSelectionError tree A ρ keep hfit N bias U < δ) :
    |physical U - ∑ a ∈ Finset.univ.filter (fun a => keep (tree.level N a)),
      conditionalScalar s R E (u a) * tree.numerical A hfit N a| < δ := by
  let p := ∑ a ∈ Finset.univ.filter (fun a => keep (tree.level N a)),
    conditionalScalar s R E (u a) * tree.mass A ρ N a U
  let q := ∑ a ∈ Finset.univ.filter (fun a => keep (tree.level N a)),
    conditionalScalar s R E (u a) * tree.numerical A hfit N a
  have hdis : |p - q| ≤ tree.discrepancy A ρ keep hfit N U := by
    dsimp only [p, q]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact QG.Scalar.Evaporation.SortedNonterminalMean.strictPrefix_nonterminal_test_le s tree A ρ keep hfit N U
      R E hR u
  change |physical U - q| < δ
  rw [show physical U - q = (physical U - p) + (p - q) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hphysical hdis)).trans_lt hselect

end PhysicalRead


section Installation

variable {c : Constants} {s : IdleLaw.Setting} {F : Barrier} {d : Mesh s}
  {frame : Measure ScalarModel.Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert}
  {κ : Type*} [Fintype κ]

private theorem stationary_dimension_mono (hs : 0 < spacing s) : Monotone (dimension d) := by
  intro i j hij
  unfold dimension Driven.dim
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  have hmass : (i : ℝ) * spacing s ≤ (j : ℝ) * spacing s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hs.le
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hs.le) hmass 2) d.allowed.2.2.2.2.1.1.le

/-- On the installed grid the dimension of the least retained physical
charge suffices in the nonterminal exceptional-mass budget. -/
theorem stationaryNonterminalSelectionError_bad_le (hs : 0 < spacing s)
    (levels : Finset ℕ) {Edge : levels → levels → Type*} {start : levels}
    (T : StrictHaarTree levels Edge start)
    (A : ∀ v w, Edge v w → Matrix (Fin (dimension d w.val)) (Fin (dimension d v.val)) ℂ)
    (ρ : Matrix (Fin (dimension d start.val)) (Fin (dimension d start.val)) ℂ)
    (keep : levels → Prop) (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N B l : ℕ) (hfloor : 2 ≤ dimension d l) (hl : ∀ z, keep z → l ≤ z.val)
    (hwords : ∀ i < N, ∀ a, keep (T.level i a) → Fintype.card (T.Child i a) ≤ B)
    (r : ℝ) (hr : 0 < r) (C k : ℕ) {bias δ : ℝ} (hδ : bias < δ)
    (hbudget : (N : ℝ)^2 * (2 * B) * r^(C+k+2) ≤ (dimension d l : ℝ) * (δ-bias)^2) :
    mixerTupleHaar (fun j : levels => dimension d j.val)
      {U | δ < nonterminalSelectionError T A ρ keep hfit N bias U} ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) C k := by
  have hpos : (0 : ℝ) < dimension d l := by exact_mod_cast (by omega : 0 < dimension d l)
  have hdim (z : levels) (hz : keep z) :
      dimension d l ≤ dimension d z.val := stationary_dimension_mono hs (hl z hz)
  exact nonterminalSelectionError_bad_le T A ρ keep hkeep hfit hρ htrace N B hpos
    (fun i _ a ha => hfloor.trans (hdim (T.level i a) ha))
    (fun i _ a ha => by exact_mod_cast hdim (T.level i a) ha)
    hwords r hr C k hδ hbudget

/-- Install the common dyadic scalar, clock, and supplemental margins as
the right mixers of the original stationary gate. The finite test levels
and all untested positive levels have draining vacuum blocks. The
stationary allocation, reciprocal contact, and strong exit are those
of the physical walk on the original body Hilbert sum. -/
theorem exists_commonStationaryWalk (x : Realized c) (H : Harmonics) (hs : 0 < spacing s)
    (B : StationaryContactData d) (allocation : Allocation d)
    (hRadiates : ∀ m, main d m ∨ lowRange d m →
      ∃ i, ordinaryVacuumResidual allocation F m i < 1)
    (J : Finset ℕ) (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple (fun j : J => dimension d j.val) → ℝ)
    (scalarInner scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (herror : ∀ j p, Continuous (error j p))
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple (fun j : J => dimension d j.val)) frame fibre)
    (clockInner clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (hclockCont : ∀ j p, Continuous ((clock p).loss j))
    (hscalarSlack : ∀ j p, scalarInner j p < scalarOuter j p)
    (hclockSlack : ∀ j p, clockInner j p < clockOuter j p)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hr' : r ≠ ∞) (b k : ℕ)
    (hmesh : ∀ w ∈ G.widths P, (w : ℝ≥0∞) ≤ r ^ b)
    (hscalar : ∀ j p, mixerTupleHaar (fun q : J => dimension d q.val)
      {U | scalarInner j p < error j p U} ≤ QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k)
    (hclockPos : ∀ j p, 0 < clockInner j p)
    (hclock : ∀ j p,
      (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂mixerTupleHaar (fun q : J => dimension d q.val)) ≤
        ENNReal.ofReal ((clockInner j p) ^ 2) * QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k)
    (extra : κ → MixerTuple (fun j : J => dimension d j.val) → ℝ)
    (extraInner extraOuter : κ → ℝ) (hextraCont : ∀ a, Continuous (extra a))
    (hextraSlack : ∀ a, extraInner a < extraOuter a)
    (hcard : (Fintype.card κ : ℝ≥0∞) ≤ r ^ (7 + b * (14 + G.order)))
    (hextra : ∀ a, mixerTupleHaar (fun q : J => dimension d q.val)
      {U | extraInner a < extra a U} ≤ QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k) :
    ∃ (A : StationaryContactData d) (Y : Walk x H (stationaryGates A allocation F)),
      let U (j : J) : LevelMixer (dimension d j.val) := ⟨A.mix j.val, A.unitary j.val⟩
      U ∈ strictVisitMenu P G error scalarOuter clock clockOuter ∧
      (∀ a, extra a U < extraOuter a) ∧
      (∀ m > 0, Tendsto (fun n : ℕ =>
        ‖visitVacuumMatrix d (stationaryGates A allocation F) m ^ n‖) atTop (𝓝 0)) ∧
      (stationaryGates A allocation F).slots = allocation ∧
      Y.K = visitHilbert d x.H := by
  let budget (_ : κ) := QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k
  have hroom := commonStationarySelection_extra_room r hr hr' _ k hcard
    (budget := budget) fun _ => le_rfl
  obtain ⟨hopen, hnonempty⟩ := strictVisitMenu_with_extra P G error scalarInner scalarOuter herror
    clock clockInner clockOuter hclockCont hscalarSlack hclockSlack
    r hr hr' b k hmesh hscalar hclockPos hclock extra extraInner extraOuter hextraCont hextraSlack
    budget hextra hroom
  obtain ⟨A, hA, hdecay⟩ := stationary_mix_of_open B allocation hRadiates J _ hopen hnonempty
  exact ⟨A, physicalWalk x H d hs (stationaryGates A allocation F) hdecay,
    hA.1, hA.2, hdecay, rfl, rfl⟩

end Installation

end QG.Scalar.Microscopic
