import QG.Scalar.BlackHoles.Evaporation.Observations.SortedTapeOrder
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Boson.FreeFlight

/-! Old occupation columns for the physical padded tape. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape
open QG.Canonical QG.Canonical.BH.IdleLaw
open QG.Boson QG.Recognition QG.Witness QG.Scalar.Microscopic

namespace QG.Scalar.Evaporation.SortedOldOccupation

open private occupationProduct occupationCoefficient from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {T : Table B} {P : Tape} {settings : Finset (Live B)}
  {lastOld : Fin P.n} {release : Live B → ℕ → Fin P.n}
  (L : PaddedSort.Layout T R P settings lastOld release)

private abbrev TerminalPoint := Four × Mat3 × PartnerFrame.Signs

private theorem bandWave_positive (G : BandPackets) (j : ℕ) : positiveBand (bandWave G j) := by
  refine ⟨fun n => ?_, G.positive.2.2.1.mul_left, tsupport_mul_subset_right.trans G.positive.2.2.2⟩
  unfold bandWave cis
  have hphase : ContDiff ℝ n (fun k : ℝ => -k * (j : ℝ) * G.sep) := by fun_prop
  exact ((contDiff_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.comp hphase)).cexp.mul (G.positive.2.1 n)

/-- Each early tape mode is a screened square-integrable amplitude on
the physical one-particle space. -/
theorem oldMode_valid (hR : 0 < R) {s : Live B} (hs : s ∈ settings)
    (j : OldGrid.Early P lastOld) : Amplitude (L.oldMode s j) := by
  rw [L.modeDef s hs j]
  apply freeFlight_valid
  apply dilate_valid (mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)))
  exact positiveBand_mode_valid B.H _ (bandWave_positive _ _)

variable (hR : 0 < R) {s : Live B} (hs : s ∈ settings)

private abbrev oldColumns :=
  visitOccupationColumns (visitSectors x) (L.oldMode s) (oldMode_valid L hR hs) (L.oldGram s hs)

private abbrev residualAt (a : Fin (P.digits lastOld)) (p : TerminalPoint) :=
  L.residual s a p.1 p.2.1 p.2.2

private abbrev oldAt (a : P.String) (p : TerminalPoint) :=
  L.old s a p.1 p.2.1 p.2.2

include hR hs in
private theorem residual_portSum (a : Fin (P.digits lastOld)) (p : TerminalPoint)
    (z : OldGrid.Early P lastOld →₀ ℂ) {v : Amp} (hv : Amplitude v) :
    ⟪residualAt L (s := s) a p, x.F.expVec (portSum (L.oldMode s) z + v)⟫_ℂ =
      ⟪residualAt L (s := s) a p, x.F.expVec v⟫_ℂ := by
  induction z using Finsupp.induction_linear generalizing v with
  | zero => rw [map_zero, zero_add]
  | add z y hz hy =>
      rw [map_add, add_assoc, hz (amplitude_add (portSum_valid _ (oldMode_valid L hR hs) y) hv), hy hv]
  | single j b =>
      rw [Finsupp.linearCombination_single, add_comm]
      exact L.residualVacuum s hs a p.1 p.2.1 p.2.2 v hv j b

private theorem residual_mem_zero (a : Fin (P.digits lastOld)) (p : TerminalPoint) :
    residualAt L (s := s) a p ∈ Set.range ((oldColumns L hR hs).V 0) := by
  let S := visitSectors x
  let e := L.oldMode s
  let r := residualAt L (s := s) a p
  have he := oldMode_valid L hR hs
  have ho := L.oldGram s hs
  have hproj : visitCoherentProjection S e (fun _ => False) r = r := by
    apply eqByTotal (physicalCoherent_total e he S)
    rintro ⟨z, v⟩
    rw [← visitCoherentProjection_inner, visitCoherentProjection_filter S e he ho]
    conv in (Finsupp.filter _ _) =>
      equals 0 =>
        ext i
        simp only [Finsupp.filter_apply, ite_false, Finsupp.zero_apply]
    simp only [physicalCoherent, map_zero, zero_add]
    rw [visitSectors_expVec x _ v.val.property,
      visitSectors_expVec x _ (amplitude_add (portSum_valid e he z) v.val.property)]
    simpa only [inner_conj_symm] using
      (congrArg conj (residual_portSum L hR hs a p z v.val.property)).symm
  have hm := (visitCoherentProjection_eq_self S e (fun _ => False) r).mp hproj
  rw [← visitOccupationSubspace_eq S e he ho] at hm
  let V := (oldColumns L hR hs).V 0
  let W := V.toLinearMap.range
  have hW : IsClosed (W : Set x.H.E) := V.isometry.isClosedEmbedding.isClosed_range
  apply closure_minimal _ hW hm
  apply Submodule.span_le.mpr
  rintro _ ⟨n, hn, hnV⟩
  have hzero : n = 0 := Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr hn)
  subst n
  exact hnV

private def residualCoordinate (a : Fin (P.digits lastOld)) (p : TerminalPoint) :
    (oldColumns L hR hs).rem.E :=
  ((oldColumns L hR hs).V 0).toContinuousLinearMap.adjoint (residualAt L (s := s) a p)

/-- The residual column belongs to the zero early-occupation sector. -/
theorem residual_zero_column (a : Fin (P.digits lastOld)) (p : TerminalPoint) :
    (oldColumns L hR hs).V 0 (residualCoordinate L hR hs a p) = residualAt L (s := s) a p := by
  obtain ⟨u, hu⟩ := residual_mem_zero L hR hs a p
  unfold residualCoordinate
  rw [← hu, adjointIso]

/-- Occupations are the actual early digit values. -/
def occupation (lastOld : Fin P.n) (a : P.String) : OldGrid.Early P lastOld →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j.val).val)

@[simp] theorem occupation_apply (a : P.String) (j : OldGrid.Early P lastOld) :
    occupation lastOld a j = (a j.val).val := rfl

private theorem occupation_coefficient (a : P.String) (z : OldGrid.Early P lastOld → ℂ) :
    visitOccupationCoefficient z (occupation lastOld a) =
      ∏ j, PaddedSort.number (z j) (a j.val).val := by
  rw [visitOccupationCoefficient, occupationProduct, Finsupp.prod_fintype]
  · apply Finset.prod_congr rfl
    intro j _
    rfl
  · intro j
    simp [occupationCoefficient]

private theorem coherentTotal : Total (fun v : {v : Amp // Amplitude v} => x.F.expVec v.val) := by
  rw [totalSpan]
  apply x.F.total.mono
  apply Submodule.span_mono
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, rfl⟩

/-- The canonical coherent matrix prescription is the physical occupation
column with the same residual coordinate. -/
theorem old_eq_column (a : P.String) (ha : L.grid.accepts a) (p : TerminalPoint) :
    oldAt L (s := s) a p =
      (oldColumns L hR hs).V (occupation lastOld a) (residualCoordinate L hR hs (a lastOld) p) := by
  apply eqByTotal (coherentTotal (x := x))
  intro v
  have h : ⟪oldAt L (s := s) a p, x.F.expVec v.val⟫_ℂ =
      ⟪(oldColumns L hR hs).V (occupation lastOld a) (residualCoordinate L hR hs (a lastOld) p),
        x.F.expVec v.val⟫_ℂ := by
    rw [L.oldMatrix s hs a ha p.1 p.2.1 p.2.2 v.val v.property, ← visitSectors_expVec x v.val v.property,
      visitOccupation_allocation _ _ (oldMode_valid L hR hs) (L.oldGram s hs) v.val v.property,
      occupation_coefficient, residual_zero_column, mul_comm]
  simpa only [inner_conj_symm] using congrArg conj h

include hR hs in
/-- Different early occupations are orthogonal even for different residual
arguments. Equal occupations preserve the residual inner product. -/
theorem old_inner (a b : P.String) (ha : L.grid.accepts a) (hb : L.grid.accepts b)
    (p q : TerminalPoint) :
    ⟪oldAt L (s := s) a p, oldAt L (s := s) b q⟫_ℂ =
      if occupation lastOld a = occupation lastOld b then
        ⟪residualAt L (s := s) (a lastOld) p, residualAt L (s := s) (b lastOld) q⟫_ℂ
      else 0 := by
  rw [old_eq_column L hR hs a ha, old_eq_column L hR hs b hb]
  by_cases h : occupation lastOld a = occupation lastOld b
  · rw [ite_eq_left h, h, ((oldColumns L hR hs).V (occupation lastOld b)).inner_map_map]
    rw [← residual_zero_column L hR hs (a lastOld) p,
      ← residual_zero_column L hR hs (b lastOld) q,
      ((oldColumns L hR hs).V 0).inner_map_map]
  · rw [ite_eq_right h, (oldColumns L hR hs).orthogonal _ _ h]

/-- Both the early occupations and the final old digit are retained. -/
def SameOld (lastOld : Fin P.n) (a b : P.String) : Prop :=
  occupation lastOld a = occupation lastOld b ∧ a lastOld = b lastOld

include hR hs in
theorem old_memLp (a : P.String) (ha : L.accepts s a) :
    MemLp (oldAt L (s := s) a) 2 (terminalMeasure (T.atKey s).frame.μ) := by
  let V := ((oldColumns L hR hs).V (occupation lastOld a)).toContinuousLinearMap
  let Q := ((oldColumns L hR hs).V 0).toContinuousLinearMap.adjoint
  have h := (L.residualBasis s hs (a lastOld) (a lastOld) ha.1 ha.1).1
  exact ((V.comp Q).comp_memLp' h).ae_eq (Eventually.of_forall fun p =>
    (old_eq_column L hR hs a ha.2.1 p).symm)

include hR hs in
theorem old_gram (a b : P.String) (ha : L.accepts s a) (hb : L.accepts s b) :
    (∫ p, ⟪oldAt L (s := s) a p, oldAt L (s := s) b p⟫_ℂ ∂terminalMeasure (T.atKey s).frame.μ) =
      if SameOld lastOld a b then 1 else 0 := by
  by_cases h : occupation lastOld a = occupation lastOld b
  · simpa only [old_inner L hR hs a b ha.2.1 hb.2.1, h, ite_true, SameOld, true_and,
      residualAt, terminalMeasure] using
      (L.residualBasis s hs (a lastOld) (b lastOld) ha.1 hb.1).2
  · simp [old_inner L hR hs a b ha.2.1 hb.2.1, SameOld, h]

include hR hs in
theorem vector_memLp (a : P.String) (ha : L.accepts s a) :
    MemLp (L.vector s a) 2 (terminalMeasure (T.atKey s).frame.μ) := by
  have hm :=
    (pairWith (T.atKey s).join.joint (L.emitted s a)).comp_memLp' (old_memLp L hR hs a ha)
  apply hm.ae_eq (Eventually.of_forall fun p => ?_)
  rw [PaddedSort.Layout.vector, ite_eq_left ha]
  rfl

/-- Equality of the decoded emitted history and its angular labels
on the finite active list. -/
def SameEmitted (s : Live B) (a b : P.String) : Prop :=
  ∀ k < (T.atKey s).noSlots, L.symbol s a k = L.symbol s b k

/-- The remaining physical Gram input concerns only the emitted leg. -/
def EmittedGram : Prop :=
  ∀ s ∈ settings, ∀ a b, L.accepts s a → L.accepts s b →
    ⟪L.emitted s a, L.emitted s b⟫_ℂ = if SameEmitted L s a b then 1 else 0

theorem sameOld_and_sameEmitted (a b : P.String) (ha : L.accepts s a) (hb : L.accepts s b) :
    SameOld lastOld a b ∧ SameEmitted L s a b ↔ a = b := by
  constructor
  · rintro ⟨hold, hnew⟩
    funext j
    rcases lt_trichotomy j lastOld with hlt | he | hgt
    · exact Fin.ext (congrArg (fun n : OldGrid.Early P lastOld →₀ ℕ => n ⟨j,hlt⟩) hold.1)
    · subst j
      exact hold.2
    · obtain ⟨t, ht, k, hk, he⟩ := L.covered j hgt
      by_cases hts : t = s
      · subst t
        subst j
        exact L.faithful _ hgt (hnew k hk)
      · exact (he ▸ (ha.2.2.1 t ht hts k hk).trans (hb.2.2.1 t ht hts k hk).symm)
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- The old-leg construction supplies the full terminal-section hypotheses
for the tape-order isometry once the physical emitted Gram is furnished. -/
theorem sectionGram (hR : 0 < R) (hNew : EmittedGram L) : SortedTapeOrder.SectionGram L where
  memLp s hs a ha := vector_memLp L hR hs a ha
  gram s hs a b ha hb := by
    simp only [PaddedSort.Layout.vector, ite_eq_left ha, ite_eq_left hb, (T.atKey s).join.joint.inner]
    rw [integral_mul_const, old_gram L hR hs a b ha hb, hNew s hs a b ha hb]
    have he := sameOld_and_sameEmitted L a b ha hb
    by_cases h₁ : SameOld lastOld a b <;> by_cases h₂ : SameEmitted L s a b <;>
      simp [← he, h₁, h₂]


end QG.Scalar.Evaporation.SortedOldOccupation
