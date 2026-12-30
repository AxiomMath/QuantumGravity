import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonSlotGram
import QG.Scalar.Integration.Emission.RegisteredStationarySupport

/-! The literal signed polygon column and the installed stationary slot read. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson
open QG.Canonical.BH.IdleLaw (Opening Feed Live places polygonMeasure)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOrderedFocusedRange

open QG.Canonical.PolygonView
open QG.Scalar.Integration
open PhysicalPolygonRead (Coefficients Insertion coefficient_norm_sq)
open PhysicalPolygonEmbedding (OrderedCarrier polygonCoefficient)
open PhysicalPolygonJointWave (selectedRealized selectedRealized_joint
  polygonCoefficient_aemeasurable)
open PhysicalPolygonOccupationScreen (Admitted hTag)
open PhysicalPolygonPackedColumn (branch rowMass total)
open PhysicalPolygonPackedNorm (branchSet packed_rowMass_hasSum)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryOpening (Family)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private opening_geometry opening_fibre from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
open private rawBranch rawBranch_add rawBranch_smul from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private orderedCarrier_ae orderedCarrier_add orderedCarrier_smul
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonSlotGram

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {radius : Radius} {cal : Body.Calibration radius}

private abbrev coefficientHilbert (P : Opening B s) : Hilbert :=
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SigmaFinite (polygonMeasure P.frame.μ) := by unfold polygonMeasure; infer_instance
  let : MeasurableSpace.CountablyGenerated Mat3 := by
    change MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ)
    infer_instance
  let : IsSeparable (polygonMeasure P.frame.μ) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Coefficients P) :=
    Lp.SecondCountableTopology (E := x.H.E)
  ⟨Coefficients P⟩

private abbrev sectionOf (P : Opening B s) : (coefficientHilbert P).E →
    PhysicalPolygonRead.Base → x.H.E := fun U => ⇑(show Coefficients P from U)

/-- The original symmetrized sum of both ordered clock branches, in sector `N`. -/
def literalSector (z : Slot) (U : Coefficients P) (N : ℕ) : Sector N :=
  PhysicalPolygonPackedColumn.total P.polygonChart (selectedRealized x) z (sectionOf P) N U

def Fibre (z : Slot) (U : Coefficients P) : Prop :=
  ∀ᵐ q ∂polygonMeasure P.frame.μ, U q ≠ 0 →
    P.polygonChart.armAt q.2.2.2 = arm z ∧
      P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The two literal ordered sectors satisfy the physical occupation screen. -/
abbrev LiteralOrdered (z : Slot) (U : Coefficients P) (odd : Bool) (n : ℕ) : Prop :=
  OrderedCarrier (Admitted P.polygonChart c odd n)
    (rawBranch P.polygonChart (selectedRealized x) z (sectionOf P) odd n U)

private structure Geometry (P : Opening B s) where
  pole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))
  sets : ∀ z odd, MeasurableSet (branchSet P.polygonChart z odd)
  jacobian : ∀ odd, AEMeasurable (PhysicalPolygonRead.jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))

private theorem literal_rows (H : Geometry P) (z : Slot) :
    ∀ odd n (U : (coefficientHilbert P).E) σ,
      AEMeasurable
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z
          (⇑(show Coefficients P from U)) σ)
        (PhysicalPolygonEmbedding.rowProduct P.polygonChart odd n) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  intro odd n U σ
  exact polygonCoefficient_aemeasurable P.polygonChart x z
    (Lp.memLp U) odd (H.pole odd) (H.sets z odd) n σ

private theorem literal_exists (H : Geometry P) (z : Slot) (U : Coefficients P)
    (hf : Fibre z U) (ho : ∀ odd n, LiteralOrdered z U odd n) :
    ∃ v : x.H.E, (∀ N, x.F.wave N v =ᵐ[volume] literalSector z U N) ∧ ‖v‖ ^ 2 = ‖U‖ ^ 2 := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let A := P.polygonChart
  let X := selectedRealized x
  let K := coefficientHilbert P
  let V : K.E → PhysicalPolygonRead.Base → X.H.E := sectionOf P
  let a := fun odd n => Admitted A c odd n
  have hm := packed_rowMass_hasSum A X z (V U) (selectedRealized_joint x (Lp.memLp U))
    hf (H.sets z) (fun odd n σ => literal_rows H z odd n U σ)
    V U rfl (Lp.memLp U) (coefficient_norm_sq U).symm
  have hb (odd : Bool) (n : ℕ) : SymmetricSector (branch A X z V odd U n) :=
    PhysicalPolygonEmbedding.symmetricCarrier_valid (ho odd n)
  have he (odd : Bool) (n : ℕ) :
      (sectorInner (branch A X z V odd U n) (branch A X z V odd U n)).re =
        rowMass A X z V odd n U :=
    PhysicalPolygonEmbedding.polygonSector_mass A c odd n (ho odd n) (H.jacobian odd)
      (literal_rows H z odd n U)
  have hn (odd : Bool) (n : ℕ) : 0 ≤ rowMass A X z V odd n U :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hE : Summable (fun n => rowMass A X z V false n U) :=
    hm.summable.of_nonneg_of_le (hn false) (fun n => le_add_of_nonneg_right (hn true n))
  have hO : Summable (fun n => rowMass A X z V true n U) :=
    hm.summable.of_nonneg_of_le (hn true) (fun n => le_add_of_nonneg_left (hn false n))
  have hApart (N : ℕ) : ∀ᵐ q : Shell N ∂volume, ∀ σ,
      PhysicalPolygonEmbedding.shiftedSectors (branch A X z V false U) N q σ = 0 ∨
      PhysicalPolygonEmbedding.shiftedSectors (branch A X z V true U) N q σ = 0 := by
    let W : K.E → PhysicalPolygonRead.Base → X.H.E := fun _ => V U
    exact PhysicalPolygonBranchSupport.branch_separation A X z W (r s.1) a
      (fun odd n _ => ho odd n) (fun odd n _ _ => hTag A c odd n) U N
  obtain ⟨v, hv, hvNorm⟩ := PhysicalPolygonEmbedding.exists_allPolygonOccupations x
    (branch A X z V false U) (branch A X z V true U) (hb false) (hb true)
    (hE.congr fun n => (he false n).symm) (hO.congr fun n => (he true n).symm) hApart
  refine ⟨v, hv, ?_⟩
  calc
    ‖v‖ ^ 2 = (∑' n, rowMass A X z V false n U) + ∑' n, rowMass A X z V true n U := by
      rw [hvNorm]
      congr 1
      · exact tsum_congr (he false)
      · exact tsum_congr (he true)
    _ = ‖U‖ ^ 2 := by rw [← hE.tsum_add hO, hm.tsum_eq]

private theorem literal_sub (H : Geometry P) (z : Slot) (U W : Coefficients P) (N : ℕ) :
    literalSector z (U - W) N =ᵐ[volume] literalSector z U N - literalSector z W N := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let A := P.polygonChart
  let X := selectedRealized x
  let V := sectionOf P
  have hAdd := PhysicalPolygonLinearity.total_add A X z V (literal_rows H z) H.jacobian
    (Lp.coeFn_add U ((-1 : ℂ) • W)) N
  have hSmul := PhysicalPolygonLinearity.total_smul A X z V (literal_rows H z) H.jacobian
    (Lp.coeFn_smul (-1 : ℂ) W) N
  simpa only [literalSector, V, X, A, neg_smul, one_smul, sub_eq_add_neg]
    using hAdd.trans (EventuallyEq.add (EventuallyEq.refl _ _) hSmul)

private theorem literal_ordered_sub (H : Geometry P) (z : Slot) (U W : Coefficients P)
    (odd : Bool) (n : ℕ) (hU : LiteralOrdered z U odd n) (hW : LiteralOrdered z W odd n) :
    LiteralOrdered z (U - W) odd n := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let A := P.polygonChart
  let X := selectedRealized x
  let V := sectionOf P
  have hAdd := rawBranch_add A X z V (literal_rows H z) H.jacobian odd n U ((-1 : ℂ) • W)
    (Lp.coeFn_add U ((-1 : ℂ) • W))
  have hSmul := rawBranch_smul A X z V (literal_rows H z) H.jacobian odd n (-1 : ℂ) W
    (Lp.coeFn_smul (-1 : ℂ) W)
  have he := hAdd.trans (EventuallyEq.add (EventuallyEq.refl _ _) hSmul)
  have ho := orderedCarrier_add hU (orderedCarrier_smul hW (-1 : ℂ))
  apply orderedCarrier_ae ho
  simpa only [V, X, A, neg_smul, one_smul, sub_eq_add_neg] using he.symm

private theorem literal_injective (H : Geometry P) (z : Slot) {U W : Coefficients P}
    (hU : Fibre z U) (hW : Fibre z W)
    (hoU : ∀ odd n, LiteralOrdered z U odd n) (hoW : ∀ odd n, LiteralOrdered z W odd n)
    (he : ∀ N, literalSector z U N =ᵐ[volume] literalSector z W N) :
    U = W := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hf : Fibre z (U - W) := by
    filter_upwards [hU, hW, Lp.coeFn_sub U W] with q hU hW hd hn
    change (U - W) q = U q - W q at hd
    by_cases h : U q = 0
    · exact hW fun hw => hn (by rw [hd, h, hw, sub_self])
    · exact hU h
  obtain ⟨v, hv, hn⟩ := literal_exists H z (U - W) hf
    (fun odd n => literal_ordered_sub H z U W odd n (hoU odd n) (hoW odd n))
  have hv0 : v = 0 := by
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    have h0 : x.F.wave N (0 : x.H.E) =ᵐ[volume] 0 := by
      let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
      simpa only [zero_smul] using S.wave_smul N (0 : ℂ) (0 : x.H.E)
    refine (hv N).trans ((literal_sub H z U W N).trans (?_ : _ =ᵐ[volume] 0)) |>.trans h0.symm
    filter_upwards [he N] with q hq
    exact sub_eq_zero.mpr hq
  rw [hv0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
  have hz : ‖U - W‖ = 0 := by nlinarith [sq_nonneg ‖U - W‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- The installed slot reads its own column back through the full packed adjoint. -/
theorem view_slotInsertion (D : Insertion P) (z : Slot) (u : (D.space z).E) :
    D.view z (D.slotInsertion z u) = D.read z u := by
  change D.read z ((D.put.toContinuousLinearMap.adjoint (D.slotInsertion z u)) z) = _
  let a := lp.single (E := fun z => (D.space z).E) 2 z u
  have h : D.put.toContinuousLinearMap.adjoint (D.slotInsertion z u) = a := by
    change D.put.toContinuousLinearMap.adjoint (D.put a) = a
    exact DFunLike.congr_fun D.put.adjoint_comp_self a
  rw [h]
  exact congrArg (D.read z) (lp.single_apply_self _ _ _)

/-- A supplied installed column is expressed by its own packed read,
with its full scalar fibre and the ordered occupation screen. -/
structure PackedSlotColumn (D : Insertion P) (z : Slot) (u : (D.space z).E) : Prop where
  fibre : Fibre z (D.read z u)
  ordered : ∀ odd n, LiteralOrdered z (D.read z u) odd n
  wave : ∀ N, x.F.wave N (D.slotInsertion z u) =ᵐ[volume] literalSector z (D.read z u) N

open PhysicalPolygonRowClosure (includePacked read_includePacked)
open PhysicalPolygonSlotGram (SlotProfile)

/-- Existing slot profiles supply the packed read model once the closed-row
put on the included packed vector is identified with the installed column. -/
theorem packedSlotColumn_of_profile (D : Insertion P) (z : Slot)
    (profile : SlotProfile D (fun odd n => Admitted P.polygonChart c odd n) z)
    (u : (D.space z).E) (hPut : profile.put (includePacked D z u) = D.slotInsertion z u) :
    PackedSlotColumn D z u := by
  let w := includePacked D z u
  have hRead : PhysicalPolygonRowClosure.read D z w = D.read z u :=
    read_includePacked D z u
  refine ⟨?_, ?_, ?_⟩
  · rw [← hRead]
    exact profile.source w
  · intro odd n
    rw [← hRead]
    exact profile.ordered odd n w
  · intro N
    rw [← hPut, ← hRead]
    exact profile.wave N w

section Resident

open QG.Canonical
open QG.Canonical.BH.IdleLaw (seed Feed.place)
open QG.Witness (pairNorm)
open private pair_zero_right from QG.Canonical.BlackHoles.KineticCut
open private ongoing_le op_le_apply free_le restore_le seedBound seed_le
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

private def residentBody (P : Opening B s) (l : Option P.partnerFrame.Index) (q : ℕ × ℕ) :
    x.H.E →L[ℂ] P.transport.K.E :=
  if h : 0 < q.1 ∧ q.2 < dimension P.d q.1 then P.transport.body q.1 ⟨q.2,h.2⟩ l
  else 0

private theorem residentBody_contract (l : Option P.partnerFrame.Index) (q : ℕ × ℕ)
    (u : x.H.E) : ‖residentBody P l q u‖ ≤ ‖u‖ := by
  unfold residentBody
  split
  next h =>
    by_cases hl : PartnerWalk.legal s q.1 l
    · exact (P.transport.isometry q.1 ⟨q.2,h.2⟩ l hl u).le
    · rw [P.transport.invalid q.1 ⟨q.2,h.2⟩ l hl, zero_apply, norm_zero]
      exact norm_nonneg _
  next =>
    simp

private theorem residentBody_apart (l : Option P.partnerFrame.Index) :
    ∀ (q q' : ℕ × ℕ), q ≠ q' → ∀ u u',
      ⟪residentBody P l q u, residentBody P l q' u'⟫_ℂ = 0 := by
  intro q q' h u u'
  unfold residentBody
  split
  next hq =>
    split
    next hq' =>
      apply P.transport.separate q.1 q'.1 ⟨q.2,hq.2⟩ ⟨q'.2,hq'.2⟩ l l
      intro he
      have h₁ := congrArg (fun a : ℕ × ℕ × Option P.partnerFrame.Index => a.1) he
      have h₂ := congrArg (fun a : ℕ × ℕ × Option P.partnerFrame.Index => a.2.1) he
      exact h (Prod.ext h₁ h₂)
    next =>
      simp
  next =>
    simp

private theorem residentBody_bessel (l : Option P.partnerFrame.Index)
    (S : Finset (ℕ × ℕ)) (u : P.transport.K.E) :
    ∑ q ∈ S, ‖(residentBody P l q).adjoint u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let a (q : ℕ × ℕ) := (residentBody P l q).adjoint u
  let W (q : ℕ × ℕ) := residentBody P l q (a q)
  let y := ∑ q ∈ S, W q
  let b := ∑ q ∈ S, ‖a q‖ ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖y‖ ^ 2 ≤ b := by
    change ‖∑ q ∈ S, W q‖ ^ 2 ≤ _
    have hd : ‖∑ q ∈ S, W q‖ ^ 2 = ∑ q ∈ S, ‖W q‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      simp only [sum_inner, inner_sum]
      change (∑ q ∈ S, ∑ q' ∈ S, ⟪W q', W q⟫_ℂ).re = _
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_eq_single_of_mem q hq]
      · exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
      · intro q' _ hne
        exact residentBody_apart l q' q hne _ _
    rw [hd]
    exact Finset.sum_le_sum fun q _ =>
      pow_le_pow_left₀ (norm_nonneg _) (residentBody_contract l q (a q)) 2
  have he : (⟪y,u⟫_ℂ).re = b := by
    change (⟪∑ q ∈ S, W q,u⟫_ℂ).re = _
    rw [sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro q _
    change (⟪residentBody P l q (a q),u⟫_ℂ).re = _
    rw [← (residentBody P l q).adjoint_inner_right]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hy : ‖y‖ ≤ Real.sqrt b :=
    (Real.le_sqrt (norm_nonneg _) hb).2 hn
  have hbu : b ≤ Real.sqrt b * ‖u‖ := by
    calc
      b = (⟪y,u⟫_ℂ).re := he.symm
      _ ≤ ‖y‖ * ‖u‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ Real.sqrt b * ‖u‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hs : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  change b ≤ _
  by_cases h : b = 0
  · rw [h]
    exact sq_nonneg _
  · have hpos : 0 < Real.sqrt b := Real.sqrt_pos.2 (lt_of_le_of_ne hb (Ne.symm h))
    have hbound : Real.sqrt b ≤ ‖u‖ := by
      apply le_of_mul_le_mul_left _ hpos
      simpa only [← pow_two, hs] using hbu
    rw [← hs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2

private theorem moving_bessel (G : Feed cal P) (i : Fin 2) (t : ℝ)
    (l : Option P.partnerFrame.Index) (S : Finset (ℕ × ℕ)) (u : P.transport.K.E) :
    ∑ q ∈ S, ‖QG.Canonical.BH.IdleLaw.moving P G.E (.resident i q.1 q.2) t l u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h (q : ℕ × ℕ) :
      QG.Canonical.BH.IdleLaw.moving P G.E (.resident i q.1 q.2) t l u =
        (residentBody P l q).adjoint (P.transport.ongoing P.turn t i u) := by
    by_cases hq : 0 < q.1 ∧ q.2 < dimension P.d q.1
    · simp [QG.Canonical.BH.IdleLaw.moving, residentBody, hq]
    · simp [QG.Canonical.BH.IdleLaw.moving, residentBody, hq]
  simp_rw [h]
  exact (residentBody_bessel l S _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (ongoing_le P t i u) 2)

private theorem residentPlace_le (G : Feed cal P) (i : Fin 2) (q : ℕ × ℕ)
    (l : Option P.partnerFrame.Index) (hq : 0 < q.1 ∧ q.2 < dimension P.d q.1) :
    ‖G.place (.resident i q.1 q.2) l‖ ≤ 1 := by
  by_cases h : PartnerWalk.legal s q.1 l
  · cases l with
    | none =>
      simpa [Feed.place, Slot.amount, h] using (G.level (.resident i q.1 q.2)).2.1
    | some l =>
      exact (by simpa [Feed.place, Slot.amount, h] using
        ((G.high i q.1 ⟨q.2,hq.2⟩ hq.1 h).2 l).1)
  · simp [Feed.place, Slot.amount, h]

private theorem norm_sum_le_card_mul_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (g : ι → E) :
    ‖∑ i, g i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => ‖g i‖) (f := fun _ => (1 : ℝ)) (g := fun i => ‖g i‖ ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h

private def oldSquared (G : Feed cal P) (v : x.H.E) (q : Four) : ℝ :=
  ∑ j, ‖G.precut.apply (G.old j v) q‖ ^ 2

private abbrev orientationCard (P : Opening B s) : ℝ := Fintype.card (Fin P.orient)
private abbrev partnerCard (P : Opening B s) : ℝ := Fintype.card (Option P.partnerFrame.Index)

private theorem field_resident_finset (G : Feed cal P) (v : x.H.E) {g : Mat3}
    (hg : spinFrame g) (a : PartnerFrame.Signs) (i : Fin 2) (S : Finset (ℕ × ℕ)) (p : Four) :
    ∑ q ∈ S, ‖QG.Canonical.BH.IdleLaw.fieldContinued G v g a (.resident i q.1 q.2) p‖ ^ 2 ≤
      partnerCard P * orientationCard P * (partnerCard P * seedBound P ^ 2 * oldSquared G v p) := by
  let t := p.1 - opens s
  let A (j : Fin P.orient) := G.precut.apply (G.old j v) p
  let z (q : ℕ × ℕ) := Slot.resident i q.1 q.2
  let M (q : ℕ × ℕ) (l : Option P.partnerFrame.Index) (j : Fin P.orient) :=
    QG.Canonical.BH.IdleLaw.moving P G.E (z q) t l (seed G g a j)
  let J (q : ℕ × ℕ) (l : Option P.partnerFrame.Index) (j : Fin P.orient) :=
    P.join.mix t (P.join.joint.pair (QG.Canonical.BH.OldSource.fly x p.1 (A j))
      (P.axes.rotate g a (M q l j)))
  have hJ (q : ℕ × ℕ) (l : Option P.partnerFrame.Index) (j : Fin P.orient) :
      ‖J q l j‖ ≤ ‖A j‖ * ‖M q l j‖ := by
    apply (op_le_apply _ (P.join.Γ t).1 _).trans
    rw [pairNorm, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (free_le _ _) (norm_nonneg _)
  have hp (q : ℕ × ℕ) (l : Option P.partnerFrame.Index) :
      ‖G.place (z q) l (QG.Canonical.BH.IdleLaw.travelling G v g a (z q) l p)‖ ≤ ‖QG.Canonical.BH.IdleLaw.travelling G v g a (z q) l p‖ := by
    by_cases hq : 0 < q.1 ∧ q.2 < dimension P.d q.1
    · exact op_le_apply _ (residentPlace_le G i q l hq) _
    · have hz : QG.Canonical.BH.IdleLaw.travelling G v g a (z q) l p = 0 := by
        simp [QG.Canonical.BH.IdleLaw.travelling, z, QG.Canonical.BH.IdleLaw.moving, hq,
          pair_zero_right]
      rw [hz, map_zero]
  have hField (q : ℕ × ℕ) :
      ‖QG.Canonical.BH.IdleLaw.fieldContinued G v g a (z q) p‖ ^ 2 ≤
        (partnerCard P * orientationCard P) *
          ∑ l : Option P.partnerFrame.Index, ∑ j : Fin P.orient, ‖A j‖ ^ 2 * ‖M q l j‖ ^ 2 := by
    unfold QG.Canonical.BH.IdleLaw.fieldContinued
    refine (pow_le_pow_left₀ (norm_nonneg _) (restore_le _ _) 2).trans
      ((norm_sum_le_card_mul_sq _).trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    refine (pow_le_pow_left₀ (norm_nonneg _) (hp q l) 2).trans
      ((norm_sum_le_card_mul_sq (J q l)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hJ q l j) 2
  calc
    _ ≤ ∑ q ∈ S, (partnerCard P * orientationCard P) *
        ∑ l : Option P.partnerFrame.Index, ∑ j : Fin P.orient, ‖A j‖ ^ 2 * ‖M q l j‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => hField q
    _ = (partnerCard P * orientationCard P) *
        ∑ l : Option P.partnerFrame.Index, ∑ j : Fin P.orient, ‖A j‖ ^ 2 *
          ∑ q ∈ S, ‖M q l j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (partnerCard P * orientationCard P) *
        ∑ _l : Option P.partnerFrame.Index, ∑ j : Fin P.orient, ‖A j‖ ^ 2 * seedBound P ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (moving_bessel G i t l S (seed G g a j)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (seed_le G hg a j) 2)
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, oldSquared, A]
      ring

open private Joint ContinuedSquare continuedMap transformMap coefficientTerm coefficientMap
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

private theorem continuation_norm_sq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (W : Lp x.H.E 2 μ) : ‖W‖ ^ 2 = ∫ q, ‖W q‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

private theorem continuation_resident_summable (G : Feed cal P) (v : x.H.E) (i : Fin 2)
    (a : PartnerFrame.Signs) (h : ∀ z, ContinuedSquare G z) :
    Summable (fun q : ℕ × ℕ => ‖continuedMap G (.resident i q.1 q.2) (h _) a v‖ ^ 2) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let μ := P.frame.μ.prod (volume : Measure Four)
  let W (q : ℕ × ℕ) := continuedMap G (.resident i q.1 q.2) (h _) a v
  let C := partnerCard P * orientationCard P * (partnerCard P * seedBound P ^ 2)
  let guard (p : Mat3 × Four) := C * oldSquared G v p.2
  have hGuard : Integrable guard μ := by
    have hOld : Integrable (oldSquared G v) (volume : Measure Four) :=
      integrable_finsetSum _ fun j _ =>
        (Lp.memLp (G.precut.apply (G.old j v))).integrable_norm_pow (by decide)
    exact (MeasurePreserving.integrable_comp_of_integrable measurePreserving_snd hOld).const_mul C
  refine summable_of_sum_le (c := ∫ p, guard p ∂μ) (fun q => sq_nonneg ‖W q‖) fun S => ?_
  have hI (q : ℕ × ℕ) : Integrable (fun p => ‖W q p‖ ^ 2) μ :=
    (Lp.memLp (W q)).integrable_norm_pow (by decide)
  change (∑ q ∈ S, ‖W q‖ ^ 2) ≤ _
  simp_rw [continuation_norm_sq]
  rw [← integral_finsetSum S (fun q _ => hI q)]
  apply integral_mono_ae (integrable_finsetSum S fun q _ => hI q) hGuard
  have hW : ∀ᵐ p ∂μ, ∀ q : ℕ × ℕ,
      W q p = QG.Canonical.BH.IdleLaw.fieldContinued G v p.1 a (.resident i q.1 q.2) p.2 :=
    ae_all_iff.mpr fun q => (h (.resident i q.1 q.2) v a).coeFn_toLp
  filter_upwards [hW, (Measure.quasiMeasurePreserving_fst
    (ν := (volume : Measure Four))).ae P.frame.uniform.2.1] with p hp hg
  change (∑ q ∈ S, ‖W q p‖ ^ 2) ≤ guard p
  simp only [hp]
  simpa only [guard, C, mul_assoc] using field_resident_finset G v hg a i S p.2

private theorem summable_sq_finite_sum {ι κ E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (F : ι → κ → E) (h : ∀ j, Summable (fun q => ‖F j q‖ ^ 2)) :
    Summable (fun q => ‖∑ j, F j q‖ ^ 2) := by
  have hSum (S : Finset ι) : Summable (fun q => ∑ j ∈ S, ‖F j q‖ ^ 2) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      simpa only [Finset.sum_insert hj] using (h j).add ih
  exact ((hSum Finset.univ).mul_left (Fintype.card ι : ℝ)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun q => norm_sum_le_card_mul_sq (fun j => F j q))

private theorem resident_coefficient_summable (G : Feed cal P) (v : x.H.E) (i : Fin 2)
    (h : ∀ z, ContinuedSquare G z) (hk : ∀ j, MemLp (P.packed.key j) 2 volume) :
    Summable (fun q : ℕ × ℕ => ‖coefficientMap G (.resident i q.1 q.2) (h _) hk v‖ ^ 2) := by
  let K (e : PartnerFrame.Signs) (d : Bool) : Joint P →L[ℂ] Coefficients P :=
    PartnerEntry.scalarFourier e d • ∑ j, (coefficientTerm P (.resident i 0 0) e j (hk j)).comp
      (transformMap G)
  let W (q : ℕ × ℕ) (a : PartnerFrame.Signs) :=
    continuedMap G (.resident i q.1 q.2) (h _) a v
  have hTerm (q : ℕ × ℕ) (e : PartnerFrame.Signs) (j : Fin P.packed.n) :
      coefficientTerm P (.resident i q.1 q.2) e j (hk j) =
        coefficientTerm P (.resident i 0 0) e j (hk j) := rfl
  have hEq (q : ℕ × ℕ) :
      coefficientMap G (.resident i q.1 q.2) (h _) hk v =
        ∑ e : PartnerFrame.Signs, ∑ d : Bool, K e d (W q (e.1,d)) := by
    simp only [coefficientMap, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hTerm, K, W]
  simp_rw [hEq]
  apply summable_sq_finite_sum
  intro e
  apply summable_sq_finite_sum
  intro d
  have hs : Summable (fun q => ‖W q (e.1,d)‖ ^ 2) := continuation_resident_summable G v i _ h
  refine (hs.mul_left (‖K e d‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun q => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((K e d).le_opNorm _) 2

end Resident

section Stationary

variable (A : Family B) (key : Live B) (G : Feed cal (A.table.atKey key))
  (v : x.H.E)

local notation "O" => (A.table.atKey key)
local notation "coef" => (fun z => registeredStationaryCoefficient A key G z v)

private theorem stationaryGeometry : Geometry (A.table.atKey key) := by
  let l := late A.charts A.floor key
  obtain ⟨hPole, hSet, hJ⟩ := opening_geometry A.charts A.copy l (A.atKey key)
  exact ⟨hPole, hSet, hJ⟩

private theorem stationaryFibre (z : Slot) : Fibre z (coef z) :=
  opening_fibre A.charts A.copy (late A.charts A.floor key) (A.atKey key) G z v

private theorem stationaryOrdered (hw : Windows key.val G.bodies.C) (z : Slot)
    (odd : Bool) (n : ℕ) : LiteralOrdered z (coef z) odd n :=
  PhysicalOrderedCarrier.orderedCoefficient_carrier
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G z v hw odd n

/-- The signed ordered coefficient has a unique literal Fock column of exactly
the same squared norm, on the original stationary table and chart. -/
theorem exists_literalColumn (hw : Windows key.val G.bodies.C) (z : Slot) :
    ∃! u : x.H.E, (∀ N, x.F.wave N u =ᵐ[volume] literalSector z (coef z) N) ∧
      ‖u‖ ^ 2 = ‖coef z‖ ^ 2 := by
  obtain ⟨u, hu, hn⟩ := literal_exists (stationaryGeometry A key) z (coef z)
    (stationaryFibre A key G v z) (stationaryOrdered A key G v hw z)
  exact ⟨u, ⟨hu, hn⟩, fun u' hu' =>
    QG.Scalar.Scattering.wave_extensionality x.F (fun N => (hu'.1 N).trans (hu N).symm)⟩

/-- A comparison of the entire installed Fock column identifies the original
signed coefficient in the focused read, and the read equality gives the
same sector comparison. -/
theorem slot_read_eq_iff (hw : Windows key.val G.bodies.C)
    (K : PhysicalPolygonReadData O) (z : Slot) (u : (K.insertion.space z).E)
    (hPacked : PackedSlotColumn K.insertion z u) :
    K.read.view z (K.insertion.slotInsertion z u) = coef z ↔
      ∀ N, x.F.wave N (K.insertion.slotInsertion z u) =ᵐ[volume] literalSector z (coef z) N := by
  change K.insertion.view z (K.insertion.slotInsertion z u) = coef z ↔ _
  rw [view_slotInsertion]
  constructor
  · intro h N
    rw [← h]
    exact hPacked.wave N
  · intro h
    exact literal_injective (stationaryGeometry A key) z hPacked.fibre
      (stationaryFibre A key G v z) hPacked.ordered
      (stationaryOrdered A key G v hw z)
      (fun N => (hPacked.wave N).symm.trans (h N))

/-- A whole-column comparison in the designated installed slot gives actual
range membership for the literal original coefficient. -/
theorem coefficient_mem_range_of_column (hw : Windows key.val G.bodies.C)
    (K : PhysicalPolygonReadData O) (z : Slot) (u : (K.insertion.space z).E)
    (hPacked : PackedSlotColumn K.insertion z u)
    (h : ∀ N, x.F.wave N (K.insertion.slotInsertion z u) =ᵐ[volume] literalSector z (coef z) N) :
    coef z ∈ Set.range (K.insertion.read z) := by
  refine ⟨u, ?_⟩
  have he := (slot_read_eq_iff A key G v hw K z u hPacked).mpr h
  change K.insertion.view z (K.insertion.slotInsertion z u) = _ at he
  simpa only [view_slotInsertion] using he

private theorem departed_summable (i : Fin 3) :
    Summable (fun d : Option ℕ => ‖coef (.departed i d)‖ ^ 2) := by
  let b := ⌊(r key.val.1) ^ 3⌋₊ + 1
  let S : Finset (Option ℕ) := insert none ((Finset.range b).image some)
  apply summable_of_ne_finset_zero (s := S)
  intro d hd
  cases d with
  | none => simp [S] at hd
  | some t =>
    have ht : b ≤ t := by
      by_contra! h
      exact hd (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr h, rfl⟩))
    have hDate : (r key.val.1) ^ 3 < (t : ℝ) := by
      exact Nat.lt_of_floor_lt (show ⌊(r key.val.1) ^ 3⌋₊ < t from ht)
    change ‖registeredStationaryCoefficient A key G (.departed i (some t)) v‖ ^ 2 = 0
    rw [registeredStationaryCoefficient_departed_zero A key G v i t hDate, norm_zero]
    norm_num

private def slotEquiv : ((Fin 2 × (ℕ × ℕ)) ⊕ (Fin 3 × Option ℕ)) ≃ Slot where
  toFun
    | Sum.inl (i,m,k) => .resident i m k
    | Sum.inr (i,d) => .departed i d
  invFun
    | .resident i m k => Sum.inl (i,m,k)
    | .departed i d => Sum.inr (i,d)
  left_inv := by rintro (⟨i,m,k⟩ | ⟨i,d⟩) <;> rfl
  right_inv := by intro z; cases z <;> rfl

/-- The exact original signed coefficients are square-summable on the full
stationary slot set under the feed laws alone. -/
theorem coefficient_summable : Summable (fun z => ‖coef z‖ ^ 2) := by
  let l := late A.charts A.floor key
  have hr (i : Fin 2) : Summable (fun q : ℕ × ℕ => ‖coef (.resident i q.1 q.2)‖ ^ 2) :=
    resident_coefficient_summable G v i
      (fun z u a => PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
        A.charts A.copy l (A.atKey key) G u a z)
      (PhysicalOpeningContinuation.packed_key_memLp A.charts A.copy l (A.atKey key))
  apply slotEquiv.summable_iff.mp
  apply Summable.sum
  · exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).2 ⟨hr, (summable_of_hasFiniteSupport (Set.toFinite _))⟩
  · exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).2
      ⟨departed_summable A key G v, (summable_of_hasFiniteSupport (Set.toFinite _))⟩

/-- The registration existence criterion applied to exact inserted-column comparisons. -/
theorem focusedPlacement_of_columns (hw : Windows key.val G.bodies.C)
    (K : PhysicalPolygonReadData O)
    (h : ∀ z, coef z ≠ 0 → ∃ u : (K.insertion.space z).E, PackedSlotColumn K.insertion z u ∧
      ∀ N, x.F.wave N (K.insertion.slotInsertion z u) =ᵐ[volume] literalSector z (coef z) N) :
    ∃ out, places G K.read v out := by
  apply (registeredStationaryPlaces_exists_iff A key G K v).2
  refine ⟨fun z => ?_, coefficient_summable A key G v⟩
  by_cases hz : coef z = 0
  · exact ⟨0, (map_zero _).trans hz.symm⟩
  · obtain ⟨u, hPacked, hColumn⟩ := h z hz
    exact coefficient_mem_range_of_column A key G v hw K z u hPacked hColumn

/-- If the installed read has the literal packed realization in each slot,
the full inserted-column test characterizes focused placement. -/
theorem focusedPlacement_iff_columns (hw : Windows key.val G.bodies.C)
    (K : PhysicalPolygonReadData O)
    (hPacked : ∀ z (u : (K.insertion.space z).E), PackedSlotColumn K.insertion z u) :
    (∃ out, places G K.read v out) ↔
      ∀ z, coef z ≠ 0 → ∃ u : (K.insertion.space z).E, ∀ N,
        x.F.wave N (K.insertion.slotInsertion z u) =ᵐ[volume] literalSector z (coef z) N := by
  constructor
  · intro h z _
    obtain ⟨u, hu⟩ := ((registeredStationaryPlaces_exists_iff A key G K v).1 h).1 z
    refine ⟨u, (slot_read_eq_iff A key G v hw K z u (hPacked z u)).1 ?_⟩
    change K.insertion.view z (K.insertion.slotInsertion z u) = _
    rw [view_slotInsertion, hu]
  · intro h
    apply focusedPlacement_of_columns A key G v hw K
    intro z hz
    obtain ⟨u, hu⟩ := h z hz
    exact ⟨u, hPacked z u, hu⟩

/-- On an actual focused placement the square sum is exact and determines
the unique output through the installed read. -/
theorem focusedPlacement_norm (K : PhysicalPolygonReadData O) {out : x.H.E}
    (h : places G K.read v out) :
    (∀ out', places G K.read v out' → out' = out) ∧
      HasSum (fun z => ‖coef z‖ ^ 2) (‖out‖ ^ 2) :=
  registeredStationaryPlaces_unique_norm A key G K.read h

end Stationary

end QG.Scalar.Microscopic.PhysicalOrderedFocusedRange
