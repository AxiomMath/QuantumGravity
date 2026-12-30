import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly

/-! Residual support on packed coefficients before installation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw
  (Opening Feed RecoilSpace PolygonRead polygonMeasure places fieldContinued waveCoefficient clockRadial)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients

open PhysicalPolygonRead (Coefficients Insertion coordinatesOnly jacobianWeight)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot
open PhysicalPolygonResidualSupport
  (ClockFree Windows clockFreeCut clockFree_iff_fixed fieldContinued_recoil_clockFree residualClear_of_clockFree)
open PhysicalPolygonOccupationScreen (ResidualClear ScalarClockBand Admitted admitted_sample_iff)
open private packed_wave_congr waveCoefficient_adjoint polygon_nested_of_ae polygon_ae_of_nested
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private compLpL_mask from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure
open private coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

/-- The coefficient clause of `places` for one slot, on a bare packed
`L²` coefficient and with the original recoil representatives. -/
def CoefficientIdentity (G : Feed p P) (v : x.H.E) (z : Slot) (V : Coefficients P) : Prop :=
  ∀ᵐ g ∂P.frame.μ, ∃ u : PartnerFrame.Signs → RecoilSpace x.H,
    (∀ a, ⇑(u a) =ᵐ[volume] fieldContinued G v g a z) ∧
    ∀ w, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      ⟪w,V (g,k,ζ,y)⟫_ℂ = ∑ e : PartnerFrame.Signs, ∑ b : Bool,
        PartnerEntry.scalarFourier e b * clockRadial P z e (waveCoefficient G w (u (e.1,b)) k) ζ y

/-- The packed coefficient satisfies the same residual cut before
construction of the physical insertion and focus. -/
theorem coefficient_clockFree (G : Feed p P) (hw : Windows s G.bodies.C)
    {v : x.H.E} {z : Slot} {V : Coefficients P} (hCoef : CoefficientIdentity G v z V) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q) := by
  let A := clockFreeCut x s
  let d (q : PhysicalPolygonRead.Base) := A (V q) - V q
  have hd : AEStronglyMeasurable d (polygonMeasure P.frame.μ) :=
    (A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V)).sub
      (Lp.aestronglyMeasurable V)
  have hin (probe : x.H.E) :
      ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
        ⟪probe,d (g,k,ζ,y)⟫_ℂ = 0 := by
    filter_upwards [hCoef] with g hg
    obtain ⟨u, hRep, hRead⟩ := hg
    have hWave : ∀ᵐ k : Space3 ∂volume, ∀ a : PartnerFrame.Signs, ∀ w : x.H.E,
        Canonical.BH.IdleLaw.waveCoefficient G (A.adjoint w) (u a) k =ᵐ[volume]
          Canonical.BH.IdleLaw.waveCoefficient G w (u a) k := by
      apply ae_all_iff.mpr
      intro a
      apply waveCoefficient_adjoint G A (u a)
      exact (fieldContinued_recoil_clockFree G hw v g a z (u a) (hRep a)).mono
        fun _ hp => (clockFree_iff_fixed _).1 hp
    filter_upwards [hRead probe, hRead (A.adjoint probe), hWave] with k hk hkA hkk
    filter_upwards [hk, hkA] with ζ hζ hζA
    filter_upwards [hζ, hζA] with y hy hyA
    change ⟪probe,A (V (g,k,ζ,y)) - V (g,k,ζ,y)⟫_ℂ = 0
    rw [inner_sub_right, ← A.adjoint_inner_left, hyA, hy]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun a => PartnerEntry.scalarFourier e b * a)
      (packed_wave_congr z e (hkk (e.1,b) probe) ζ y)
  have hm (probe : x.H.E) : (fun q => ⟪probe,d q⟫_ℂ) =ᵐ[polygonMeasure P.frame.μ] 0 := by
    have hsurrogate : ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪probe,hd.mk d q⟫_ℂ = 0 := by
      apply polygon_ae_of_nested
      · exact measurableSet_eq_fun
          ((innerSL ℂ probe).continuous.comp_stronglyMeasurable hd.stronglyMeasurable_mk).measurable
          measurable_const
      · filter_upwards [polygon_nested_of_ae hd.ae_eq_mk, hin probe] with g hg hp
        filter_upwards [hg, hp] with k hk hp
        filter_upwards [hk, hp] with ζ hζ hp
        filter_upwards [hζ, hp] with y hy hp
        rw [← hy, hp]
    filter_upwards [hd.ae_eq_mk, hsurrogate] with q hq hz
    exact (congrArg (fun t => ⟪probe,t⟫_ℂ) hq).trans hz
  obtain ⟨S, hS, hmem⟩ := hd.isSeparable_ae_range
  have hz : d =ᵐ[polygonMeasure P.frame.μ] 0 := by
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℂ hS _ hmem
    intro l
    obtain ⟨probe, rfl⟩ := (InnerProductSpace.toDual ℂ x.H.E).surjective l
    simpa only [InnerProductSpace.toDual_apply_apply] using hm probe
  filter_upwards [hz] with q hq
  exact (clockFree_iff_fixed _).2 (sub_eq_zero.mp hq)


/-- The full placement comparison supplies the same coefficient clause. -/
theorem coefficientIdentity_of_places (G : Feed p P) (K : PolygonRead P)
    {v out : x.H.E} (h : places G K v out) (z : Slot) :
    CoefficientIdentity G v z (K.view z out) := h.2 z

section Closure

open PhysicalPolygonRowClosure (rowClosure rowClosure_minimal rowMaskCLM read rowHilbert)

/-- The coefficient cut survives the closed span of all measurable
charge masks of the packed read. -/
theorem rowClosure_clockFree (D : Insertion P) (z : Slot)
    (hRead : ∀ u, ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (D.read z u q))
    {V : Coefficients P} (hV : V ∈ rowClosure D z) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q) := by
  let A := clockFreeCut x s
  let L := A.compLpL 2 (polygonMeasure P.frame.μ)
  let C : Coefficients P →L[ℂ] Coefficients P := L - ContinuousLinearMap.id ℂ _
  have hFixed (V : Coefficients P) : V ∈ C.ker ↔
      ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q) := by
    rw [show V ∈ C.ker ↔ C V = 0 by rfl, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · intro h
      filter_upwards [A.coeFn_compLpL V] with q hq
      exact (clockFree_iff_fixed _).2 (hq.symm.trans (congrArg (fun W : Coefficients P => W q) h))
    · intro h
      apply Lp.ext
      filter_upwards [A.coeFn_compLpL V, h] with q hq hp
      exact hq.trans ((clockFree_iff_fixed _).1 hp)
  apply (hFixed V).1
  refine rowClosure_minimal D z C.ker C.isClosed_ker (fun u => (hFixed _).2 (hRead u)) ?_ hV
  intro S hS V hV
  change L V - V = 0 at hV
  change L (rowMaskCLM hS V) - rowMaskCLM hS V = 0
  rw [show L (rowMaskCLM hS V) = rowMaskCLM hS (L V) from compLpL_mask A _ V,
    sub_eq_zero.mp hV, sub_self]

end Closure

/-- The bare coefficient cut gives the exact residual screen on each
ordered chart sample, with the original ordered TT and scalar prefix. -/
theorem residualClear_rows {V : Coefficients P}
    (h : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q)) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows P.frame.μ odd, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      x.F.wave n (V (coordinatesOnly a)) k j ≠ 0 →
        ResidualClear c (r s.1) odd n (insertMomenta c odd (P.polygonChart.momenta a) k)
          (insertSpins odd τ j) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  filter_upwards [(coordinates_qmp (μ := P.frame.μ) odd).ae h] with a ha
  exact residualClear_of_clockFree _ ha odd (P.polygonChart.momenta a) n

/-- On the physical chart, every nonzero residual spin coefficient gives
an admitted ordered sample. -/
theorem admitted_rows (hband : ScalarClockBand P.polygonChart) {V : Coefficients P}
    (h : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q)) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows P.frame.μ odd, a ∈ P.polygonChart.domain odd →
      ∀ᵐ k : Shell n ∂volume, ∀ j τ,
        x.F.wave n (V (coordinatesOnly a)) k j ≠ 0 →
          Admitted P.polygonChart c odd n (insertMomenta c odd (P.polygonChart.momenta a) k)
            (insertSpins odd τ j) := by
  filter_upwards [residualClear_rows h odd n] with a ha hd
  filter_upwards [ha] with k hk j τ hne
  exact (admitted_sample_iff P.polygonChart c hband hd k j τ).2 (hk j τ hne)

section Ordered

open PhysicalPolygonEmbedding
  (orderedImage orderedImage_measurable orderedRow orderedRow_preserving orderedRaw polygonCoefficient
    polygonCoefficient_insert rowProduct)
open PhysicalPolygonJointWave (selectedRealized selectedRealized_joint selectedRealized_wave)
open PhysicalPolygonOccupationScreen (admitted_sample_iff)
open private carrierE_zero_iff from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private ae_eq_prod_of_slices splitCoordinates insert_splitCoordinates
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private coordinates_restrict_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

private theorem selected_clockFree {V : Coefficients P}
    (h : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q)) (n : ℕ) :
    ∀ᵐ a ∂(polygonMeasure P.frame.μ).prod (volume : Measure (Shell n)), ∀ j,
      (selectedRealized x).F.wave n (V a.1) a.2 j ≠ 0 → clockParticles c (r s.1) a.2 j = ∅ := by
  apply ae_all_iff.mpr
  intro j
  let E : Set (PhysicalPolygonRead.Base × Shell n) := {a | clockParticles c (r s.1) a.2 j ≠ ∅}
  have hE : MeasurableSet E := by
    have hCharge := (PhysicalPolygonRead.carrierCharge_measurable (c := c) (s := s) j).fst
    change Measurable (fun k => carrierE c (r s.1) k j) at hCharge
    have hEq : E = {a : PhysicalPolygonRead.Base × Shell n | carrierE c (r s.1) a.2 j ≠ 0} := by
      ext a
      exact (not_congr (carrierE_zero_iff (s := s) a.2 j)).symm
    rw [hEq]
    exact ((hCharge.comp measurable_snd) (measurableSet_singleton 0)).compl
  let F : PhysicalPolygonRead.Base × Shell n → ℂ := fun a => (selectedRealized x).F.wave n (V a.1) a.2 j
  have hF : AEMeasurable F ((polygonMeasure P.frame.μ).prod volume) :=
    selectedRealized_joint x (Lp.memLp V) n j
  have hz : E.indicator F =ᵐ[(polygonMeasure P.frame.μ).prod volume] 0 := by
    apply ae_eq_prod_of_slices (hF.indicator hE) aemeasurable_const
    filter_upwards [h] with a ha
    filter_upwards [ha n, selectedRealized_wave x n (V a)] with k hk he
    by_cases hm : (a,k) ∈ E
    · rw [Set.indicator_of_mem hm]
      exact (congrFun he j).trans (not_ne_iff.mp fun hn => hm (hk j hn))
    · exact Set.indicator_of_notMem hm _
  filter_upwards [hz] with a ha hne
  by_contra hm
  exact hne ((Set.indicator_of_mem (show a ∈ E from hm) _).symm.trans ha)

/-- The raw ordered insertion has the actual chart admission support.
The coefficient uses the jointly measurable representative of the same
physical residual Fock wave. -/
theorem orderedRaw_admitted (z : Slot) (hband : ScalarClockBand P.polygonChart)
    {V : Coefficients P} (h : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q))
    (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))) :
    ∀ᵐ k ∂volume, ∀ σ,
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z (⇑V) σ) k ≠ 0 →
      Admitted P.polygonChart c odd n k σ := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let A := P.polygonChart
  let : SFinite ((rows P.frame.μ odd).restrict (A.domain odd)) := by
    unfold rows
    infer_instance
  let G := polygonCoefficient A c odd n (x := selectedRealized x) z (⇑V)
  have hProj : Measure.QuasiMeasurePreserving
      (Prod.map coordinatesOnly (id : Shell n → Shell n))
      (rowProduct A odd n) ((polygonMeasure P.frame.μ).prod volume) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (coordinates_restrict_qmp A odd)
      (MeasurePreserving.id volume).quasiMeasurePreserving
  have hSup : ∀ᵐ a ∂rowProduct A odd n, ∀ σ, G σ a ≠ 0 →
      Admitted A c odd n (insertMomenta c odd (A.momenta a.1) a.2) σ := by
    filter_upwards [hProj.ae (selected_clockFree h n),
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n)))).ae
        (ae_restrict_mem (A.measurableDomain odd))] with a hClear ha σ hn
    by_cases harm : A.armAt a.1.shape = arm z
    · have he : ∃ (i : (Fin 16 → Axis × Axis) × Spins n),
          insertSpins odd i.1 i.2 = σ ∧
            (selectedRealized x).F.wave n (V (coordinatesOnly a.1)) a.2 i.2 ≠ 0 := by
        by_contra! hzero
        apply hn
        simp only [G, polygonCoefficient, harm, ite_true]
        apply Finset.sum_eq_zero
        intro i _
        split
        · rename_i hi
          rw [hzero i hi, mul_zero]
        · rfl
      obtain ⟨⟨τ,j⟩, rfl, hj⟩ := he
      exact (admitted_sample_iff A c hband ha a.2 j τ).2
        ((PhysicalPolygonOccupationScreen.residualClear_insert_iff c (r s.1) odd
          (A.momenta a.1) a.2 j τ).2 (hClear j hj))
    · exact False.elim (hn (by simp [G, polygonCoefficient, harm]))
  have hRow := (orderedRow_preserving A c odd n hJ).quasiMeasurePreserving.ae
    ((withDensity_absolutelyContinuous _ _).ae_le hSup)
  have hFull := (ae_restrict_iff' (orderedImage_measurable A c odd n)).mp hRow
  filter_upwards [hFull] with k hk σ hn
  by_cases hm : k ∈ orderedImage A c odd n
  · let a := orderedRow A c odd n k
    have hp : insertMomenta c odd (A.momenta a.1) a.2 = k := by
      change (splitCoordinates c odd n k).1 ∈ A.momenta '' A.domain odd at hm
      change insertMomenta c odd (A.momenta (A.read odd (splitCoordinates c odd n k).1))
        (splitCoordinates c odd n k).2 = k
      rw [show A.momenta (A.read odd (splitCoordinates c odd n k).1) =
        (splitCoordinates c odd n k).1 from A.rightInverse odd hm, insert_splitCoordinates]
    rw [← hp]
    apply hk hm σ
    intro hz
    change orderedRaw A c odd n (G σ) k ≠ 0 at hn
    apply hn
    rw [orderedRaw, ite_eq_left hm]
    dsimp only
    rw [hz, mul_zero]
  · change orderedRaw A c odd n (G σ) k ≠ 0 at hn
    exact False.elim (hn (by rw [orderedRaw, ite_eq_right hm]))


/-- The admission support used to construct a slot profile follows on the
entire closed coefficient space of the actual packed read. -/
theorem rowClosure_orderedRaw_admitted (D : Insertion P) (z : Slot)
    (hband : ScalarClockBand P.polygonChart)
    (hRead : ∀ u, ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (D.read z u q))
    (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (u : (PhysicalPolygonRowClosure.rowHilbert D z).E) :
    ∀ᵐ k ∂volume, ∀ σ,
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z
          (⇑(PhysicalPolygonRowClosure.read D z u)) σ) k ≠ 0 →
      Admitted P.polygonChart c odd n k σ :=
  orderedRaw_admitted z hband (rowClosure_clockFree D z hRead u.2) odd n hJ

end Ordered

section Packed

open PhysicalPolygonEmbeddingAssembly (PackedWave Screen slot_occupied slot_ordered packed_put_of_sectors)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalPolygonReadColumn (readSection)
open PhysicalPolygonRowClosure (includePacked read_includePacked)
open PhysicalPolygonJointWave (selectedRealized)

/-- The exact total Fock wave of the original packed insertion supplies
its occupied ordered read identity on the same chart. -/
theorem packedWave_of_sectors (D : Insertion P)
    (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
    (profiles : ∀ z, SlotProfile D admitted z)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (screen : Screen (P := P) admitted)
    (hWave : ∀ z N (u : (D.space z).E), x.F.wave N (D.slotInsertion z u) =ᵐ[volume]
      PhysicalPolygonPackedColumn.total P.polygonChart (selectedRealized x) z (readSection D z) N u) :
    PackedWave D := by
  have hp z u := packed_put_of_sectors admitted D profiles hWave z u
  constructor
  · intro z u
    rw [← hp z u]
    exact slot_occupied admitted D profiles screen z _
  · intro odd z u
    have h := slot_ordered admitted D profiles hJ screen z (includePacked D z u) odd
    rw [hp z u, show PhysicalPolygonRowClosure.read D z (includePacked D z u) = D.read z u from
      read_includePacked D z u] at h
    exact h.mono fun _ ha hd n => (ha hd n).mono fun _ hk j τ => (hk j τ).2

/-- For an installed read, the exact focus and coefficient comparisons
supply the literal placement witness. -/
theorem places_of_coefficientIdentity (G : Feed p P) (K : PolygonRead P)
    {v out : x.H.E} (hFocus : K.focus out = out)
    (hCoef : ∀ z, CoefficientIdentity G v z (K.view z out)) : places G K v out :=
  ⟨hFocus, hCoef⟩

end Packed

end QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients
