import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure

/-! The physical Gram of two slots is their Gram in the original coefficient space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonSlotGram

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding
open QG.Scalar.Microscopic.PhysicalPolygonJointWave
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (branch total rowMass)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet packed_rowMass_hasSum)
open QG.Scalar.Microscopic.PhysicalPolygonBranchSupport (branch_separation)
open QG.Scalar.Microscopic.PhysicalPolygonLinearity (total_add total_smul)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (rowClosure rowHilbert rowMaskCLM)
open QG.Scalar.Scattering (fock_sector_diagonal_hasSum sectorInner_diag_nonneg)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

open private fockSections mass_add_disjoint shiftedSectors_summable shiftedSectors_tsum
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private generators rowSpan from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure
open private rawBranch rawBranch_add rawBranch_smul coordinates_restrict_qmp symmetricCarrier_congr
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)

section ResidualGram

variable (z z' : Slot)

private abbrev coeffRead (z : Slot) := PhysicalPolygonRowClosure.read D z

/-- Orthogonality of all actual masked generators passes to both closed
coefficient spaces. -/
theorem rowClosure_inner_eq_zero
    (h : ∀ (S T : Set Four) (hS : MeasurableSet S) (hT : MeasurableSet T)
      (u : (D.space z).E) (v : (D.space z').E),
      ⟪rowMaskCLM hS (D.read z u), rowMaskCLM hT (D.read z' v)⟫_ℂ = 0)
    (u : (rowHilbert D z).E) (v : (rowHilbert D z').E) :
    ⟪coeffRead D z u, coeffRead D z' v⟫_ℂ = 0 := by
  have hspan : rowSpan D z' ≤ (rowSpan D z)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, hT, v, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    have hleft : rowSpan D z ≤ (ℂ ∙ rowMaskCLM hT (D.read z' v))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨S, hS, u, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h S T hS hT u v)
    exact fun a ha => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hleft ha)
  have hclosed : rowClosure D z' ≤ (rowClosure D z)ᗮ := by
    change (rowSpan D z').topologicalClosure ≤ (rowSpan D z).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    exact Submodule.topologicalClosure_minimal _ hspan (rowSpan D z).isClosed_orthogonal
  exact Submodule.inner_right_of_mem_orthogonal u.2 (hclosed v.2)

end ResidualGram

section Chart

variable {μ : Measure Mat3} {shape : Shape41 → Order} (A : Chart s μ shape)

/-- Identify the two chosen arm labels for the purpose of computing the
Gram. The chart coordinates, inverse, density and profiles are intact. -/
private abbrev mergeArms (z z' : Slot) : Chart s μ shape :=
  { A with
    armAt := fun y => if A.armAt y = arm z' then arm z else A.armAt y
    reflected := fun odd a ha => by
      obtain ⟨hd, hs, hm⟩ := A.reflected odd a ha
      exact ⟨hd, hs, by rw [hm]⟩ }

private theorem mergeArms_arm (z z' : Slot) (y : Shape41) :
    (mergeArms A z z').armAt y = arm z ↔ A.armAt y = arm z ∨ A.armAt y = arm z' := by
  change ((if A.armAt y = arm z' then arm z else A.armAt y) = arm z) ↔ _
  by_cases h : A.armAt y = arm z' <;> simp [h]

private theorem mergeArms_branchSet (z z' : Slot) (odd : Bool)
    (h : MeasurableSet (branchSet A z odd)) (h' : MeasurableSet (branchSet A z' odd)) :
    MeasurableSet (branchSet (mergeArms A z z') z odd) := by
  convert h.union h' using 1
  ext q
  change ((mergeArms A z z').armAt q.2.2.2 = arm z ∧ A.oddShape q.2.2.2 = odd) ↔
    (A.armAt q.2.2.2 = arm z ∧ A.oddShape q.2.2.2 = odd) ∨
    (A.armAt q.2.2.2 = arm z' ∧ A.oddShape q.2.2.2 = odd)
  rw [mergeArms_arm, or_and_right]

private theorem selectedWave_zero (n : ℕ) (k : Shell n) (j : Spins n) :
    (selectedRealized x).F.wave n (0 : x.H.E) k j = 0 := by
  change QG.Scalar.Binding.MovingShellRepresentative.representative n (waveClass x.F ⟨n,j⟩ 0) k = 0
  rw [map_zero, map_zero]
  rfl

variable [SFinite μ]

private theorem mergedCoefficient (z z' a : Slot) (ha : arm a = arm z ∨ arm a = arm z')
    (v : PhysicalPolygonRead.Base → x.H.E)
    (hSource : ∀ᵐ q ∂polygonMeasure μ, v q ≠ 0 → A.armAt q.2.2.2 = arm a)
    (odd : Bool) (n : ℕ) (σ : Spins (16 + scalarCount odd + n)) :
    polygonCoefficient (mergeArms A z z') c odd n (x := selectedRealized x) z v σ
      =ᵐ[rowProduct A odd n] polygonCoefficient A c odd n (x := selectedRealized x) a v σ := by
  have hb := (coordinates_restrict_qmp A odd).ae hSource
  have hp := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n)))).ae hb
  filter_upwards [hp] with p hp
  change (v (coordinatesOnly p.1) ≠ 0 → A.armAt p.1.shape = arm a) at hp
  by_cases hzero : v (coordinatesOnly p.1) = 0
  · simp only [polygonCoefficient, hzero, selectedWave_zero, mul_zero, ite_self,
      Finset.sum_const_zero]
  · have hArm := hp hzero
    have hMerge := (mergeArms_arm A z z' p.1.shape).2 (ha.imp (hArm.trans ·) (hArm.trans ·))
    simp only [polygonCoefficient]
    rw [ite_eq_left hMerge, ite_eq_left hArm]
    rfl

private theorem orderedCarrier_ae {d n : ℕ} {U : Shell (d+n) → Spins (d+n) → Prop}
    {u v : Sector (d+n)} (hu : OrderedCarrier U u) (h : u =ᵐ[volume] v) :
    OrderedCarrier U v := by
  refine ⟨⟨fun σ => (hu.ordered.1 σ).ae_eq (h.mono fun _ hp => congrFun hp σ), ?_⟩,
    ?_, hu.uniquePlacement, ?_⟩
  · filter_upwards [hu.ordered.2, h] with p hp he
    rw [← he]
    exact hp
  · filter_upwards [hu.support, h] with p hp he
    rwa [← he]
  · intro ρ
    filter_upwards [hu.residualPermute ρ, h, (QG.Boson.shell_perm_preserving _).quasiMeasurePreserving.ae h]
      with p hp hbase hperm σ
    rw [← hbase, ← hperm]
    exact hp σ

private theorem orderedCarrier_add {d n : ℕ} {U : Shell (d+n) → Spins (d+n) → Prop}
    {u v : Sector (d+n)} (hu : OrderedCarrier U u) (hv : OrderedCarrier U v) :
    OrderedCarrier U (u + v) := by
  refine ⟨⟨fun σ => (hu.ordered.1 σ).add (hv.ordered.1 σ), ?_⟩, ?_, hu.uniquePlacement, ?_⟩
  · filter_upwards [hu.ordered.2, hv.ordered.2] with p hp hq σ j
    exact QG.Boson.screen_add (hp σ j) (hq σ j)
  · filter_upwards [hu.support, hv.support] with p hp hq σ h
    by_cases hz : u p σ = 0
    · exact hq σ (by simpa only [Pi.add_apply, hz, zero_add] using h)
    · exact hp σ hz
  · intro ρ
    filter_upwards [hu.residualPermute ρ, hv.residualPermute ρ] with p hp hq σ
    exact congrArg₂ (· + ·) (hp σ) (hq σ)

private theorem orderedCarrier_smul {d n : ℕ} {U : Shell (d+n) → Spins (d+n) → Prop}
    {u : Sector (d+n)} (hu : OrderedCarrier U u) (a : ℂ) :
    OrderedCarrier U (a • u) := by
  refine ⟨⟨fun σ => (hu.ordered.1 σ).const_smul a, ?_⟩, ?_, hu.uniquePlacement, ?_⟩
  · filter_upwards [hu.ordered.2] with p hp σ j
    exact QG.Boson.screen_smul a (hp σ j)
  · filter_upwards [hu.support] with p hp σ h
    exact hp σ (fun hz => h (by simp [hz]))
  · intro ρ
    filter_upwards [hu.residualPermute ρ] with p hp σ
    exact congrArg (a • ·) (hp σ)

omit [SFinite μ] in
private theorem rawBranch_congr (c : Constants) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    {g₁ g₂ : Spins (16 + scalarCount odd + n) → Row × Shell n → ℂ}
    (h : ∀ σ, g₁ σ =ᵐ[rowProduct A odd n] g₂ σ) :
    (fun q σ => orderedRaw A c odd n (g₁ σ) q) =ᵐ[volume]
      fun q σ => orderedRaw A c odd n (g₂ σ) q := by
  have hp := (orderedRow_preserving A c odd n hJ).quasiMeasurePreserving
  have hg := hp.ae ((withDensity_absolutelyContinuous _ _).ae_le (ae_all_iff.mpr h))
  have hfull := (ae_restrict_iff' (orderedImage_measurable A c odd n)).mp hg
  filter_upwards [hfull] with q hq
  funext σ
  by_cases hm : q ∈ orderedImage A c odd n
  · simp only [orderedRaw, hm, ↓reduceIte, hq hm σ]
  · simp [orderedRaw, hm]


private theorem shifted_congr {d : ℕ} {u v : ∀ n, Sector (d+n)}
    (h : ∀ n, u n =ᵐ[volume] v n) (N : ℕ) :
    shiftedSectors u N =ᵐ[volume] shiftedSectors v N := by
  by_cases hN : d ≤ N
  · simp only [shiftedSectors, hN, dite_eq_left]
    have hcast (m n : ℕ) (e : m = n) (p q : Sector m) (hp : p =ᵐ[volume] q) :
        cast (congrArg Sector e) p =ᵐ[volume] cast (congrArg Sector e) q := by
      cases e
      exact hp
    exact hcast _ _ (Nat.add_sub_of_le hN) _ _ (h _)
  · simp [shiftedSectors, hN]

private theorem norm_sq_of_total {K : Hilbert} (z : Slot)
    (V : K.E → PhysicalPolygonRead.Base → (selectedRealized x).H.E)
    (u : K.E) (y : x.H.E)
    (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
    (hOrdered : ∀ odd n, OrderedCarrier (admitted odd n)
      (rawBranch A (selectedRealized x) z V odd n u))
    (hTag : ∀ odd n p σ, admitted odd n p σ → (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hRows : ∀ odd n σ, AEMeasurable
      (polygonCoefficient A c odd n (x := selectedRealized x) z (V u) σ) (rowProduct A odd n))
    (hSource : ∀ᵐ q ∂polygonMeasure μ, V u q ≠ 0 →
      A.armAt q.2.2.2 = arm z ∧ A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hSet : ∀ odd, MeasurableSet (branchSet A z odd))
    (hLp : MemLp (V u) 2 (polygonMeasure μ)) (hNorm : ∫ q, ‖V u q‖ ^ 2 ∂polygonMeasure μ = ‖u‖ ^ 2)
    (hWave : ∀ N, x.F.wave N y =ᵐ[volume] total A (selectedRealized x) z V N u) :
    ‖y‖ ^ 2 = ‖u‖ ^ 2 := by
  have hMass := packed_rowMass_hasSum A (selectedRealized x) z (V u)
    (selectedRealized_joint x hLp) hSource hSet hRows V u rfl hLp hNorm
  let e := branch A (selectedRealized x) z V false u
  let o := branch A (selectedRealized x) z V true u
  have hm odd n :
      (sectorInner (branch A (selectedRealized x) z V odd u n)
        (branch A (selectedRealized x) z V odd u n)).re =
      rowMass A (selectedRealized x) z V odd n u :=
    polygonSector_mass A c odd n (hOrdered odd n) (hJ odd) (hRows odd n)
  have hme n := sectorInner_diag_nonneg (e n)
  have hmo n := sectorInner_diag_nonneg (o n)
  have hsum : HasSum (fun n => (sectorInner (e n) (e n)).re + (sectorInner (o n) (o n)).re)
      (‖u‖ ^ 2) := hMass.congr_fun fun n => congrArg₂ (· + ·) (hm false n) (hm true n)
  have he := hsum.summable.of_nonneg_of_le hme (fun n => le_add_of_nonneg_right (hmo n))
  have ho := hsum.summable.of_nonneg_of_le hmo (fun n => le_add_of_nonneg_left (hme n))
  have hApart := branch_separation A (selectedRealized x) z (fun (_ : K.E) => V u) (r s.1)
    admitted (fun odd n _ => hOrdered odd n) hTag u
  have hs N := mass_add_disjoint
    (shiftedSectors_valid (fun n => symmetricCarrier_valid (hOrdered false n)) N)
    (shiftedSectors_valid (fun n => symmetricCarrier_valid (hOrdered true n)) N) (hApart N)
  have hd N : (sectorInner (x.F.wave N y) (x.F.wave N y)).re =
      (sectorInner (shiftedSectors e N) (shiftedSectors e N)).re +
      (sectorInner (shiftedSectors o N) (shiftedSectors o N)).re :=
    (congrArg Complex.re (QG.Boson.sectorInner_congr (hWave N) (hWave N))).trans (hs N)
  calc
    ‖y‖ ^ 2 = ∑' N, (sectorInner (x.F.wave N y) (x.F.wave N y)).re :=
      (fock_sector_diagonal_hasSum x.F y).tsum_eq.symm
    _ = ‖u‖ ^ 2 := by
      rw [tsum_congr hd, (shiftedSectors_summable he).tsum_add (shiftedSectors_summable ho),
        shiftedSectors_tsum he, shiftedSectors_tsum ho, ← he.tsum_add ho, hsum.tsum_eq]

end Chart


section Profiles

variable (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)

/-- A column on the actual closed row space with the literal Fock wave
and the ordered support for this chart. -/
structure SlotProfile (z : Slot) where
  put : (rowHilbert D z).E →ₗᵢ[ℂ] x.H.E
  wave : ∀ N u, x.F.wave N (put u) =ᵐ[volume]
    total P.polygonChart (selectedRealized x) z (fun u => ⇑(coeffRead D z u)) N u
  ordered : ∀ odd n (u : (rowHilbert D z).E), OrderedCarrier (admitted odd n)
    (rawBranch P.polygonChart (selectedRealized x) z (fun u => ⇑(coeffRead D z u)) odd n u)
  source : ∀ (u : (rowHilbert D z).E), ∀ᵐ q ∂polygonMeasure P.frame.μ, coeffRead D z u q ≠ 0 →
    P.polygonChart.armAt q.2.2.2 = arm z ∧ P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2
  branchMeasurable : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd)

open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (putClosure putClosure_wave residualSection)

variable
  (hTag : ∀ odd n p σ, admitted odd n p σ → (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
  (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))

/-- The checked row-closure insertion is a slot profile under precisely
its existing chart, source, and ordered-carrier assumptions. -/
def slotProfile (z : Slot)
    (hOrdered : ∀ odd n (u : (rowHilbert D z).E), OrderedCarrier (admitted odd n)
      (rawBranch P.polygonChart (selectedRealized x) z (fun u => ⇑(coeffRead D z u)) odd n u))
    (hSource : ∀ (u : (rowHilbert D z).E), ∀ᵐ q ∂polygonMeasure P.frame.μ, coeffRead D z u q ≠ 0 →
      P.polygonChart.armAt q.2.2.2 = arm z ∧ P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd)) :
    SlotProfile D admitted z where
  put := putClosure D z admitted hOrdered hTag hJ hPole hSource hSet
  wave := putClosure_wave D z admitted hOrdered hTag hJ hPole hSource hSet
  ordered := hOrdered
  source := hSource
  branchMeasurable := hSet

private abbrev coefficientHilbert : Hilbert := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SigmaFinite (polygonMeasure P.frame.μ) := by unfold polygonMeasure; infer_instance
  let : MeasurableSpace.CountablyGenerated Mat3 := by
    change MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ)
    infer_instance
  let : IsSeparable (polygonMeasure P.frame.μ) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Coefficients P) := Lp.SecondCountableTopology (E := x.H.E)
  exact ⟨Coefficients P⟩

private abbrev V (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    (coefficientHilbert (P := P)).E → PhysicalPolygonRead.Base → (selectedRealized x).H.E :=
  fun u => ⇑u

/-- The ordered coefficients and physical sectors of one placed column. -/
structure ColumnData (z : Slot) (U : Coefficients P) (u : x.H.E) : Prop where
  wave : ∀ N, x.F.wave N u =ᵐ[volume] total P.polygonChart (selectedRealized x) z (V P) N U
  ordered : ∀ odd n, OrderedCarrier (admitted odd n)
    (rawBranch P.polygonChart (selectedRealized x) z (V P) odd n U)
  source : ∀ᵐ q ∂polygonMeasure P.frame.μ, U q ≠ 0 →
    P.polygonChart.armAt q.2.2.2 = arm z ∧ P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2
  branchMeasurable : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd)
  norm : ‖u‖ = ‖U‖

set_option maxHeartbeats 800000 in
include hJ in
private theorem column_merge {z z' a : Slot} (ha : arm a = arm z ∨ arm a = arm z')
    {U : Coefficients P} {u : x.H.E} (A : ColumnData admitted a U u) :
    (∀ odd n, OrderedCarrier (admitted odd n)
      (rawBranch (mergeArms P.polygonChart z z') (selectedRealized x) z (V P) odd n U)) ∧
    (∀ N, x.F.wave N u =ᵐ[volume]
      total (mergeArms P.polygonChart z z') (selectedRealized x) z (V P) N U) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hraw odd n : rawBranch (mergeArms P.polygonChart z z') (selectedRealized x) z (V P) odd n
        U =ᵐ[volume]
      rawBranch P.polygonChart (selectedRealized x) a (V P) odd n U := by
    have h := rawBranch_congr P.polygonChart c odd n (hJ odd)
      (mergedCoefficient (x := x) P.polygonChart z z' a ha (V P U)
        (A.source.mono fun _ h hn => (h hn).1) odd n)
    exact h
  refine ⟨fun odd n => orderedCarrier_ae (A.ordered odd n) (hraw odd n).symm, ?_⟩
  intro N
  exact (A.wave N).trans
    ((shifted_congr (fun n => (symmetricCarrier_congr (hraw false n)).symm) N).add
     (shifted_congr (fun n => (symmetricCarrier_congr (hraw true n)).symm) N))


set_option maxHeartbeats 1600000 in
include hTag hJ hPole in
private theorem column_norm_combo {z z' : Slot} {p q : Coefficients P} {u v : x.H.E}
    (L : ColumnData admitted z p u) (R : ColumnData admitted z' q v)
    (b : ℂ) : ‖u + b • v‖ ^ 2 = ‖p + b • q‖ ^ 2 := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let A := mergeArms P.polygonChart z z'
  obtain ⟨hLeft, hWaveLeft⟩ := column_merge admitted hJ (z := z) (z' := z') (Or.inl rfl) L
  obtain ⟨hRight, hWaveRight⟩ := column_merge admitted hJ (z := z) (z' := z') (Or.inr rfl) R
  have hSet odd := mergeArms_branchSet P.polygonChart z z' odd (L.branchMeasurable odd) (R.branchMeasurable odd)
  have hRows odd n k σ : AEMeasurable
      (polygonCoefficient A c odd n (x := selectedRealized x) z (V P k) σ) (rowProduct A odd n) :=
    polygonCoefficient_aemeasurable A x z (Lp.memLp k) odd (hPole odd) (hSet odd) n σ
  have hAdd := Lp.coeFn_add p (b • q)
  have hSmul := Lp.coeFn_smul b q
  have hSource : ∀ᵐ y ∂polygonMeasure P.frame.μ, V P (p + b • q) y ≠ 0 →
      A.armAt y.2.2.2 = arm z ∧ A.hasScalarFiber y.1 y.2.1 y.2.2.1 y.2.2.2 := by
    filter_upwards [L.source, R.source, hAdd, hSmul] with y hL hR hy hz hne
    change p y ≠ 0 → _ at hL
    change q y ≠ 0 → _ at hR
    have hcomb : p y + b • q y ≠ 0 := by
      change (p + b • q) y ≠ 0 at hne
      rw [hy, Pi.add_apply, hz, Pi.smul_apply] at hne
      exact hne
    by_cases h0 : p y = 0
    · have hq : q y ≠ 0 := fun he => hcomb (by simp [h0, he])
      exact ⟨(mergeArms_arm P.polygonChart z z' y.2.2.2).mpr (Or.inr (hR hq).1), (hR hq).2⟩
    · exact ⟨(mergeArms_arm P.polygonChart z z' y.2.2.2).mpr (Or.inl (hL h0).1), (hL h0).2⟩
  have hOrdered odd n : OrderedCarrier (admitted odd n)
      (rawBranch A (selectedRealized x) z (V P) odd n (p + b • q)) := by
    have ha := rawBranch_add A (selectedRealized x) z (V P) hRows hJ odd n p (b • q) hAdd
    have hs := rawBranch_smul A (selectedRealized x) z (V P) hRows hJ odd n b q hSmul
    exact orderedCarrier_ae (orderedCarrier_add (hLeft odd n) (orderedCarrier_smul (hRight odd n) b))
      (ha.trans (EventuallyEq.rfl.add hs)).symm
  have hWave N : x.F.wave N (u + b • v) =ᵐ[volume]
      total A (selectedRealized x) z (V P) N (p + b • q) := by
    have ha := total_add A (selectedRealized x) z (V P) hRows hJ hAdd N
    have hs := total_smul A (selectedRealized x) z (V P) hRows hJ hSmul N
    exact ((fockSections x).wave_add N _ _).trans
      ((hWaveLeft N).add (((fockSections x).wave_smul N b _).trans ((hWaveRight N).const_smul b))) |>.trans
      (ha.trans (EventuallyEq.rfl.add hs)).symm
  exact norm_sq_of_total A z (V P) (p + b • q) _ admitted hOrdered hTag hJ
    (fun odd n σ => hRows odd n (p + b • q) σ) hSource hSet (Lp.memLp _)
    (coefficient_norm_sq (p + b • q)).symm hWave

include hTag hJ hPole in
/-- The physical inner product of two placed columns is their original
coefficient inner product, including when the arms agree. -/
theorem column_inner {z z' : Slot} {p q : Coefficients P} {u v : x.H.E}
    (L : ColumnData admitted z p u) (R : ColumnData admitted z' q v) :
    ⟪u,v⟫_ℂ = ⟪p,q⟫_ℂ := by
  have hL := L.norm
  have hR := R.norm
  apply Complex.ext
  · have h := column_norm_combo admitted hTag hJ hPole L R 1
    simp only [one_smul, norm_add_sq (𝕜 := ℂ), hL, hR] at h
    change _ + 2 * (⟪u,v⟫_ℂ).re + _ =
      _ + 2 * (⟪p,q⟫_ℂ).re + _ at h
    linarith only [h]
  · have h := column_norm_combo admitted hTag hJ hPole L R Complex.I
    simp only [norm_add_sq (𝕜 := ℂ), hL, hR, inner_smul_right, norm_smul, Complex.norm_I,
      one_mul] at h
    change _ + 2 * (Complex.I * ⟪u,v⟫_ℂ).re + _ =
      _ + 2 * (Complex.I * ⟪p,q⟫_ℂ).re + _ at h
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
    linarith

private theorem SlotProfile.columnData (z : Slot) (L : SlotProfile D admitted z)
    (u : (rowHilbert D z).E) : ColumnData admitted z (coeffRead D z u) (L.put u) :=
  ⟨fun N => L.wave N u, fun odd n => L.ordered odd n u, L.source u, L.branchMeasurable,
    (L.put.norm_map u).trans ((coeffRead D z).norm_map u).symm⟩

include hTag hJ hPole in
/-- The physical inner product of two enlarged columns is the original
coefficient inner product. The slots can have the same or different arms. -/
theorem slot_inner (z z' : Slot) (L : SlotProfile D admitted z) (R : SlotProfile D admitted z')
    (u : (rowHilbert D z).E) (v : (rowHilbert D z').E) :
    ⟪L.put u, R.put v⟫_ℂ = ⟪coeffRead D z u, coeffRead D z' v⟫_ℂ :=
  column_inner admitted hTag hJ hPole (L.columnData D admitted z u) (R.columnData D admitted z' v)

include hTag hJ hPole in
/-- Distinct arms have disjoint coefficient support, hence orthogonal
physical columns. -/
theorem slot_inner_eq_zero_of_arm_ne (z z' : Slot) (hz : arm z ≠ arm z')
    (L : SlotProfile D admitted z) (R : SlotProfile D admitted z')
    (u : (rowHilbert D z).E) (v : (rowHilbert D z').E) :
    ⟪L.put u, R.put v⟫_ℂ = 0 := by
  rw [slot_inner D admitted hTag hJ hPole z z' L R u v, MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [L.source u, R.source v] with p hp hq
  by_cases h : coeffRead D z u p = 0
  · simp [h]
  · have h' : coeffRead D z' v p = 0 := by
      by_contra hn
      exact hz ((hp h).1.symm.trans (hq hn).1)
    simp [h']

include hTag hJ hPole in
/-- For any pair of slots, the masked residual Gram suffices for
orthogonality of the enlarged physical columns. -/
theorem slot_inner_eq_zero_of_masked (z z' : Slot)
    (L : SlotProfile D admitted z) (R : SlotProfile D admitted z')
    (h : ∀ (S T : Set Four) (hS : MeasurableSet S) (hT : MeasurableSet T)
      (u : (D.space z).E) (v : (D.space z').E),
      ⟪rowMaskCLM hS (D.read z u), rowMaskCLM hT (D.read z' v)⟫_ℂ = 0)
    (u : (rowHilbert D z).E) (v : (rowHilbert D z').E) :
    ⟪L.put u, R.put v⟫_ℂ = 0 :=
  (slot_inner D admitted hTag hJ hPole z z' L R u v).trans
    (rowClosure_inner_eq_zero D z z' h u v)

end Profiles

end QG.Scalar.Microscopic.PhysicalPolygonSlotGram
