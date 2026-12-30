import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonBranchSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShellRepresentative

/-! Joint measurable residual representatives for the literal polygon read.
The original wave may use arbitrary choices on individual null sets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonJointWave

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson (WaveIndex waveMeasure)
open QG.Scalar.Binding.BindingSourceFubini (productFubini ae_productFubini_coe)
open QG.Scalar.Binding.MovingShellRepresentative
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead

private def sections {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) : QG.Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- The physical wave component as a continuous map to its scalar L² class. -/
def waveClass {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (i : WaveIndex) :
    H.E →L[ℂ] Lp ℂ 2 (waveMeasure i) :=
  ((sections F).coordinate i).mkContinuous 1 fun v => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h := (sections F).coordinate_sum v
    rw [← h.tsum_eq]
    exact h.summable.le_tsum i (fun _ _ => sq_nonneg _)

theorem waveClass_ae {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (i : WaveIndex) (v : H.E) :
    waveClass F i v =ᵐ[waveMeasure i] fun k => F.wave i.1 v k i.2 :=
  (sections F).coordinate_ae i v

private instance shellVolumeSeparable (n : ℕ) : IsSeparable (volume : Measure (Shell n)) :=
  isSeparable_of_sigmaFinite volume

section Joint

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {v : X → H.E}
  (hv : MemLp v 2 μ) (i : WaveIndex)

include hv

private theorem waveClass_memLp : MemLp (waveClass F i ∘ v) 2 μ :=
  (waveClass F i).comp_memLp' hv

/-- Uncurry the exact continuous wave-to-L² class of the residual section. -/
def jointClass : Lp ℂ 2 (μ.prod (waveMeasure i)) :=
  (productFubini μ (waveMeasure i)).symm ((waveClass_memLp F hv i).toLp (waveClass F i ∘ v))

theorem jointClass_sections :
    ∀ᵐ q ∂μ, (fun k => jointClass F hv i (q,k)) =ᵐ[waveMeasure i]
      fun k => F.wave i.1 (v q) k i.2 := by
  have h := ae_productFubini_coe (jointClass F hv i)
  have he : productFubini μ (waveMeasure i) (jointClass F hv i) =
      (waveClass_memLp F hv i).toLp (waveClass F i ∘ v) :=
    (productFubini μ (waveMeasure i)).apply_symm_apply _
  rw [he] at h
  filter_upwards [h, (waveClass_memLp F hv i).coeFn_toLp] with q hq hclass
  rw [hclass] at hq
  exact hq.symm.trans (waveClass_ae F i (v q))

/-- One measurable function on the product that reads the canonical
residual wave for almost every base and almost every momentum in that base. -/
theorem exists_measurable_jointWave :
    ∃ g : X × Shell i.1 → ℂ, Measurable g ∧
      ∀ᵐ q ∂μ, (fun k => g (q,k)) =ᵐ[waveMeasure i]
        fun k => F.wave i.1 (v q) k i.2 :=
  ⟨jointClass F hv i, (Lp.stronglyMeasurable _).measurable, jointClass_sections F hv i⟩

end Joint

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

/-- Use the existing linear shell representative of each original L² class. -/
def selectedWave (n : ℕ) (v : H.E) : Sector n :=
  fun k j => representative n (waveClass F ⟨n,j⟩ v) k

theorem selectedWave_eq (n : ℕ) (v : H.E) :
    selectedWave F n v =ᵐ[volume] F.wave n v :=
  by
    have h : ∀ᵐ k : Shell n ∂volume, ∀ j : Spins n,
        selectedWave F n v k j = F.wave n v k j :=
      ae_all_iff.mpr fun j => (representative_ae (waveClass F ⟨n,j⟩ v)).trans
        (waveClass_ae F ⟨n,j⟩ v)
    exact h.mono fun _ hj => funext hj

theorem selectedWave_joint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → H.E} (hv : MemLp v 2 μ) (n : ℕ) (j : Spins n) :
    (fun p : X × Shell n => selectedWave F n (v p.1) p.2 j)
      =ᵐ[μ.prod volume] jointClass F hv ⟨n,j⟩ := by
  have h := ae_productFubini_coe (jointClass F hv ⟨n,j⟩)
  have he : productFubini μ (waveMeasure ⟨n,j⟩) (jointClass F hv ⟨n,j⟩) =
      (waveClass_memLp F hv ⟨n,j⟩).toLp (waveClass F ⟨n,j⟩ ∘ v) :=
    (productFubini μ (waveMeasure ⟨n,j⟩)).apply_symm_apply _
  rw [he] at h
  apply representative_joint (Lp.aestronglyMeasurable _) (fun q => waveClass F ⟨n,j⟩ (v q))
  filter_upwards [h, (waveClass_memLp F hv ⟨n,j⟩).coeFn_toLp] with q hq hclass
  rwa [hclass] at hq

theorem selectedWave_aemeasurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → H.E} (hv : MemLp v 2 μ) (n : ℕ) (j : Spins n) :
    AEMeasurable (fun p : X × Shell n => selectedWave F n (v p.1) p.2 j) (μ.prod volume) :=
  (Lp.aestronglyMeasurable (jointClass F hv ⟨n,j⟩)).aemeasurable.congr
    (selectedWave_joint F hv n j).symm

private theorem selectedWave_valid (n : ℕ) (v : H.E) :
    SymmetricSector (selectedWave F n v) := by
  have h := selectedWave_eq F n v
  obtain ⟨hm, hp, hs⟩ := F.valid n v
  refine ⟨fun j => (hm j).ae_eq (h.mono fun _ hk => (congrFun hk j).symm), ?_, ?_⟩
  · intro π
    have hπ := (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae h
    filter_upwards [hπ,h,hp π] with k h₁ h₂ h₃ j
    rw [h₁,h₂,h₃]
  · filter_upwards [h,hs] with k h₁ h₂
    rw [h₁]
    exact h₂

/-- Change only the sector representatives, preserving the original Fock
operators and all of their measured wave identities. -/
def selectedFock : Fock H hbar where
  wave := selectedWave F
  valid := selectedWave_valid F
  inner v w := (F.inner v w).congr_fun fun n =>
    QG.Boson.sectorInner_congr (selectedWave_eq F n v) (selectedWave_eq F n w)
  full g hg hs := by
    obtain ⟨v,hv⟩ := F.full g hg hs
    exact ⟨v, fun n => (selectedWave_eq F n v).trans (hv n)⟩
  expVec := F.expVec
  exponential f hf n := (selectedWave_eq F n (F.expVec f)).trans (F.exponential f hf n)
  total := F.total
  D := F.D
  ordinary := F.ordinary
  charge := F.charge
  number := F.number
  energy := F.energy
  particles B hB n v := by
    filter_upwards [selectedWave_eq F n (F.charge.P B v), selectedWave_eq F n v,
      F.particles B hB n v] with k h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  count B hB n v := by
    filter_upwards [selectedWave_eq F n (F.number.P B v), selectedWave_eq F n v,
      F.count B hB n v] with k h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  totalEnergy := F.totalEnergy
  boost := F.boost
  helicity := F.helicity
  scaling := F.scaling
  scalingLaw := F.scalingLaw

variable {c : Constants}

private def selectedBoundary (D : BoundaryData c H) : BoundaryData c H where
  fock := selectedFock D.fock
  cut :=
    ⟨D.cut.cut, D.cut.basis, D.cut.frame, D.cut.joint, D.cut.commuting,
      D.cut.integral, D.cut.measurable, D.cut.W, D.cut.action⟩
  symmetry :=
    ⟨D.symmetry.sign, D.symmetry.mate, D.symmetry.onSign, D.symmetry.onMate,
      D.symmetry.involutive, D.symmetry.anti⟩

private def selectedPrescription (θ : Prescription c H) : Prescription c H :=
  { θ with boundary := selectedBoundary θ.boundary }

/-- The same realized Hilbert and physical operators with the selected
representatives of the original sector wave classes. -/
def selectedRealized (x : Realized c) : Realized c where
  C := x.C
  θ := selectedPrescription x.θ
  Q :=
    ⟨x.Q.cutoff, x.Q.reductions, x.Q.lists, x.Q.changes, x.Q.coefficients, x.Q.embed,
      x.Q.vacuum, x.Q.fields, x.Q.charges, x.Q.boosts, x.Q.action, x.Q.comparison,
      x.Q.injections, x.Q.readings, x.Q.selected, x.Q.operation, x.Q.implements⟩

theorem selectedRealized_wave (x : Realized c) (n : ℕ) (v : x.H.E) :
    (selectedRealized x).F.wave n v =ᵐ[volume] x.F.wave n v :=
  selectedWave_eq x.F n v

theorem selectedRealized_joint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (x : Realized c) {v : X → x.H.E} (hv : MemLp v 2 μ) (n : ℕ) (j : Spins n) :
    AEMeasurable (fun p : X × Shell n => (selectedRealized x).F.wave n (v p.1) p.2 j)
      (μ.prod volume) :=
  selectedWave_aemeasurable x.F hv n j

section RowCoefficient

open QG.Scalar.Microscopic.PhysicalPolygonEmbedding
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet)
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open private coordinates_restrict_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

private theorem continuous_rotate : Continuous (fun p : Mat3 × Space3 => rotate p.1 p.2) := by
  unfold rotate Matrix.mulVec dotProduct
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ => by fun_prop

private theorem continuous_cross : Continuous (fun p : Space3 × Space3 => cross p.1 p.2) := by
  unfold cross
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
  {shape : Shape41 → Order} (A : Chart s μ shape)

/-- A Borel pole on the stipulated shape patch suffices on either row domain. -/
theorem pole_aemeasurable_of_patch (odd : Bool) (j : Fin 16)
    (hp : Measurable (fun y : A.patch => A.pole y.1 j)) :
    AEMeasurable (fun a : Row => A.pole a.shape j) ((rows μ odd).restrict (A.domain odd)) := by
  obtain ⟨g, hg, he⟩ := (MeasurableEmbedding.subtype_coe A.openPatch.measurableSet)
    |>.exists_measurable_extend hp (fun _ => ⟨(0 : Space3)⟩)
  have hshape : Measurable Row.shape := by unfold Row.shape; fun_prop
  apply (hg.comp hshape).aemeasurable.congr
  filter_upwards [ae_restrict_mem (A.measurableDomain odd)] with a ha
  exact congrFun he ⟨a.shape, A.domainPatch odd a ha⟩

private theorem polarization_aemeasurable (odd : Bool) (j : Fin 16) (τ : Axis × Axis)
    (hPole : AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd))) :
    AEMeasurable (fun a => A.polarization a j τ) ((rows μ odd).restrict (A.domain odd)) := by
  have hk : Measurable (fun a => (A.momenta a).1 j) :=
    (measurable_pi_apply j).comp (A.measurable odd).2.2.fst
  have hp := continuous_rotate.measurable.comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk hPole)
  have hu := hp.sub (((hk.aemeasurable.inner hp).div (hk.aemeasurable.norm.pow_const 2)).smul
    hk.aemeasurable)
  have hu := hu.norm.inv.smul hu
  have hv := continuous_cross.measurable.comp_aemeasurable
    ((hk.aemeasurable.norm.inv.smul hk.aemeasurable).prodMk hu)
  have hEval (i : Axis) : Measurable (fun v : Space3 => v i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  exact ((((hEval τ.1).comp_aemeasurable hu).mul ((hEval τ.2).comp_aemeasurable hu)).sub
    (((hEval τ.1).comp_aemeasurable hv).mul ((hEval τ.2).comp_aemeasurable hv))).div_const _

/-- Measurable pole evaluations on the chart give measurable TT profiles. -/
theorem profile_aemeasurable (odd : Bool)
    (hPole : ∀ j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    (τ : Fin 16 → Axis × Axis) :
    AEMeasurable (fun a => A.profile odd a τ) ((rows μ odd).restrict (A.domain odd)) := by
  have hs : Measurable (fun a : Row => A.scalarWave a.scalar) :=
    (A.scalarProfile.1 0).continuous.measurable.comp
      (by unfold Row.scalar; fun_prop)
  unfold Chart.profile
  apply (Finset.aemeasurable_fun_prod _ fun j _ =>
    polarization_aemeasurable A odd j (τ j) (hPole j)).mul
  cases odd
  · exact aemeasurable_const
  · exact hs.aemeasurable

/-- For each fixed row the coefficients agree almost everywhere in the
residual momenta, even for arbitrary original Fock wave representatives. -/
theorem polygonCoefficient_sections (x : Realized c) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : PhysicalPolygonRead.Base → x.H.E) (odd : Bool) (n : ℕ) (a : Row) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      polygonCoefficient A c odd n (x := selectedRealized x) z v σ (a,k) =
        polygonCoefficient A c odd n (x := x) z v σ (a,k) := by
  filter_upwards [selectedRealized_wave x n (v (coordinatesOnly a))] with k hk σ
  simp only [polygonCoefficient, hk]

variable [SFinite μ]

set_option maxHeartbeats 800000 in
/-- The selected wave supplies joint row-coefficient measurability after
pullback along the restricted coordinate projection. -/
theorem polygonCoefficient_aemeasurable (x : Realized c) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    {v : PhysicalPolygonRead.Base → x.H.E} (hv : MemLp v 2 (polygonMeasure μ)) (odd : Bool)
    (hPole : ∀ j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    (hSet : MeasurableSet (branchSet A z odd))
    (n : ℕ) (σ : Spins (16 + scalarCount odd + n)) :
    AEMeasurable (polygonCoefficient A c odd n (x := selectedRealized x) z v σ)
      (rowProduct A odd n) := by
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let : SFinite ((rows μ odd).restrict (A.domain odd)) := by
    unfold rows
    infer_instance
  have hProj := coordinates_restrict_qmp A odd
  have hprod : Measure.QuasiMeasurePreserving (Prod.map coordinatesOnly (id : Shell n → Shell n))
      (rowProduct A odd n) ((polygonMeasure μ).prod volume) :=
    QuasiMeasurePreserving.prodMap hProj (MeasurePreserving.id volume).quasiMeasurePreserving
  have hm (j : (Fin 16 → Axis × Axis) × Spins n) :
      AEMeasurable (fun p : Row × Shell n => (A.profile odd p.1 j.1 : ℂ) *
        (selectedRealized x).F.wave n (v (coordinatesOnly p.1)) p.2 j.2) (rowProduct A odd n) := by
      have hProfile : AEMeasurable (fun p : Row × Shell n => (A.profile odd p.1 j.1 : ℂ))
          (rowProduct A odd n) :=
        (Complex.continuous_ofReal.measurable.comp_aemeasurable
          (profile_aemeasurable A odd hPole j.1)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have hWave : AEMeasurable
          (fun p : Row × Shell n => (selectedRealized x).F.wave n (v (coordinatesOnly p.1)) p.2 j.2)
          (rowProduct A odd n) := by
        have h := (selectedRealized_joint x hv n j.2).comp_quasiMeasurePreserving hprod
        exact h
      exact hProfile.mul hWave
  let E : Set (Row × Shell n) := (coordinatesOnly ∘ Prod.fst) ⁻¹' branchSet A z odd
  have hE : MeasurableSet E := hSet.preimage (hProj.measurable.comp measurable_fst)
  let f : Row × Shell n → ℂ := fun p =>
    ∑ j : (Fin 16 → Axis × Axis) × Spins n,
      if insertSpins odd j.1 j.2 = σ then
        (A.profile odd p.1 j.1 : ℂ) *
          (selectedRealized x).F.wave n (v (coordinatesOnly p.1)) p.2 j.2
      else 0
  have hf : AEMeasurable f (rowProduct A odd n) := by
    apply Finset.aemeasurable_fun_sum
    intro j _
    by_cases hj : insertSpins odd j.1 j.2 = σ
    · simpa only [hj, ite_true] using hm j
    · simpa only [hj, ite_false] using
        (aemeasurable_const : AEMeasurable (fun _ : Row × Shell n => (0 : ℂ)) (rowProduct A odd n))
  apply (hf.indicator hE).congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n)))).ae
    (ae_restrict_mem (A.measurableDomain odd))] with p hp
  have hOdd := (A.regular odd p.1 hp).2.2.2.1
  simp [E, f, branchSet, coordinatesOnly, hOdd, polygonCoefficient, Set.indicator_apply]

end RowCoefficient

section PackedRead

open QG.Scalar.Microscopic.PhysicalPolygonEmbedding
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (total)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm
open QG.Scalar.Microscopic.PhysicalPolygonLinearity (total_add total_smul)
open QG.Scalar.Microscopic.PhysicalPolygonReadColumn (readSection)
open QG.Scalar.Microscopic.PhysicalPolygonBranchSupport (branch_separation)
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open private readSection_add readSection_smul from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReadColumn

variable {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)
  (z : QG.ScalarModel.BH.IdleLaw.Slot)
  (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
  (hOrdered : ∀ odd n (u : (D.space z).E), OrderedCarrier (admitted odd n)
    (fun q σ => orderedRaw P.polygonChart c odd n
      (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z (readSection (x := x) (P := P) D z u) σ) q))
  (hTag : ∀ odd n p σ, admitted odd n p σ →
    (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
  (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hSource : ∀ u : (D.space z).E, ∀ᵐ q ∂polygonMeasure P.frame.μ, readSection (x := x) (P := P) D z u q ≠ 0 →
    P.polygonChart.armAt q.2.2.2 = arm z ∧ P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd))

/-- Install the packed slot's original reader in its original Hilbert
space using the selected jointly a.e. measurable residual waves. -/
def putFromSelectedRead : (D.space z).E →ₗᵢ[ℂ] x.H.E := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hRows odd n u σ := polygonCoefficient_aemeasurable P.polygonChart x z
    (Lp.memLp (D.read z u)) odd (hPole odd) (hSet odd) n σ
  refine putOfResidual P.polygonChart (selectedRealized x) z (readSection (x := x) (P := P) D z) admitted hOrdered hJ hRows
    (branch_separation P.polygonChart (selectedRealized x) z (readSection (x := x) (P := P) D z) (r s.1) admitted hOrdered hTag)
    (fun u => selectedRealized_joint x (Lp.memLp (D.read z u))) hSource hSet
    (fun u => Lp.memLp (D.read z u)) ?_ ?_ ?_
  · intro u
    change (∫ q, ‖D.read z u q‖ ^ 2 ∂polygonMeasure P.frame.μ) = ‖u‖ ^ 2
    rw [← coefficient_norm_sq (D.read z u), LinearIsometry.norm_map]
  · intro N u v
    exact total_add P.polygonChart (selectedRealized x) z (readSection (x := x) (P := P) D z) hRows hJ (readSection_add D z u v) N
  · intro N a u
    exact total_smul P.polygonChart (selectedRealized x) z (readSection (x := x) (P := P) D z) hRows hJ (readSection_smul D z a u) N

/-- Read the installed wave in the original Fock realization. The
residual coefficients on the right use the selected representatives. -/
theorem putFromSelectedRead_wave (N : ℕ) (u : (D.space z).E) :
    x.F.wave N (putFromSelectedRead D z admitted hOrdered hTag hJ hPole hSource hSet u)
      =ᵐ[volume] total P.polygonChart (selectedRealized x) z (readSection (x := x) (P := P) D z) N u := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  refine (selectedRealized_wave x N _).symm.trans ?_
  unfold putFromSelectedRead
  apply putOfResidual_wave

end PackedRead

end QG.Scalar.Microscopic.PhysicalPolygonJointWave
