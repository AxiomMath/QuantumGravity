import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonJointWave

/-! Close the actual packed coefficient read under measurable charge row cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonRowClosure

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae productFubini productFubini_indicator)

section Mask

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : Set X}

/-- Multiplication by a measurable indicator on the original (L^2) space. -/
def mask (hS : MeasurableSet S) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := indicatorL2 hS
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [indicatorL2_ae hS (u + v), Lp.coeFn_add u v,
          Lp.coeFn_add (indicatorL2 hS u) (indicatorL2 hS v),
          indicatorL2_ae hS u, indicatorL2_ae hS v] with q h hsum hmask hu hv
        rw [h, hmask, Pi.add_apply, hu, hv]
        by_cases hq : q ∈ S
        · simp only [indicator_of_mem hq]
          exact hsum
        · simp [hq]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [indicatorL2_ae hS (a • u), Lp.coeFn_smul a u,
          Lp.coeFn_smul a (indicatorL2 hS u), indicatorL2_ae hS u] with q h hsmul hmask hu
        rw [h, RingHom.id_apply, hmask, Pi.smul_apply, hu]
        by_cases hq : q ∈ S
        · simp only [indicator_of_mem hq]
          exact hsmul
        · simp [hq] }
    1 fun u => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [indicatorL2_ae hS u] with q hq
      change ‖indicatorL2 hS u q‖ ≤ ‖u q‖
      rw [hq]
      by_cases hq : q ∈ S <;> simp [hq]

theorem mask_ae (hS : MeasurableSet S) (v : Lp E 2 μ) :
    mask hS v =ᵐ[μ] S.indicator v :=
  indicatorL2_ae hS v

theorem mask_univ (v : Lp E 2 μ) : mask MeasurableSet.univ v = v :=
  Lp.ext ((mask_ae MeasurableSet.univ v).trans (by simp))

theorem mask_mask (hS : MeasurableSet S) (hT : MeasurableSet T) (v : Lp E 2 μ) :
    mask hS (mask hT v) = mask (hS.inter hT) v := by
  apply Lp.ext
  filter_upwards [mask_ae hS (mask hT v), mask_ae hT v, mask_ae (hS.inter hT) v]
    with q h₁ h₂ h₃
  rw [h₁, h₃]
  by_cases hs : q ∈ S <;> by_cases ht : q ∈ T <;> simp [hs, ht, h₂]

theorem mask_eq_zero_iff (hS : MeasurableSet S) (v : Lp E 2 μ) :
    mask hS v = 0 ↔ ∀ᵐ q ∂μ, q ∈ S → v q = 0 := by
  constructor
  · intro h
    filter_upwards [mask_ae hS v, Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with q h₁ h₀ hq
    rw [Set.indicator_of_mem hq, h] at h₁
    exact h₁.symm.trans h₀
  · intro h
    apply Lp.ext
    filter_upwards [mask_ae hS v, Lp.coeFn_zero (E := E) (p := 2) (μ := μ), h]
      with q hm hz hq
    rw [hm, hz]
    by_cases hs : q ∈ S <;> simp [hs, hq]


private theorem mask_comm (hS : MeasurableSet S) (hT : MeasurableSet T) (v : Lp E 2 μ) :
    mask hS (mask hT v) = mask hT (mask hS v) := by
  rw [mask_mask, mask_mask]
  simp only [Set.inter_comm T S]

private theorem compLpL_mask {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) (hS : MeasurableSet S) (v : Lp E 2 μ) :
    L.compLpL 2 μ (mask hS v) = mask hS (L.compLpL 2 μ v) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (mask hS v), L.coeFn_compLpL v,
    mask_ae hS v, mask_ae hS (L.compLpL 2 μ v)] with q h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases h : q ∈ S <;> simp [h, h₂]

end Mask

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}

/-- The existing measurable charge row mask as a continuous linear map. -/
def rowMaskCLM {S : Set Four} (hS : MeasurableSet S) :
    Coefficients P →L[ℂ] Coefficients P :=
  mask (hS.preimage baseCharge_measurable)

theorem rowMaskCLM_ae {S : Set Four} (hS : MeasurableSet S) (v : Coefficients P) :
    rowMaskCLM (P := P) hS v =ᵐ[polygonMeasure P.frame.μ] rowMask S v :=
  mask_ae (hS.preimage baseCharge_measurable) v

theorem rowMaskCLM_univ (v : Coefficients P) : rowMaskCLM MeasurableSet.univ v = v := by
  apply Lp.ext
  filter_upwards [rowMaskCLM_ae (P := P) MeasurableSet.univ v] with q hq
  simpa only [rowMask, Set.mem_univ, ite_true] using hq

theorem rowMaskCLM_inter {S T : Set Four} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (v : Coefficients P) :
    rowMaskCLM hS (rowMaskCLM hT v) = rowMaskCLM (hS.inter hT) v :=
  mask_mask (hS.preimage baseCharge_measurable) (hT.preimage baseCharge_measurable) v

variable (D : Insertion P) (z : QG.ScalarModel.BH.IdleLaw.Slot)

private def generators : Set (Coefficients P) :=
  {v | ∃ (S : Set Four) (hS : MeasurableSet S) (u : (D.space z).E),
    v = rowMaskCLM hS (D.read z u)}

private def rowSpan : Submodule ℂ (Coefficients P) :=
  Submodule.span ℂ (generators D z)

/-- The closed span of the actual packed read with all measurable charge cuts. -/
def rowClosure : Submodule ℂ (Coefficients P) :=
  (rowSpan D z).topologicalClosure

theorem rowClosure_isClosed : IsClosed (rowClosure D z : Set (Coefficients P)) :=
  Submodule.isClosed_topologicalClosure _

theorem read_mem_rowClosure (u : (D.space z).E) : D.read z u ∈ rowClosure D z :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨Set.univ, MeasurableSet.univ, u, (rowMaskCLM_univ (D.read z u)).symm⟩)

theorem rowClosure_minimal (V : Submodule ℂ (Coefficients P))
    (hV : IsClosed (V : Set (Coefficients P))) (hRead : ∀ u, D.read z u ∈ V)
    (hMask : ∀ (S : Set Four) (hS : MeasurableSet S) v, v ∈ V → rowMaskCLM hS v ∈ V) :
    rowClosure D z ≤ V := by
  apply Submodule.topologicalClosure_minimal _ _ hV
  apply Submodule.span_le.mpr
  rintro v ⟨S, hS, u, rfl⟩
  exact hMask S hS _ (hRead u)

theorem rowMask_mem_rowClosure {S : Set Four} (hS : MeasurableSet S)
    {v : Coefficients P} (hv : v ∈ rowClosure D z) :
    rowMaskCLM hS v ∈ rowClosure D z := by
  have h : Set.MapsTo (rowMaskCLM (P := P) hS) (rowSpan D z : Set (Coefficients P)) (rowSpan D z) := by
    change rowSpan D z ≤ (rowSpan D z).comap (rowMaskCLM hS).toLinearMap
    apply Submodule.span_le.mpr
    rintro v ⟨T, hT, u, rfl⟩
    change rowMaskCLM hS (rowMaskCLM hT (D.read z u)) ∈ rowSpan D z
    rw [rowMaskCLM_inter]
    exact Submodule.subset_span ⟨S ∩ T, hS.inter hT, u, rfl⟩
  exact h.closure (rowMaskCLM hS).continuous hv

/-- The Hilbert carrier is a closed subspace of the original coefficient (L^2). -/
abbrev rowHilbert : Hilbert := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SigmaFinite (polygonMeasure P.frame.μ) := by unfold polygonMeasure; infer_instance
  let : MeasurableSpace.CountablyGenerated Mat3 := by
    change MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ)
    infer_instance
  let : IsSeparable (polygonMeasure P.frame.μ) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Coefficients P) :=
    Lp.SecondCountableTopology (E := x.H.E)
  exact
    { E := rowClosure D z
      complete := (rowClosure_isClosed D z).completeSpace_coe }

/-- The old packed slot embeds through its own linear isometric read. -/
def includePacked : (D.space z).E →ₗᵢ[ℂ] (rowHilbert D z).E where
  toLinearMap := (D.read z).toLinearMap.codRestrict (rowClosure D z) (read_mem_rowClosure D z)
  norm_map' u := (D.read z).norm_map u

/-- The enlarged slot reads by inclusion into the same (L^2) space. -/
def read : (rowHilbert D z).E →ₗᵢ[ℂ] Coefficients P :=
  (rowClosure D z).subtypeₗᵢ

theorem read_includePacked (u : (D.space z).E) :
    read D z (includePacked D z u) = D.read z u :=
  rfl

/-- The enlarged slot is closed under every charge row cut of the read. -/
theorem exists_rowCut (u : (rowHilbert D z).E) {S : Set Four} (hS : MeasurableSet S) :
    ∃ u' : (rowHilbert D z).E,
      ⇑(read D z u') =ᵐ[polygonMeasure P.frame.μ] rowMask S (read D z u) :=
  ⟨⟨rowMaskCLM hS (read D z u), rowMask_mem_rowClosure D z hS u.2⟩, rowMaskCLM_ae hS _⟩



section Support

open QG.Boson (WaveIndex waveMeasure)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave

/-- A measurable base support of the packed read also supports its
closed span under charge row cuts. -/
theorem rowClosure_base_support {G : Set PhysicalPolygonRead.Base} (hG : MeasurableSet G)
    (hRead : ∀ u, ∀ᵐ q ∂polygonMeasure P.frame.μ, q ∉ G → D.read z u q = 0)
    {v : Coefficients P} (hv : v ∈ rowClosure D z) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, q ∉ G → v q = 0 := by
  let cut : Coefficients P →L[ℂ] Coefficients P := mask hG.compl
  have h : rowClosure D z ≤ cut.ker := by
    apply rowClosure_minimal D z cut.ker cut.isClosed_ker
    · intro u
      exact (mask_eq_zero_iff hG.compl _).mpr (hRead u)
    · intro S hS u hu
      change cut u = 0 at hu
      change mask hG.compl (mask (hS.preimage baseCharge_measurable) u) = 0
      rw [mask_comm, show mask hG.compl u = 0 from hu, map_zero]
  exact (mask_eq_zero_iff hG.compl v).mp (h hv)

private instance shellVolumeSeparable (i : WaveIndex) : IsSeparable (waveMeasure i) :=
  isSeparable_of_sigmaFinite _

/-- The jointly measurable physical coefficient as a continuous map of
the base (L^2) coefficient. -/
def jointRead (i : WaveIndex) :
    Coefficients P →L[ℂ] Lp ℂ 2 ((polygonMeasure P.frame.μ).prod (waveMeasure i)) :=
  (productFubini (polygonMeasure P.frame.μ) (waveMeasure i)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((waveClass x.F i).compLpL 2 (polygonMeasure P.frame.μ))

theorem jointRead_eq (i : WaveIndex) (v : Coefficients P) :
    jointRead (P := P) i v = jointClass x.F (Lp.memLp v) i := by
  unfold jointRead jointClass
  change (productFubini (polygonMeasure P.frame.μ) (waveMeasure i)).symm
    ((waveClass x.F i).compLpL 2 (polygonMeasure P.frame.μ) v) = _
  congr 1
  apply Lp.ext
  exact ((waveClass x.F i).coeFn_compLpL v).trans (MemLp.coeFn_toLp _).symm

private theorem jointRead_mask (i : WaveIndex) {G : Set PhysicalPolygonRead.Base} (hG : MeasurableSet G)
    (v : Coefficients P) :
    jointRead (P := P) i (mask hG v) = mask (hG.preimage measurable_fst) (jointRead (P := P) i v) := by
  let F := productFubini (polygonMeasure P.frame.μ) (waveMeasure i)
  let L := (waveClass x.F i).compLpL 2 (polygonMeasure P.frame.μ)
  apply F.injective
  change F (F.symm (L (mask hG v))) = F (indicatorL2 (hG.preimage measurable_fst) (F.symm (L v)))
  rw [F.apply_symm_apply, show F (indicatorL2 (hG.preimage measurable_fst) (F.symm (L v))) =
    indicatorL2 hG (F (F.symm (L v))) from productFubini_indicator hG _, F.apply_symm_apply]
  exact compLpL_mask (waveClass x.F i) hG v

/-- A measurable residual support of a packed spin component remains a
support on the closed span under all charge row cuts. -/
theorem rowClosure_residual_support (n : ℕ) (j : Spins n) {G : Set (PhysicalPolygonRead.Base × Shell n)}
    (hG : MeasurableSet G)
    (hRead : ∀ u, ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ G →
      (selectedRealized x).F.wave n (D.read z u p.1) p.2 j = 0)
    {v : Coefficients P} (hv : v ∈ rowClosure D z) :
    ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ G →
      (selectedRealized x).F.wave n (v p.1) p.2 j = 0 := by
  let i : WaveIndex := ⟨n,j⟩
  let cut := (mask (μ := (polygonMeasure P.frame.μ).prod volume) (E := ℂ) hG.compl)
    |>.comp (jointRead (P := P) i)
  have hSupport (v : Coefficients P) :
      cut v = 0 ↔ ∀ᵐ p ∂(polygonMeasure P.frame.μ).prod volume, p ∉ G →
        (selectedRealized x).F.wave n (v p.1) p.2 j = 0 := by
    have he := selectedWave_joint x.F (Lp.memLp v) n j
    change mask hG.compl (jointRead (P := P) i v) = 0 ↔ _
    rw [jointRead_eq, mask_eq_zero_iff]
    apply Filter.eventually_congr
    filter_upwards [he] with p hp
    change (p ∉ G → jointClass x.F (Lp.memLp v) i p = 0) ↔
      (p ∉ G → selectedWave x.F n (v p.1) p.2 j = 0)
    rw [hp]
  have h : rowClosure D z ≤ cut.ker := by
    apply rowClosure_minimal D z cut.ker cut.isClosed_ker
    · intro u
      exact (hSupport _).mpr (hRead u)
    · intro S hS u hu
      change mask hG.compl (jointRead (P := P) i u) = 0 at hu
      change mask hG.compl (jointRead (P := P) i (mask (hS.preimage baseCharge_measurable) u)) = 0
      rw [jointRead_mask, mask_comm, hu, map_zero]
  exact (hSupport v).mp (h hv)

end Support

section Polygon

open QG.Scalar.Microscopic.PhysicalPolygonEmbedding
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (total)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm
open QG.Scalar.Microscopic.PhysicalPolygonLinearity (total_add total_smul)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave
open QG.Scalar.Microscopic.PhysicalPolygonBranchSupport (branch_separation)
open QG.Scalar.Microscopic.PhysicalPolygonReadColumn (readSection)

/-- Interpret the enlarged slot's read in the original Hilbert space. -/
abbrev residualSection (u : (rowHilbert D z).E) : PhysicalPolygonRead.Base → x.H.E :=
  ⇑(read D z u)

variable
  (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
  (hOrdered : ∀ odd n (u : (rowHilbert D z).E), OrderedCarrier (admitted odd n)
    (fun q σ => orderedRaw P.polygonChart c odd n
      (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z
        (residualSection (x := x) (P := P) D z u) σ) q))
  (hTag : ∀ odd n p σ, admitted odd n p σ →
    (clockParticles c (r s.1) p σ).card = 16 + scalarCount odd)
  (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hSource : ∀ u : (rowHilbert D z).E, ∀ᵐ q ∂polygonMeasure P.frame.μ,
    residualSection D z u q ≠ 0 →
    P.polygonChart.armAt q.2.2.2 = arm z ∧ P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd))

/-- Install the closed coefficient space in the original physical Fock
space whenever its read satisfies the same ordered screened support. -/
def putClosure : (rowHilbert D z).E →ₗᵢ[ℂ] x.H.E := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let V := residualSection (x := x) (P := P) D z
  have hRows odd n u σ := polygonCoefficient_aemeasurable P.polygonChart x z
    (Lp.memLp (read D z u)) odd (hPole odd) (hSet odd) n σ
  refine putOfResidual P.polygonChart (selectedRealized x) z V admitted hOrdered hJ hRows
    (branch_separation P.polygonChart (selectedRealized x) z V (r s.1) admitted hOrdered hTag)
    (fun u => selectedRealized_joint x (Lp.memLp (read D z u))) hSource hSet
    (fun u => Lp.memLp (read D z u)) ?_ ?_ ?_
  · intro u
    change (∫ q, ‖read D z u q‖ ^ 2 ∂polygonMeasure P.frame.μ) = ‖u‖ ^ 2
    rw [← coefficient_norm_sq (read D z u), LinearIsometry.norm_map]
  · intro N u v
    have h := Lp.coeFn_add (read D z u) (read D z v)
    rw [← map_add] at h
    exact total_add P.polygonChart (selectedRealized x) z V hRows hJ h N
  · intro N a u
    have h := Lp.coeFn_smul a (read D z u)
    rw [← map_smul] at h
    exact total_smul P.polygonChart (selectedRealized x) z V hRows hJ h N

theorem putClosure_wave (N : ℕ) (u : (rowHilbert D z).E) :
    x.F.wave N (putClosure D z admitted hOrdered hTag hJ hPole hSource hSet u) =ᵐ[volume]
      total P.polygonChart (selectedRealized x) z (residualSection (x := x) (P := P) D z) N u := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  refine (selectedRealized_wave x N _).symm.trans ?_
  unfold putClosure
  apply putOfResidual_wave

/-- The new column agrees with any packed insertion that has the same sector
formula, including the stipulated physical packed put when that formula is supplied. -/
theorem putClosure_agrees {U : (D.space z).E → x.H.E}
    (hU : ∀ N u, x.F.wave N (U u) =ᵐ[volume]
      total P.polygonChart (selectedRealized x) z (readSection (x := x) (P := P) D z) N u)
    (u : (D.space z).E) :
    putClosure D z admitted hOrdered hTag hJ hPole hSource hSet (includePacked D z u) = U u := by
  apply ext_inner_left ℂ
  intro v
  apply (x.F.inner v _).unique
  refine (x.F.inner v (U u)).congr_fun fun N =>
    QG.Boson.sectorInner_congr EventuallyEq.rfl ?_
  exact (putClosure_wave D z admitted hOrdered hTag hJ hPole hSource hSet N
    (includePacked D z u)).trans (hU N u).symm

end Polygon

end QG.Scalar.Microscopic.PhysicalPolygonRowClosure
