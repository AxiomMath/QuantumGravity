import QG.Scalar.Scattering.AnnularFrames.CellAnnularFullTripleComparison

/-! The two labelled cuts exhaust the physical screened Bose triple occupation. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding
open RowSign (weight)

open private extendTripleCut_mem from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestInclusion
open private bodyTripleInclusion ae_bodyTripleInclusion ae_restTriplePoint ae_bodyLabels
  bodyLabelsMeasure bodyTripleInclusion_parity restTriplePoint restTriplePoint_ae_iff boseFactor
  bodyTripleInclusion_rotation bodyTripleInclusion_mate
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestCutActions
open private parityScalar hasBodyParity from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
open private tripleSpinRotate_smul from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp
open private scalarSignSpin scalarSignSpin_screen from QG.Scalar.Scattering.AnnularFrames.CellAnnularFullRestParity

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem ae_triplePhysical_iff (b : Bool) {P : Shell 3 → Prop} :
    (∀ᵐ q ∂triplePhysicalMeasure b, P q.val) ↔
      ∀ᵐ q ∂(occupationRestMeasure 1).restrict (tripleLabelledPiece b), P q :=
  (ae_restrict_iff_subtype (measurableSet_tripleLabelledPiece b)).symm

private theorem restrictTriple_memLp (b : Bool) (f : UnitRestOccupation 1) :
    MemLp (fun q : tripleLabelledPiece b => f.val q.val) 2 (triplePhysicalMeasure b) := by
  have hS := measurableSet_tripleLabelledPiece b
  have h : MemLp (⇑f.val) 2 ((occupationRestMeasure 1).restrict (tripleLabelledPiece b)) :=
    (Lp.memLp f.val).mono_measure Measure.restrict_le_self
  rw [← map_comap_subtype_coe hS, (MeasurableEmbedding.subtype_coe hS).memLp_map_measure_iff] at h
  exact h

private def restrictedTriple (b : Bool) (f : UnitRestOccupation 1) :
    Lp (FixedTotalSpin 1) 2 (triplePhysicalMeasure b) := (restrictTriple_memLp b f).toLp _

private theorem ae_restrictedTriple (b : Bool) (f : UnitRestOccupation 1) :
    ⇑(restrictedTriple b f) =ᵐ[triplePhysicalMeasure b] fun q => f.val q.val :=
  (restrictTriple_memLp b f).coeFn_toLp

private theorem triplePhysicalPerm_quasi (b : Bool) (σ : Equiv.Perm (Fin 3)) :
    Measure.QuasiMeasurePreserving (triplePhysicalPerm b σ) (triplePhysicalMeasure b) (triplePhysicalMeasure b) := by
  have hp := occupationFibreMeasure_perm_preserving 1 unitOccupationTotal_future σ
  let S := tripleLabelledPiece b
  have he : (fun q : Shell 3 => q ∘ σ) ⁻¹' S = S :=
    Set.ext fun q => tripleLabelledPiece_perm b σ q
  have hpres := hp.restrict_preimage (measurableSet_tripleLabelledPiece b)
  rw [he] at hpres
  let e := MeasurableEmbedding.subtype_coe (measurableSet_tripleLabelledPiece b)
  have hval : MeasurePreserving (Subtype.val : S → Shell 3) (triplePhysicalMeasure b)
      ((occupationRestMeasure 1).restrict S) := ⟨e.measurable, by
    exact map_comap_subtype_coe (measurableSet_tripleLabelledPiece b) (occupationRestMeasure 1)⟩
  have hmap : Measurable (triplePhysicalPerm b σ) := by
    unfold triplePhysicalPerm
    exact Measurable.subtype_mk (hp.measurable.comp e.measurable)
  refine ⟨hmap, ?_⟩
  have hEq : Measure.map (Subtype.val : S → Shell 3)
      (Measure.map (triplePhysicalPerm b σ) (triplePhysicalMeasure b)) =
      Measure.map (Subtype.val : S → Shell 3) (triplePhysicalMeasure b) := by
    rw [Measure.map_map e.measurable hmap]
    exact (hpres.comp hval).map_eq.trans hval.map_eq.symm
  exact (e.map_injective hEq).le.absolutelyContinuous

/-- Literal restriction from the full three-particle rest occupation to either cut. -/
def restrictTripleCut (b : Bool) (f : UnitRestOccupation 1) : triplePhysicalBoseSpace b := by
  refine ⟨restrictedTriple b f, (mem_triplePhysicalBoseSpace_iff b _).mpr ⟨?_, ?_⟩⟩
  · filter_upwards [ae_restrictedTriple b f, (ae_triplePhysical_iff b).mpr
      (ae_restrict_of_ae f.prop.1)] with q hq hs
    rwa [hq]
  · intro σ
    filter_upwards [ae_restrictedTriple b f, (triplePhysicalPerm_quasi b σ).ae (ae_restrictedTriple b f),
      (ae_triplePhysical_iff b).mpr (ae_restrict_of_ae (f.prop.2 σ))] with q hq hσ hs
    change restrictedTriple b f (triplePhysicalPerm b σ q) = _ at hσ
    rw [hq, hσ]
    apply WithLp.ofLp_injective 2
    funext i
    rw [tripleSpinRelabel_apply]
    have he : (i ∘ σ.symm) ∘ σ = i := funext fun j => congrArg i (σ.symm_apply_apply j)
    have h := hs (i ∘ σ.symm)
    rw [he] at h
    exact h

theorem ae_restrictTripleCut (b : Bool) (f : UnitRestOccupation 1) :
    ⇑(restrictTripleCut b f).val =ᵐ[triplePhysicalMeasure b] fun q => f.val q.val :=
  ae_restrictedTriple b f

private theorem ae_extend_restrictTripleCut (b : Bool) (f : UnitRestOccupation 1) :
    ∀ᵐ q ∂(occupationRestMeasure 1).restrict (tripleLabelledPiece b),
      (tripleCutInclusion b (restrictTripleCut b f)).val q = f.val q := by
  apply (ae_triplePhysical_iff b).mp
  filter_upwards [ae_restrictTripleCut b f, (ae_triplePhysical_iff b).mpr
    (ae_restrict_of_ae (ae_tripleCutInclusion b (restrictTripleCut b f)))] with q hq he
  rw [he, extendTripleCut_mem, hq]

/-- Zero-extending and adding both physical restrictions recovers the original
screened Bose rest wave as an equality of classes in the physical measure. -/
theorem tripleCutInclusion_add_restrict (f : UnitRestOccupation 1) :
    tripleCutInclusion true (restrictTripleCut true f) +
        tripleCutInclusion false (restrictTripleCut false f) = f := by
  let F := tripleCutInclusion true (restrictTripleCut true f)
  let G := tripleCutInclusion false (restrictTripleCut false f)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [Lp.coeFn_add F.val G.val, ae_mem_tripleLabelledPieces,
    (ae_restrict_iff' (measurableSet_tripleLabelledPiece true)).mp (ae_extend_restrictTripleCut true f),
    (ae_restrict_iff' (measurableSet_tripleLabelledPiece false)).mp (ae_extend_restrictTripleCut false f),
    ae_tripleCutInclusion_zero true (restrictTripleCut true f),
    ae_tripleCutInclusion_zero false (restrictTripleCut false f)] with q hsum hq hF hG hzF hzG
  change (F.val + G.val) q = f.val q
  rw [hsum, Pi.add_apply]
  rcases hq with h | h
  · rw [hF h, hzG (fun h' => Set.disjoint_left.mp tripleLabelledPiece_disjoint h h'), add_zero]
  · rw [hG h, hzF (fun h' => Set.disjoint_left.mp tripleLabelledPiece_disjoint h' h), zero_add]

private theorem ae_body_at_identity (b : Bool) {P : VacancySO3 × sortedTriplePieceLengths b → Prop}
    (h : ∀ᵐ z ∂bodyLabelsMeasure b, P z.1) : ∀ᵐ z ∂tripleCoefficientMeasure b, P z := by
  rw [bodyLabelsMeasure, tripleLabelMeasure, Measure.prod_sum_right, Measure.ae_sum_iff] at h
  have he := h (Equiv.refl _)
  rw [Measure.prod_dirac] at he
  exact (measurableEmbedding_prod_mk_right (Equiv.refl (Fin 3))).ae_map_iff.mp he

private theorem mem_bodyParity_of_restriction (b odd : Bool) (f : UnitRestOccupation 1)
    (hf : occupationScalarSign 1 f = parityScalar odd • f) :
    (tripleBodyPhysicalEquiv b).symm (restrictTripleCut b f) ∈ tripleBodyParity b odd := by
  let E := tripleBodyPhysicalEquiv b
  let v := E.symm (restrictTripleCut b f)
  let R := bodyTripleInclusion b v
  have hR : R = tripleCutInclusion b (restrictTripleCut b f) :=
    congrArg (tripleCutInclusion b) (E.apply_symm_apply _)
  have he : ∀ᵐ q ∂(occupationRestMeasure 1).restrict (tripleLabelledPiece b), R.val q = f.val q := by
    rw [hR]
    exact ae_extend_restrictTripleCut b f
  have heig : ∀ᵐ q ∂occupationRestMeasure 1, ∀ i,
      weight i * (f.val q).ofLp i = parityScalar odd * (f.val q).ofLp i := by
    filter_upwards [ae_occupationScalarSign 1 f, Lp.coeFn_smul (parityScalar odd) f.val] with q hs hm i
    have hh : (occupationScalarSign 1 f).val q = (parityScalar odd • f.val) q :=
      congrArg (fun w : UnitRestOccupation 1 => w.val q) hf
    rw [hh, hm, Pi.smul_apply, WithLp.ofLp_smul] at hs
    exact (hs i).symm
  change hasBodyParity b odd v
  apply ae_body_at_identity b
  filter_upwards [ae_bodyTripleInclusion b v, (restTriplePoint_ae_iff b).mp he,
    ae_restTriplePoint b heig, ae_bodyLabels b v.prop] with z hRz hef hs hscreen i
  let w := v.val z.1
  let wSign : FixedTotalSpin 1 := scalarSignSpin 1 w
  let σ := z.2
  let g := z.1.1
  let d := z.1.2
  have hws : SpinScreened (tripleBodyMomentum b d) wSign.ofLp := scalarSignSpin_screen (n := 1) hscreen
  have hwps : SpinScreened (tripleBodyMomentum b d) (parityScalar odd • w).ofLp := by
    exact spinScreened_const_mul (parityScalar odd) hscreen
  have hspin : tripleSpinRotate g wSign = tripleSpinRotate g (parityScalar odd • w) := by
    apply WithLp.ofLp_injective 2
    funext j
    have hh := hs (j ∘ σ)
    rw [← hef, hRz, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tripleSpinRelabel_apply] at hh
    have hj : (j ∘ σ) ∘ σ.symm = j := funext fun k => congrArg j (σ.apply_symm_apply k)
    rw [hj, tripleSpinRelabel_weight] at hh
    have hne : boseFactor ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hterm : weight j * (tripleSpinRotate g w).ofLp j =
        parityScalar odd * (tripleSpinRotate g w).ofLp j := by
      apply mul_left_cancel₀ hne
      calc
        _ = _ := by
          change boseFactor * (weight j * _) = weight j * (boseFactor * _)
          ring
        _ = _ := hh
        _ = _ := by ring
    change (tripleSpinRotate g (WithLp.toLp 2 fun j => weight j * w.ofLp j)).ofLp j = _
    rw [← tripleSpinRotate_parity, tripleSpinRotate_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact hterm
  have h := congrArg (tripleSpinRotate g⁻¹) hspin
  rw [tripleSpinRotate_chart_body_inverse b g d hws, tripleSpinRotate_chart_body_inverse b g d hwps] at h
  exact congrArg (fun s : FixedTotalSpin 1 => s.ofLp i) h

/-- The literal scalar-sign eigenspace in occupation three. -/
def physicalTripleParity (odd : Bool) : Submodule ℂ (UnitRestOccupation 1) :=
  LinearMap.ker ((occupationScalarSign 1).toLinearEquiv.toLinearMap - parityScalar odd • LinearMap.id)

private theorem mem_physicalTripleParity (odd : Bool) (f : UnitRestOccupation 1) :
    f ∈ physicalTripleParity odd ↔ occupationScalarSign 1 f = parityScalar odd • f := by
  change occupationScalarSign 1 f - parityScalar odd • f = 0 ↔ _
  exact sub_eq_zero

private theorem tripleCuts_inner_zero (f : triplePhysicalBoseSpace true)
    (g : triplePhysicalBoseSpace false) :
    ⟪(tripleCutInclusion true f).val, (tripleCutInclusion false g).val⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_tripleCutInclusion_zero true f, ae_tripleCutInclusion_zero false g] with q hf hg
  change ⟪(tripleCutInclusion true f).val q, (tripleCutInclusion false g).val q⟫_ℂ = 0
  by_cases h : q ∈ tripleLabelledPiece true
  · rw [hg (fun h' => Set.disjoint_left.mp tripleLabelledPiece_disjoint h h'), inner_zero_right]
  · rw [hf h, inner_zero_left]

private def physicalTripleParityMap (odd : Bool) :
    TripleRestParity odd →ₗᵢ[ℂ] physicalTripleParity odd where
  toFun v := ⟨bodyTripleInclusion true (v.ofLp true).val +
      bodyTripleInclusion false (v.ofLp false).val,
    by
      rw [mem_physicalTripleParity, map_add, bodyTripleInclusion_parity, bodyTripleInclusion_parity, smul_add]⟩
  map_add' v w := by
    apply Subtype.ext
    change bodyTripleInclusion true ((v.ofLp true).val + (w.ofLp true).val) +
        bodyTripleInclusion false ((v.ofLp false).val + (w.ofLp false).val) =
      (bodyTripleInclusion true (v.ofLp true).val + bodyTripleInclusion false (v.ofLp false).val) +
        (bodyTripleInclusion true (w.ofLp true).val + bodyTripleInclusion false (w.ofLp false).val)
    simp only [map_add]
    abel
  map_smul' a v := by
    apply Subtype.ext
    change bodyTripleInclusion true (a • (v.ofLp true).val) + bodyTripleInclusion false (a • (v.ofLp false).val) =
      a • (bodyTripleInclusion true (v.ofLp true).val + bodyTripleInclusion false (v.ofLp false).val)
    simp only [map_smul, smul_add]
  norm_map' v := by
    let w := bodyTripleInclusion true (v.ofLp true).val + bodyTripleInclusion false (v.ofLp false).val
    change ‖w‖ = ‖v‖
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp ?_
    let F := bodyTripleInclusion true (v.ofLp true).val
    let G := bodyTripleInclusion false (v.ofLp false).val
    have hi : ⟪F, G⟫_ℂ = 0 := tripleCuts_inner_zero _ _
    have hn : ‖w‖ ^ 2 = ‖F‖ ^ 2 + ‖G‖ ^ 2 := by
      simpa only [← pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero F G hi
    rw [hn]
    change ‖bodyTripleInclusion true (v.ofLp true).val‖ ^ 2 +
      ‖bodyTripleInclusion false (v.ofLp false).val‖ ^ 2 = _
    rw [(bodyTripleInclusion true).norm_map, (bodyTripleInclusion false).norm_map,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
    rfl

/-- The body cuts with their sum norm are exactly the physical triple occupation
in one scalar parity, with inverse given by literal restriction to each cut. -/
def physicalTripleParityEquiv (odd : Bool) : TripleRestParity odd ≃ₗᵢ[ℂ] physicalTripleParity odd := by
  refine LinearIsometryEquiv.ofSurjective (F := TripleRestParity odd) (E₂ := physicalTripleParity odd)
    (physicalTripleParityMap odd) ?_
  intro f
  let v (b : Bool) : tripleBodyParity b odd :=
    ⟨(tripleBodyPhysicalEquiv b).symm (restrictTripleCut b f.val),
      mem_bodyParity_of_restriction b odd f.val ((mem_physicalTripleParity odd f.val).mp f.prop)⟩
  refine ⟨WithLp.toLp 2 v, Subtype.ext ?_⟩
  have h (b : Bool) : bodyTripleInclusion b (v b).val = tripleCutInclusion b (restrictTripleCut b f.val) :=
    congrArg (tripleCutInclusion b) ((tripleBodyPhysicalEquiv b).apply_symm_apply _)
  change bodyTripleInclusion true (v true).val + bodyTripleInclusion false (v false).val = _
  rw [h, h, tripleCutInclusion_add_restrict]

theorem physicalTripleParityEquiv_rotation (odd : Bool) (g : VacancySO3) (f : TripleRestParity odd) :
    (physicalTripleParityEquiv odd (tripleRestRotation odd g f)).val =
      restOccupationRotation 1 g (physicalTripleParityEquiv odd f).val := by
  change bodyTripleInclusion true (tripleBodyRotation true g (f.ofLp true).val) +
      bodyTripleInclusion false (tripleBodyRotation false g (f.ofLp false).val) = _
  rw [bodyTripleInclusion_rotation, bodyTripleInclusion_rotation]
  exact ((restOccupationRotation 1 g).map_add _ _).symm

theorem physicalTripleParityEquiv_mate (odd : Bool) (f : TripleRestParity odd) :
    (physicalTripleParityEquiv odd (tripleRestMate odd f)).val =
      restOccupationMate 1 (physicalTripleParityEquiv odd f).val := by
  change bodyTripleInclusion true (tripleBodyMate true (f.ofLp true).val) +
      bodyTripleInclusion false (tripleBodyMate false (f.ofLp false).val) = _
  rw [bodyTripleInclusion_mate, bodyTripleInclusion_mate]
  exact ((restOccupationMate 1).map_add _ _).symm

/-- Onto unitary from the literal screened Bose triple parity to both full
velocity cuts, with the cut retained by the intermediate body decomposition. -/
def physicalTripleActiveUnitary (odd : Bool) :
    physicalTripleParity odd ≃ₗᵢ[ℂ] FullRestVelocityCuts odd :=
  (physicalTripleParityEquiv odd).symm.trans (fullRestActiveUnitary odd)

end QG.Scalar.Scattering.AnnularFrame
