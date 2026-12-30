import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted

/-! The exact radial and clock reads on the physical record return columns and the
equivalent tests on the original reached analysis. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Scalar.Binding QG.Canonical.BindingRanges
open QG.Canonical.ReleasedColumn QG.Canonical.ReachedInverse
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.ProtectedLoanReturn

open PhysicalClockFactor (Inputs PlacementInputs Q image)
open RadialEmissionBank (physicalLevels physicalEmbed)
open private supported_pairing_zero softIso_mem
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private source_rest_zero analysis_read from QG.Scalar.BlackHoles.Binding.Occupation.ReachedStoppedCriterion
open private successfulProjection_eq from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {F : Barrier}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
  {C δ : ℝ} {G : Housing M d R s₀ C δ} {W : Ports E t}
  {H : HousingTensor G} {P : PortBank W}
  {Src : RadialEmissionBank.PhysicalSources x} {Bank : RadialEmissionBank.FactorInputs Src}

theorem physical_level_zero_iff_pairing (out : Bool) (k j : ℕ) (v : x.H.E) :
    (physicalLevels Src out).level k j v = 0 ↔
      ∀ u, ⟪physicalEmbed Src out k j u, v⟫_ℂ = 0 :=
  BindingCopyShift.rangeProjection_eq_zero_iff (physicalEmbed Src out) k j v

private theorem hard_section_count {n : ℕ} {a : ℝ} {U : Set ℝ} {g : Space3 → Sector n}
    {q : Shell (n+3)} {σ : Spins (n+3)}
    (h : Body.sectionWave p x a false true U g q σ ≠ 0) : 11 ≤ n+3 := by
  obtain ⟨π, _, hrow, _⟩ := MarkerRows.sectionWave_witness p h
  let z (i : Fin n) := π (Fin.castAdd 3 i)
  have hhard : Body.num c (q ∘ z) (Body.hardBand a) = 8 ∨
      Body.num c (q ∘ z) (Body.hardBand a) = 9 := hrow.2.2.2.2.2.2.1
  have hcard : Body.num c (q ∘ z) (Body.hardBand a) ≤ n := by
    unfold Body.num
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => frequency c ((q ∘ z) i) ∈ Body.hardBand a)
  omega

private theorem hard_section_column_support {n : ℕ} {a : ℝ} {U : Set ℝ}
    {g : Space3 → Sector n} {v : x.H.E}
    (hzero : ∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0)
    (hsection : x.F.wave (n+3) v =ᵐ[volume] Body.sectionWave p x a false true U g) :
    QG.Canonical.BodyPlacement.Supported x v (fun n _ _ => 11 ≤ n) := by
  intro l
  by_cases hl : l = n+3
  · subst l
    filter_upwards [hsection] with q hq
    intro σ hσ
    rw [hq] at hσ
    exact hard_section_count hσ
  · filter_upwards [hzero l hl] with q hq
    intro σ hσ
    exact (hσ (congrFun hq σ)).elim

private theorem vacancy_count_support {I : Set ℝ} (V : Vacancy x I) {v : x.H.E}
    (hv : V.reads v) :
    QG.Canonical.BodyPlacement.Supported x v (fun n _ _ => n = 5 ∨ n = 6) := by
  intro n
  by_cases hn : n = 5 ∨ n = 6
  · exact ae_of_all _ (fun _ _ _ => hn)
  · filter_upwards [hv.1 n (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))] with q hq
    intro σ hσ
    exact (hσ (congrFun hq σ)).elim

/-- Every literal occupied record hard row has at least eight hard legs and three marker
legs, so its closed span is orthogonal to both five/six- particle banks, uniformly over all
copy depths and energy strips. -/
theorem physical_level_zero_of_hard_row {first : ℕ} {v : x.H.E}
    (hv : v ∈ hardRow p x first) (out : Bool) (k j : ℕ) :
    (physicalLevels Src out).level k j v = 0 := by
  let Q := (physicalLevels Src out).level k j
  apply closure_minimal (Submodule.span_le.mpr ?_) Q.isClosed_ker hv
  rintro u ⟨m, _, n, g, hzero, hsection⟩
  apply (physical_level_zero_iff_pairing out k j u).mpr
  intro a
  have hf : (physicalLevels Src out).level k j (physicalEmbed Src out k j a) =
      physicalEmbed Src out k j a :=
    BindingCopyShift.rangeProjection_apply (physicalEmbed Src out) k j a
  have ha := RadialEmissionBank.physicalLevel_reads Src out k j (physicalEmbed Src out k j a)
  rw [hf] at ha
  exact supported_pairing_zero (vacancy_count_support _ ha)
    (hard_section_column_support hzero hsection) (by intro n _ _ hvac hhard; omega)

/-- The gate and equipment read of a literal record column gives either a housing soft
vector or the occupied hard row, with the exact overlap coefficient. Each alternative has
zero read in both physical banks. -/
theorem physical_level_mounted_column (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (a : JointColumn H P) (out : Bool) (k j : ℕ) :
    (physicalLevels Src out).level k j (mountedReturn H P e he a.vector) = 0 := by
  rw [mountedReturn_column, map_smul]
  let a' := QG.Scalar.Records.returnedColumn a
  have hField : (physicalLevels Src out).level k j (x.J.symm a'.field) = 0 := by
    cases h : a'.level with
    | none =>
      rw [JointColumn.field, h, x.J.symm_apply_apply]
      exact physical_level_zero_of_soft hR hBudget (softIso_mem a'.soft) out k j
    | some r =>
      rw [JointColumn.field, h, x.J.symm_apply_apply]
      exact physical_level_zero_of_hard_row (H.hard r.1 (ket r.2) a'.soft) out k j
  rw [hField, smul_zero]

/-- Both radial reads remain zero on the entire closed span of the literal record kit
columns, with no restriction on the equipment overlap. -/
theorem physical_level_mounted_closed_columns (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    {u : E.kit.H.E}
    (hu : u ∈ closure (Submodule.span ℂ (Set.range (fun a : JointColumn H P => a.vector)) :
      Set E.kit.H.E)) (out : Bool) (k j : ℕ) :
    (physicalLevels Src out).level k j (mountedReturn H P e he u) = 0 := by
  let Q := ((physicalLevels Src out).level k j).comp (mountedReturn H P e he)
  apply closure_minimal (Submodule.span_le.mpr ?_) Q.isClosed_ker hu
  rintro _ ⟨a, rfl⟩
  exact physical_level_mounted_column e he hR hBudget a out k j

variable {w : Field x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {T : QG.Canonical.BH.IdleLaw.Table B} (A : Inputs Bank f) (L : PlacementInputs A M T)

/-- For the mounted record span, the old-image complement has zero clock source by the
original dyad sum and zero occupied clock image by the physical target head at depth zero.
-/
theorem clock_reads_mounted_complement (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    {u : E.kit.H.E}
    (hu : u ∈ closure (Submodule.span ℂ (Set.range (fun a : JointColumn H P => a.vector)) :
      Set E.kit.H.E)) (j : ℕ) :
    let v := mountedReturn H P e he u
    let rest := v - L.oldImage.image v
    Q A j (f.occupied rest) = 0 ∧ (image A j).adjoint (f.occupied rest) = 0 := by
  dsimp only
  refine ⟨source_rest_zero A L _ j, clockImage_zero_of_target A _ j ?_⟩
  rw [target_level_complement A L]
  exact physical_level_mounted_closed_columns e he hR hBudget hu true 0 j

section Reached

variable {a : QG.Canonical.BH.Inputs B} [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]
  (S : OnInputs a) (i l : Bool) (ε : ℝ)

set_option maxHeartbeats 1000000 in
/-- For each physical radial copy, exclusion on the entire reached
adjoint range is equivalent to the original successful analysis
annihilating the literal embedded copy. -/
theorem physical_successfulReturn_iff_analysis_embeds (out : Bool) (k j : ℕ) :
    (∀ z : (ReachedCarrier (a := a) (R := R)).E,
      (physicalLevels Src out).level k j (successfulReturn (R := R) S i l ε z) = 0) ↔
      ∀ u, analysis (R := R) S i l ε (physicalEmbed Src out k j u) = 0 := by
  constructor
  · intro h u
    apply ext_inner_right ℂ
    intro z
    rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right]
    exact (physical_level_zero_iff_pairing out k j _).mp (h z) u
  · intro h z
    apply (physical_level_zero_iff_pairing out k j _).mpr
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, h u, inner_zero_left]

set_option maxHeartbeats 1000000 in
/-- If the reached and mounted returns are calibrated, the radial test
on the reached adjoint range is exactly the physical copy pairing on
the mounted off-soft residual. -/
theorem physical_successfulReturn_iff_residual_pairing
    (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (out : Bool) (k j : ℕ) :
    (∀ z : (ReachedCarrier (a := a) (R := R)).E,
      (physicalLevels Src out).level k j (successfulReturn (R := R) S i l ε z) = 0) ↔
    ∀ (z : (ReachedCarrier (a := a) (R := R)).E) u,
      ⟪physicalEmbed Src out k j u,
        mountedReturnResidual (H := H) (P := P) e he (put (success i l ε z))⟫_ℂ = 0 := by
  apply forall_congr'
  intro z
  rw [← hCal z, physical_level_mountedReturn e he hR hBudget]
  exact physical_level_zero_iff_pairing out k j _

set_option maxHeartbeats 1000000 in
private theorem successfulAnalysis_zero_iff_coefficient (v : x.H.E) :
    analysis (R := R) S i l ε v = 0 ↔
      (fun q => fibreTest a (labelAt (Body.mark l * R^3) q)
        (ReachedPressureEvents.successfulEvent (B := B) R i ε)
        (coefficient a R false (x.J v) q)) =ᵐ[sectionMeasure a R] 0 := by
  have hRead := analysis_read (R := R) (i := i) (l := l) (ε := ε) S v
  have hZero : ReachedPositiveAnalysis.read a R (analysis (R := R) S i l ε 0)
      =ᵐ[sectionMeasure a R] 0 := by
    rw [map_zero, map_zero]
    exact Lp.coeFn_zero _ _ _
  constructor
  · intro h
    have hCoeff : ReachedPositiveAnalysis.read a R (analysis (R := R) S i l ε v)
        =ᵐ[sectionMeasure a R] 0 := by
      rwa [h, ← (analysis (R := R) S i l ε).map_zero]
    exact hRead.symm.trans hCoeff
  · intro h
    rw [← (analysis (R := R) S i l ε).map_zero]
    apply successfulProjection_eq
    exact Lp.ext (hRead.trans (h.trans hZero.symm))

set_option maxHeartbeats 1000000 in
/-- The equivalent binding test can be checked on the original successful coefficients in
the original section measure. The only test inputs are physical embeddings of the specified
radial copy. -/
theorem physical_successfulReturn_iff_successful_coefficients (out : Bool) (k j : ℕ) :
    (∀ z : (ReachedCarrier (a := a) (R := R)).E,
      (physicalLevels Src out).level k j (successfulReturn (R := R) S i l ε z) = 0) ↔
    ∀ u, (fun q => fibreTest a (labelAt (Body.mark l * R^3) q)
        (ReachedPressureEvents.successfulEvent (B := B) R i ε)
        (coefficient a R false (x.J (physicalEmbed Src out k j u)) q))
      =ᵐ[sectionMeasure a R] 0 := by
  rw [physical_successfulReturn_iff_analysis_embeds]
  exact forall_congr' fun _ => successfulAnalysis_zero_iff_coefficient S i l ε _

set_option maxHeartbeats 1000000 in
/-- The exact independent binding test for the occupied clock-image read. The physical
target level at depth zero already suffices for it. -/
theorem clockImage_successfulReturn_iff_analysis (j : ℕ) :
    (∀ z : (ReachedCarrier (a := a) (R := R)).E,
      (image A j).adjoint (f.occupied (successfulReturn (R := R) S i l ε z)) = 0) ↔
    ∀ u, analysis (R := R) S i l ε (f.occupied.symm (image A j u)) = 0 := by
  have hPair (z : (ReachedCarrier (a := a) (R := R)).E) (u : x.H.E) :
      ⟪u, (image A j).adjoint (f.occupied (successfulReturn (R := R) S i l ε z))⟫_ℂ =
        ⟪analysis (R := R) S i l ε (f.occupied.symm (image A j u)), z⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      ← (analysis (R := R) S i l ε).adjoint_inner_right,
      ← f.occupied.inner_map_map (f.occupied.symm (image A j u))
        (successfulReturn (R := R) S i l ε z), f.occupied.apply_symm_apply]
  constructor
  · intro h u
    apply ext_inner_right ℂ
    intro z
    rw [← hPair, h z, inner_zero_right, inner_zero_left]
  · intro h z
    apply ext_inner_left ℂ
    intro u
    rw [hPair, h u, inner_zero_right, inner_zero_left]

variable {K : QG.Canonical.BH.IdleLaw.Chart (PhysicalClockFactor.placement A L)}

set_option maxHeartbeats 1000000 in
/-- A calibrated placement of the kept kit inputs in the closed record span supplies all
emission and clock complement reads. The original exceptional age cut and margin are the
remaining support premises. -/
theorem successfulSupport_of_mounted_columns_margin
    (N : QG.Canonical.BH.IdleLaw.Link (PhysicalClockFactor.placement A L) K)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)
    (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (bad : ℕ → Set PhysicalClockFactor.Label) (hBad : ∀ j, MeasurableSet (bad j))
    {κ : ℝ} (hR : 1 ≤ R) (hκ : 2 ≤ κ * R^2)
    (hAge : ∀ j y, y ∉ bad j → r y.1.1 ≤ 4 * R ∧ y.2 + κ * R^3 < IdleLaw.opens y.1)
    (hOld : ∀ z j, (A.resolution j).P (bad j)
      (Q A j (f.occupied (L.oldImage.image (successfulReturn (R := R) S i l ε z)))) = 0)
    (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (hColumns : ∀ z : (ReachedCarrier (a := a) (R := R)).E,
      put (success i l ε z) ∈ closure (Submodule.span ℂ
        (Set.range (fun a : JointColumn H P => a.vector)) : Set E.kit.H.E)) :
    SuccessfulSupport (R := R) S i l ε A L := by
  have hpos : 0 < R := zero_lt_one.trans_le hR
  refine successfulSupport_of_mounted_margin S i l ε A L e he put hCal
    bad hBad hR hκ hAge hOld hBudget ?_ ?_
  · intro z k j
    exact admitted_level_mounted_closed_columns N e he hpos hBudget (hColumns z) k j
  · intro z out k j
    rw [← physical_level_mountedReturn e he hpos hBudget]
    exact physical_level_mounted_closed_columns e he hpos hBudget (hColumns z) out k j

end Reached

end QG.Scalar.Microscopic.ProtectedLoanReturn
