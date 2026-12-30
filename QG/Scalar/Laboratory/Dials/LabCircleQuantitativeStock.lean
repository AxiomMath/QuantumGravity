import QG.Scalar.Laboratory.Dials.LabCircleSharpPreparation
import QG.Scalar.Laboratory.Dials.LabCapTailStrictGap
import QG.Scalar.Laboratory.Dials.LabCapVacuum

/-! Quantitative selection at the prescribed cap, from the original
column and dated-profile distances to the capped packet space. -/

noncomputable section

open AddCircle MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Frequency)

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

private theorem DialOccupationSlice.stockProjection_error_sq_of_subspace
    {K : Hilbert} (A : DialOccupationSlice (x := x) f K)
    (U : Submodule ℂ x.H.E) [CompleteSpace U] (hA : ∀ u, A.empty u ∈ U)
    (v : x.H.E) :
    ‖v - A.stockProjection v‖ ^ 2 =
      ‖v - U.starProjection v‖ ^ 2 +
        ‖U.starProjection v - A.stockProjection (U.starProjection v)‖ ^ 2 := by
  let p := U.starProjection v
  have hAdj : A.empty.toContinuousLinearMap.adjoint (v - p) = 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [adjoint_inner_right, inner_zero_right, ← inner_conj_symm]
    change (starRingEnd ℂ) ⟪v - p, A.empty u⟫_ℂ = 0
    rw [U.starProjection_inner_eq_zero v _ (hA u)]
    simp
  have hProj : A.stockProjection v = A.stockProjection p := by
    have h := congrArg A.empty hAdj
    change A.empty (A.empty.toContinuousLinearMap.adjoint (v - p)) = A.empty 0 at h
    rw [map_sub, map_sub, map_zero, sub_eq_zero] at h
    exact h
  have hOrtho : ⟪v - p, p - A.stockProjection p⟫_ℂ = 0 :=
    U.starProjection_inner_eq_zero v _
      (U.sub_mem (U.starProjection_apply_mem v) (hA _))
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrtho
  rw [sub_add_sub_cancel, ← pow_two, ← pow_two, ← pow_two, ← hProj] at h
  rw [h, hProj]

private def paddedColumns (e : T.rem.E) (u : ℕ → T.rem.E) : ℕ → T.rem.E
  | 0 => Real.sqrt (1 - ∑' k, ‖u k‖ ^ 2) • e
  | j + 1 => u j

private theorem hasSum_paddedColumns (e : T.rem.E) (he : ‖e‖ = 1)
    (u : ℕ → T.rem.E) (hu : Summable (fun j => ‖u j‖ ^ 2))
    (hl : (∑' j, ‖u j‖ ^ 2) ≤ 1) :
    HasSum (fun j => ‖paddedColumns e u j‖ ^ 2) 1 := by
  have h := (hasSum_nat_add_iff (f := fun j => ‖paddedColumns e u j‖ ^ 2) 1).mp
    (by simpa only [paddedColumns, Nat.add_one] using hu.hasSum)
  simpa only [Finset.sum_range_one, paddedColumns, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one, Real.sq_sqrt (sub_nonneg.mpr hl),
    add_sub_cancel] using h

/-- Select one finite occupation slice whose squared errors exceed the
squared distances to the exact capped packet space by arbitrarily small
additive tolerances. The two input sequences retain their original weights.
A single unit vector in the capped closure permits zero projected mass. -/
theorem DialPacketCore.exists_slice_near_capped_distance (P : DialPacketCore T f)
    (D : ℝ) (e : T.rem.E) (he : ‖e‖ = 1)
    (heG : e ∈ closure (P.cappedSpace D : Set T.rem.E))
    (u : Bool → ℕ → x.H.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    {K : Set x.H.E} (hK : IsCompact K) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let G := P.cappedSpace D
    let distSq (v : x.H.E) :=
      (Metric.infDist v (T.V 0 '' (G : Set T.rem.E))) ^ 2
    ∃ (W : Submodule ℂ T.rem.E) (hWfin : Module.Finite ℂ W) (hW : W ≤ G),
      letI := hWfin
      let B := P.slice W (hW.trans (P.cappedSpace_le D))
      B.stockProjection ≠ 0 ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖u b j - B.stockProjection (u b j)‖ ^ 2)) ≤
        (∑' j, ENNReal.ofReal (distSq (u b j))) + ENNReal.ofReal (ε ^ 2)) ∧
      ∀ w ∈ K, ‖w - B.stockProjection w‖ ^ 2 ≤ distSq w + η ^ 2 := by
  let G := P.cappedSpace D
  let U := (G.map (T.V 0).toLinearMap).topologicalClosure
  have hU : (U : Set x.H.E) = closure (T.V 0 '' (G : Set T.rem.E)) := rfl
  let : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Q := U.starProjection
  have hRange : (U : Set x.H.E) ⊆ range (T.V 0) := by
    rw [hU]
    exact closure_minimal (image_subset_range _ _)
      ((T.V 0).isometry.antilipschitzWith.isClosed_range (T.V 0).isometry.uniformContinuous)
  let w (b : Bool) (j : ℕ) := zeroClockCoordinate T (Q (u b j))
  have hw (b : Bool) (j : ℕ) : T.V 0 (w b j) = Q (u b j) :=
    zeroClockCoordinate_reconstruct T (hRange (U.starProjection_apply_mem _))
  have hwG (b : Bool) (j : ℕ) : w b j ∈ closure (G : Set T.rem.E) :=
    (P.mem_closure_cappedSpace_iff D _).mpr (by
      rw [hw, ← hU]
      exact U.starProjection_apply_mem _)
  have hNorm (b : Bool) (j : ℕ) : ‖w b j‖ ^ 2 ≤ ‖u b j‖ ^ 2 := by
    rw [← (T.V 0).norm_map, hw]
    exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le _) _
  have hSummable (b : Bool) : Summable (fun j => ‖w b j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hNorm b) (hu b).summable
  have hMass (b : Bool) : (∑' j, ‖w b j‖ ^ 2) ≤ 1 :=
    ((hSummable b).tsum_le_tsum (hNorm b) (hu b).summable).trans_eq (hu b).tsum_eq
  have hPad (b : Bool) (j : ℕ) : paddedColumns e (w b) j ∈ closure (G : Set T.rem.E) := by
    cases j with
    | zero => exact G.topologicalClosure.smul_mem _ heG
    | succ j => exact hwG b j
  have hKQ : IsCompact (Q '' K) := hK.image Q.continuous
  have hKQG : Q '' K ⊆ closure (T.V 0 '' (G : Set T.rem.E)) := by
    rintro _ ⟨v, _, rfl⟩
    rw [← hU]
    exact U.starProjection_apply_mem v
  obtain ⟨W, hWfin, hW, hNonzero, hPrep, hProfile⟩ :=
    P.exists_slice_prepared_of_compact_within G (P.cappedSpace_le D)
      (fun b => paddedColumns e (w b)) (fun b => hasSum_paddedColumns e he _ (hSummable b) (hMass b))
      hPad hKQ hKQG hε hη
  let B := P.slice W (hW.trans (P.cappedSpace_le D))
  have hB (v : (DialPacketCore.finiteStock W).E) : B.empty v ∈ U := by
    change B.empty v ∈ (U : Set x.H.E)
    rw [hU]
    exact subset_closure ⟨v, hW v.property, rfl⟩
  have hError (v : x.H.E) :
      ‖v - B.stockProjection v‖ ^ 2 =
        (Metric.infDist v (T.V 0 '' (G : Set T.rem.E))) ^ 2 +
          ‖Q v - B.stockProjection (Q v)‖ ^ 2 := by
    rw [DialOccupationSlice.stockProjection_error_sq_of_subspace B U hB,
      ← dist_eq_norm, U.dist_starProjection_eq_infDist, hU, Metric.infDist_closure]
  refine ⟨W, hWfin, hW, hNonzero, ?_, ?_⟩
  · intro b
    let error (j : ℕ) := ENNReal.ofReal (‖Q (u b j) - B.stockProjection (Q (u b j))‖ ^ 2)
    have hTail : (∑' j, error j) ≤ ENNReal.ofReal (ε ^ 2) := by
      have hAll := hPrep b
      let err (j : ℕ) := ENNReal.ofReal
        (‖T.V 0 (paddedColumns e (w b) j) - B.stockProjection (T.V 0 (paddedColumns e (w b) j))‖ ^ 2)
      change (∑' j, err j) ≤ _ at hAll
      rw [tsum_eq_zero_add' ENNReal.summable] at hAll
      have hEq (j : ℕ) : err (j + 1) = error j := by
        simp only [err, error, paddedColumns, hw]
      simp_rw [hEq] at hAll
      exact (le_add_self : (∑' j, error j) ≤ err 0 + ∑' j, error j).trans hAll
    change (∑' j, ENNReal.ofReal (‖u b j - B.stockProjection (u b j)‖ ^ 2)) ≤
      (∑' j, ENNReal.ofReal (Metric.infDist (u b j) (T.V 0 '' (G : Set T.rem.E)) ^ 2)) +
        ENNReal.ofReal (ε ^ 2)
    have hTerm (j : ℕ) :
        ENNReal.ofReal (‖u b j - B.stockProjection (u b j)‖ ^ 2) =
          ENNReal.ofReal (Metric.infDist (u b j) (T.V 0 '' (G : Set T.rem.E)) ^ 2) + error j := by
      rw [hError, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    simp_rw [hTerm, ENNReal.tsum_add]
    exact add_le_add_right hTail _
  · intro v hv
    rw [hError]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hProfile _ ⟨v, hv, rfl⟩) _) _

open ScalarModel.Lab (Means Step pilotShift)
open QG.Scalar.Microscopic

open private labStock_Lp_error from QG.Scalar.Laboratory.Dials.LabCircleCommonStock
open private dialBoundary_sectors dialClockAmp_annular from QG.Scalar.Laboratory.Dials.DialPacketCore
open private dialInstalled_zero_range from QG.Scalar.Laboratory.Dials.LabDialSpectator
open private dialCappedSpace_image from QG.Scalar.Laboratory.Dials.LabCircleStrictGapStock
open private dialPrepared_of_columns from QG.Scalar.Laboratory.Dials.LabCircleSharpPreparation

local instance : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι} {O : Ordinary A}
  {m : ℕ} {F : Canonical.Spares.Frame O m}

/-- The fixed-cap stock can use quantitative errors on the original seeds
and profiles. Their squared distances to the inner zero-clock cut,
plus finite-selection slack, suffice for both spare preparations and
the reached probability-Haar bounds, with the given outer cap. -/
theorem InstalledDialModes.exists_sharp_prepared_pair_with_projection_budget
    (M : InstalledDialModes F r) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {d D R ε η ε₀ η₀ : ℝ} (hd : 0 ≤ d) (hGap : d < D)
    (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀) (hη : 0 ≤ η)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    (σ τ : Bool → State x.H) {L : Bool → ℝ} {y : Bool → Means ι}
    {g : Bool → List (Step ι)} {t : Bool → List (ℝ × ℝ)}
    (C : ∀ bit, Circle O (L bit) ε (y bit) (g bit) (t bit))
    (hw : ∀ bit, 0 < (C bit).weight r) (s : Bool → Preset)
    (hReset : ∀ bit, Canonical.Spares.reset F.toColumns 0 x.o (σ bit))
    (hSeed : ∀ bit j, pilotShift A (y bit) ((σ bit).vec j) ∈ range (T.V 0))
    (hPulse : ∀ bit j, (τ bit).vec j =
      ordinaryClockPulse T (C bit) (s bit)
        (zeroClockCoordinate T (pilotShift A (y bit) ((σ bit).vec j))))
    (hPrep : ∀ bit, (∑' j, ENNReal.ofReal
      (‖pilotShift A (y bit) ((σ bit).vec j) -
        zeroClockCapProjection T d (pilotShift A (y bit) ((σ bit).vec j))‖ ^ 2)) +
        ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hDated : ∀ z t, ‖profiles z t - zeroClockCapProjection T d (profiles z t)‖ ^ 2 +
      η₀ ^ 2 ≤ η ^ 2) :
    ∃ B : DialBank x r, B.f = M.f ∧ B.Q ≠ 0 ∧
      Canonical.Spares.disjointClock F B ∧
      (∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) ∧
      (∀ bit, Canonical.Spares.prepared F B (C bit) (s bit) (τ bit) (σ bit)) ∧
      (∀ z, let u := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖u - B.Q.compLp u‖ ≤ η) ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      (∀ s k v, x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
        x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
          x.θ.boundary.symmetry.mate (B.V s k v)) ∧
      ∀ s k v, B.V s k v = labUncompressedColumn (T.V 0)
        (fun l => T.V (occupiedClock (s, l) false)) k (B.Q v) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  obtain ⟨bank, hBank, _⟩ := M.vacuumDialBank
  have hL' (i : Clock r) : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp bank i))) (w.freeΦ (modeP (clockAmp bank i))) i := by
    simpa only [clockAmp, hBank] using hL i
  have hCore : ∃ P : DialPacketCore T M.f,
      P.space = (dialPhysicalPacketSpace x (clockAmp bank)).comap (T.V 0).toLinearMap := by
    rw [← hBank]
    exact dialPacketCore_of_ladders_with_space a S b hx T bank hL'
  obtain ⟨P, hP⟩ := hCore
  have hRange : range (T.V 0) =
      (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp bank) : Set x.H.E) := by
    rw [dialBoundary_sectors a S b hx]
    exact dialInstalled_zero_range a S b hx bank T hL'
  have hImage := dialCappedSpace_image P (clockAmp bank) hP hRange D
  have hBound (v : x.H.E) :
      Metric.infDist v (T.V 0 '' (P.cappedSpace D : Set T.rem.E)) ^ 2 ≤
        ‖v - zeroClockCapProjection T d v‖ ^ 2 := by
    rw [hImage, zeroClockCapProjection_error_sq]
    exact infDist_cappedPacketSpace_sq_le T hRange (dialClockAmp_annular bank) hGap v
  obtain ⟨e, _, hNorm, hVac⟩ := M.unitVacuum_in_zeroClock a S b hx T hL
  have heG : e ∈ closure (P.cappedSpace D : Set T.rem.E) := by
    apply (P.mem_closure_cappedSpace_iff D e).mpr
    rw [hImage]
    apply dialCappedPhysicalPacketSpace_closure_of_strictGap x (clockAmp bank)
      (dialClockAmp_annular bank) hGap _ _ (hVac d hd)
    change (T.V 0) e ∈ (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp bank) : Set x.H.E)
    rw [← hRange]
    exact mem_range_self e
  let u (b : Bool) (j : ℕ) := pilotShift A (y b) ((σ b).vec j)
  have hu (b : Bool) : HasSum (fun j => ‖u b j‖ ^ 2) 1 :=
    ((σ b).trace_one).congr_fun fun j => by
      change ‖pilotShift A (y b) ((σ b).vec j)‖ ^ 2 = ‖(σ b).vec j‖ ^ 2
      rw [(pilotShift A (y b)).norm_map]
  let E : Z × AddCircle (16 : ℝ) → x.H.E := fun q => profiles q.1 q.2
  have hE : Continuous E := (hProfiles.comp continuous_fst).eval continuous_snd
  obtain ⟨W, hWfin, hW, hNonzero, hResetBound, hProfileBound⟩ :=
    P.exists_slice_near_capped_distance D e hNorm heG u hu (isCompact_range hE) hε₀ hη₀
  let I := P.slice W (hW.trans (P.cappedSpace_le D))
  let B := I.toDialBank M.smooth M.distinct
  have hColumn := P.slice_toDialBank_column W (hW.trans (P.cappedSpace_le D)) M.smooth M.distinct
  have hZero (v : x.H.E) : B.Q v ∈ range (T.V 0) :=
    ⟨I.empty.toContinuousLinearMap.adjoint v, rfl⟩
  have hCap (v : x.H.E) : x.F.energy.P (Iic D) (B.Q v) = B.Q v :=
    P.cappedSpace_energy_fixed D (hW (I.empty.toContinuousLinearMap.adjoint v).property)
  obtain ⟨hSep, hSmall⟩ := M.forInstalledLowGram B rfl
  refine ⟨B, rfl, hNonzero, hSep, hSmall, ?_, ?_, hCap,
    M.columns_energyCutoff_at_radius B rfl hCap hradius, hColumn⟩
  · intro bit
    apply dialPrepared_of_columns B hZero hColumn (C bit) (hw bit) (s bit) (σ bit) (τ bit)
      (hReset bit) (hSeed bit) (hPulse bit)
    exact (hResetBound bit).trans
      ((add_le_add_left (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hBound (u bit j))) _).trans
        (hPrep bit))
  · intro z
    apply labStock_Lp_error _ B.Q (profiles z) hη
    intro t
    apply le_of_sq_le_sq _ hη
    have hp := hProfileBound (E (z, t)) (mem_range_self (z, t))
    exact hp.trans ((add_le_add_left (hBound (profiles z t)) _).trans (hDated z t))

end QG.Scalar.Laboratory
