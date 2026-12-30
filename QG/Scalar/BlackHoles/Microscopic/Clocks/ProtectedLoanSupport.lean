import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanReturn

/-! The old-image and radial vacancy reads for the protected loan return. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Scalar.Binding QG.Canonical.BindingRanges
open scoped BigOperators Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.ProtectedLoanReturn

open PhysicalClockFactor (Inputs PlacementInputs Q image)
open ProtectedColumns (tail)
open RadialEmissionBank (physicalLevels)
open private reached from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {F : Barrier}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
  {C δ : ℝ} {G : Housing M d R s₀ C δ} {W : Ports E t}
  {H : HousingTensor G} {P : PortBank W}
  {Src : RadialEmissionBank.PhysicalSources x} {Bank : RadialEmissionBank.FactorInputs Src}

/-- The target head projection alone controls the clock-image read in
occupied coordinates. -/
theorem clockImage_zero_of_target (A : Inputs Bank f) (v : x.H.E) (j : ℕ)
    (hv : (physicalLevels Src true).level 0 j v = 0) :
    (image A j).adjoint (f.occupied v) = 0 := by
  let Y := (physicalLevels Src true).level 0 j
  apply ext_inner_left ℂ
  intro u
  have hy : Y (image A j u) = image A j u := by
    rw [PhysicalClockFactor.image_apply]
    exact A.targetHead j u
  have ho : f.occupied (image A j u) = image A j u := by
    rw [← hy, A.occupiedTarget]
  rw [inner_zero_right, (image A j).adjoint_inner_right, ← ho,
    f.occupied.inner_map_map, ← hy,
    ← Y.adjoint_inner_right, ((physicalLevels Src true).projection 0 j).1.adjoint_eq, hv,
    inner_zero_right]

private theorem vacancy_inner_soft {I : Set ℝ} (V : Vacancy x I) {ζ : ℝ}
    {u v : x.H.E} (hu : V.reads u) (hv : soft x R ζ v) (hR : 0 < R)
    (hI : ∀ η ∈ I, ((2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) < η) :
    ⟪u, v⟫_ℂ = 0 := by
  apply (x.F.inner _ _).unique
  suffices h : ∀ n, sectorInner (x.F.wave n u) (x.F.wave n v) = 0 by
    simpa only [h] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  have strip {n : ℕ} (patch : Patch n) (hp : patch.wave x I u) :
      sectorInner (x.F.wave n u) (x.F.wave n v) = 0 := by
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hp, hv n] with k hk hs
    by_cases hc : 2 * ⌈loan ζ R⌉₊ < n ∨ ∃ i : Fin n, 3 * bandwidth R < frequency c (k i)
    · simp [hs hc]
    · push Not at hc
      have hcut : 0 ≤ 3 * bandwidth R := by unfold bandwidth; positivity
      have he : Body.energy c k ≤ ((2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) := by
        calc
          Body.energy c k ≤ ∑ _ : Fin n, (3 * bandwidth R) :=
            Finset.sum_le_sum fun i _ => hc.2 i
          _ = (n : ℝ) * (3 * bandwidth R) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc.1) hcut
      have hzero (σ : Spins n) : x.F.wave n u k σ = 0 := by
        by_contra hn
        exact (not_lt_of_ge he) (hI _ (hk σ hn).1)
      simp [hzero]
  intro n
  by_cases h5 : n = 5
  · subst n
    exact strip V.five hu.2.1
  by_cases h6 : n = 6
  · subst n
    exact strip V.six hu.2.2
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [hu.1 n h5 h6] with k hk
  simp [hk]

/-- Both physical radial banks are orthogonal to the full housing soft
sector at every depth. The bound is in the mass-unit energy label of the
vacancy read, with particle count and frequencies taken before installation. -/
theorem physical_level_zero_of_soft {ζ : ℝ} (hR : 0 < R)
    (hBudget : ((2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    {v : x.H.E} (hv : soft x R ζ v) (out : Bool) (k j : ℕ) :
    (physicalLevels Src out).level k j v = 0 := by
  let D := (physicalLevels Src out).level k j
  have hp : D.adjoint = D := ((physicalLevels Src out).projection k j).1.adjoint_eq
  apply ext_inner_left ℂ
  intro u
  change ⟪u, D v⟫_ℂ = ⟪u, 0⟫_ℂ
  rw [inner_zero_right, ← hp, D.adjoint_inner_right]
  apply vacancy_inner_soft (EmissionBanks.depthPatch x (out, j) k)
    (RadialEmissionBank.physicalLevel_reads Src out k j u) hv hR
  intro η hη
  have hPrice : 1 < emissionPrice out j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    cases out <;> simp only [emissionPrice, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  exact hBudget.trans_lt (hPrice.trans_le hη.1)

private theorem housing_soft (v : H.modes.E) : soft x R d.ζ (H.softIso v) := by
  have h : H.softIso v ∈ Set.range H.softIso := ⟨v, rfl⟩
  rwa [H.softSpace] at h

/-- The adjoint of the mounted read, restricted to the actual soft
factor, installs the matched armed parked columns. -/
def matchedParkedInstall (e : E.kit.equipment.E) (he : ‖e‖ = 1) :
    Between H.modes E.kit.H :=
  (mountedReturn H P e he).adjoint.comp H.softIso.toContinuousLinearMap

theorem matchedParkedInstall_column (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (a : JointColumn H P) (ha : a.armed = true) (hp : a.level = some (parked d R s₀))
    (hm : e = E.extras.pair (P.sector true true a.number a.rest) a.rotor) :
    matchedParkedInstall (H := H) (P := P) e he a.soft = a.vector := by
  rw [matchedParkedInstall, comp_apply, mountedReturn_adjoint]
  change QG.Scalar.Records.returnGate H P (equipmentInstall E e he (x.J (H.softIso a.soft))) = a.vector
  have hRet : QG.Scalar.Records.returnGate H P a.vector =
      equipmentInstall E e he (x.J (H.softIso a.soft)) := by
    rw [QG.Scalar.Records.returnGate_apply, ← QG.Scalar.Records.returnedColumn_vector,
      show QG.Scalar.Records.returnedColumn a = {a with level := none} by
        simp [QG.Scalar.Records.returnedColumn, ha, hp], equipmentInstall_apply,
      JointColumn.vector, JointColumn.field, hm]
    simp [ha, loanUp]
  rw [← hRet, returnGate_involutive]

theorem matchedParkedInstall_adjoint (e : E.kit.equipment.E) (he : ‖e‖ = 1) :
    (matchedParkedInstall (H := H) (P := P) e he).adjoint =
      H.softIso.toContinuousLinearMap.adjoint.comp (mountedReturn H P e he) := by
  rw [matchedParkedInstall, adjoint_comp, adjoint_adjoint]

/-- The matched component of a mounted return belongs to the original
housing soft range. The residual is taken after the actual equipment read. -/
def mountedReturnResidual (e : E.kit.equipment.E) (he : ‖e‖ = 1) (u : E.kit.H.E) : x.H.E :=
  mountedReturn H P e he u - H.softIso ((matchedParkedInstall (H := H) (P := P) e he).adjoint u)

theorem mountedReturnResidual_orthogonal (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (u : E.kit.H.E) (v : H.modes.E) :
    ⟪H.softIso v, mountedReturnResidual (H := H) (P := P) e he u⟫_ℂ = 0 := by
  rw [mountedReturnResidual, matchedParkedInstall_adjoint, comp_apply, inner_sub_right,
    H.softIso.inner_map_map]
  exact sub_eq_zero.mpr (H.softIso.toContinuousLinearMap.adjoint_inner_right v _).symm

theorem physical_level_mountedReturn (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (u : E.kit.H.E) (out : Bool) (k j : ℕ) :
    (physicalLevels Src out).level k j (mountedReturn H P e he u) =
      (physicalLevels Src out).level k j (mountedReturnResidual (H := H) (P := P) e he u) := by
  rw [mountedReturnResidual, map_sub, physical_level_zero_of_soft hR hBudget (housing_soft _), sub_zero]

/-- A literal matched parked column has zero read in each radial bank. -/
theorem physical_level_parked (e : E.kit.equipment.E) (he : ‖e‖ = 1)
    (hR : 0 < R) (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (a : JointColumn H P) (ha : a.armed = true) (hp : a.level = some (parked d R s₀))
    (hm : e = E.extras.pair (P.sector true true a.number a.rest) a.rotor)
    (out : Bool) (k j : ℕ) :
    (physicalLevels Src out).level k j (mountedReturn H P e he a.vector) = 0 := by
  rw [mountedReturn_parked_matched e he a ha hp hm]
  exact physical_level_zero_of_soft hR hBudget (housing_soft _) out k j

section Reached

variable {w : Field x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]
  (S : OnInputs a) (i l : Bool) (ε : ℝ)
  {T : QG.Canonical.BH.IdleLaw.Table B} (A : Inputs Bank f) (L : PlacementInputs A M T)

/-- A bounded read killing each original dyad preimage kills the whole
strongly summed old image. The read of the complement is the full read. -/
private theorem read_complement (D : Op x.H)
    (hD : ∀ j v, D (f.occupied.symm (Q A j v)) = 0) (v : x.H.E) :
    D (v - L.oldImage.image v) = D v := by
  have hs := ((L.oldImage.original (f.occupied v)).mapL
    (unitaryOp f.occupied.symm)).mapL D
  change HasSum (fun j => D (f.occupied.symm (Q A j (f.occupied v))))
    (D (f.occupied.symm (f.occupied (L.oldImage.image (f.occupied.symm (f.occupied v)))))) at hs
  simp only [LinearIsometryEquiv.symm_apply_apply, hD] at hs
  rw [map_sub, hs.unique hasSum_zero, sub_zero]

theorem source_level_complement (v : x.H.E) (k : ℕ) (j : ℕ × Bool) :
    Bank.source.level k j (v - L.oldImage.image v) = Bank.source.level k j v :=
  read_complement A L _ (fun h u => A.originalSource h k j u) v

theorem target_level_complement (v : x.H.E) (k j : ℕ) :
    (physicalLevels Src true).level k j (v - L.oldImage.image v) =
      (physicalLevels Src true).level k j v :=
  read_complement A L _ (fun h u => A.originalTarget h k j u) v

/-- The support contract is equivalent to the original age condition and
the source and target reads on the full tested return. -/
theorem successfulSupport_iff_full_levels :
    SuccessfulSupport (R := R) S i l ε A L ↔
      ∀ z : (ReachedCarrier (a := a) (R := R)).E,
        let v := successfulReturn (R := R) S i l ε z
        (∀ j, tail A T j (f.occupied (L.oldImage.image v)) = 0) ∧
        (∀ k j, Bank.source.level k j v = 0) ∧
        (∀ k j, (physicalLevels Src true).level k j v = 0) := by
  constructor
  · intro h z
    obtain ⟨ha, _, hs, ht⟩ := h z
    refine ⟨ha, fun k j => ?_, fun k j => ?_⟩
    · rw [← source_level_complement A L _ k j]
      exact hs k j
    · rw [← target_level_complement A L _ k j]
      exact ht k j
  · intro h z
    obtain ⟨ha, hs, ht⟩ := h z
    refine ⟨ha, fun j => clockImage_zero_of_target A _ j ?_, fun k j => ?_, fun k j => ?_⟩
    · rw [target_level_complement A L]
      exact ht 0 j
    · rw [source_level_complement A L]
      exact hs k j
    · rw [target_level_complement A L]
      exact ht k j

variable (e : E.kit.equipment.E) (he : ‖e‖ = 1)
  (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)

set_option maxHeartbeats 1000000 in
/-- The calibration compares the original reached pairing on the matched
parked component and also compares the two off-soft reads. A component of
the kept kit vector in the kernel of the mounted read is allowed. -/
theorem calibratedReturn_iff_parked_pairing_and_residual :
    CalibratedReturn (H := H) (P := P) e he S i l ε put ↔
      (∀ (z : (ReachedCarrier (a := a) (R := R)).E) (v : H.modes.E),
        ⟪matchedParkedInstall (H := H) (P := P) e he v, put (success i l ε z)⟫_ℂ =
          ⟪reached (R := R) S (H.softIso v), success i l ε z⟫_ℂ) ∧
      (∀ z : (ReachedCarrier (a := a) (R := R)).E,
        let y := successfulReturn (R := R) S i l ε z
        mountedReturnResidual (H := H) (P := P) e he (put (success i l ε z)) =
          y - H.softIso (H.softIso.toContinuousLinearMap.adjoint y)) := by
  let D := matchedParkedInstall (H := H) (P := P) e he
  have hLeft (z : (ReachedCarrier (a := a) (R := R)).E) (v : H.modes.E) :
      ⟪D v, put (success i l ε z)⟫_ℂ =
        ⟪v, H.softIso.toContinuousLinearMap.adjoint
          (mountedReturn H P e he (put (success i l ε z)))⟫_ℂ := by
    rw [← D.adjoint_inner_right, show D.adjoint =
      H.softIso.toContinuousLinearMap.adjoint.comp (mountedReturn H P e he)
      from matchedParkedInstall_adjoint e he, comp_apply]
  have hRight (z : (ReachedCarrier (a := a) (R := R)).E) (v : H.modes.E) :
      ⟪reached (R := R) S (H.softIso v), success i l ε z⟫_ℂ =
        ⟪v, H.softIso.toContinuousLinearMap.adjoint
          (successfulReturn (R := R) S i l ε z)⟫_ℂ := by
    rw [show successfulReturn (R := R) S i l ε =
      (reached (R := R) S).toContinuousLinearMap.adjoint.comp (success i l ε)
      from ReachedStoppedCriterion.successfulAnalysis_adjoint (R := R) S,
      comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    rfl
  constructor
  · intro h
    refine ⟨fun z v => ?_, fun z => ?_⟩
    · rw [hLeft, hRight, h z]
    · dsimp only [mountedReturnResidual]
      rw [matchedParkedInstall_adjoint, comp_apply, h z]
  · rintro ⟨hPair, hRes⟩ z
    have hSoft :
        H.softIso.toContinuousLinearMap.adjoint (mountedReturn H P e he (put (success i l ε z))) =
          H.softIso.toContinuousLinearMap.adjoint (successfulReturn (R := R) S i l ε z) := by
      apply ext_inner_left ℂ
      intro v
      rw [← hLeft, ← hRight]
      exact hPair z v
    have heq := hRes z
    dsimp only [mountedReturnResidual] at heq
    rw [matchedParkedInstall_adjoint, comp_apply, hSoft] at heq
    exact sub_left_injective heq

set_option maxHeartbeats 1000000 in
/-- The mounted support supplier uses the exact original age cut. The
admitted read remains on the full mounted return. The two physical bank
reads only need to be checked on its off-soft residual. -/
theorem successfulSupport_of_mounted_margin
    (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (bad : ℕ → Set PhysicalClockFactor.Label) (hBad : ∀ j, MeasurableSet (bad j))
    {κ : ℝ} (hR : 1 ≤ R) (hκ : 2 ≤ κ * R^2)
    (hAge : ∀ j y, y ∉ bad j → r y.1.1 ≤ 4 * R ∧ y.2 + κ * R^3 < IdleLaw.opens y.1)
    (hOld : ∀ z j, (A.resolution j).P (bad j)
      (Q A j (f.occupied (L.oldImage.image (successfulReturn (R := R) S i l ε z)))) = 0)
    (hBudget : ((2 * ⌈loan d.ζ R⌉₊ : ℕ) : ℝ) * (3 * bandwidth R) ≤ 1)
    (hAdmitted : ∀ z k j, Bank.source.level k (j, true)
      (mountedReturn H P e he (put (success i l ε z))) = 0)
    (hResidual : ∀ z out k j, (physicalLevels Src out).level k j
      (mountedReturnResidual (H := H) (P := P) e he (put (success i l ε z))) = 0) :
    SuccessfulSupport (R := R) S i l ε A L := by
  apply (successfulSupport_iff_full_levels S i l ε A L).mpr
  intro z
  refine ⟨fun j => ?_, ?_, ?_⟩
  · exact ReachedStoppedCriterion.activation_tail_zero_of_supported_age (T := T) A j _
      (hBad j) hR hκ (hAge j) (hOld z j)
  · rintro k ⟨j, side⟩
    rw [← hCal z]
    cases side
    · rw [Bank.defectLevel, physical_level_mountedReturn e he (zero_lt_one.trans_le hR) hBudget]
      exact hResidual z false k j
    · exact hAdmitted z k j
  · intro k j
    rw [← hCal z, physical_level_mountedReturn e he (zero_lt_one.trans_le hR) hBudget]
    exact hResidual z true k j

end Reached

end QG.Scalar.Microscopic.ProtectedLoanReturn
