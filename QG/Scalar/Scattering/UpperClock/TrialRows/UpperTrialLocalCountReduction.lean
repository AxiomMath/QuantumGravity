import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedCellPosition
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly
import QG.Scalar.Scattering.Reserves.PhysicalAxialCuts
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountMass

/-! Frozen count projections on a single active fine decision. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open FixedSpectrumAssembly (restrictOp restrictOp_projection coordinates_restrictOp)
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_commutes)
open private TrialShellBounds.shell_mul_energyCut_zero from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
open private jointEvent_empty jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private coarseFreeEnergy_selfAdjoint coarseSpatialCut_measurable from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseFreeEnergy_commutes_of_events from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private shellRowBoundary from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly

/-- Compress before checking count conservation. A dyad with lower endpoint
strictly above the compression cap contributes zero by its physical support. -/
theorem TrialShellBounds.compression_commutes_local {H : Hilbert} {S : Spectrum H}
    {C : ℕ → Op H} {a ζ : ℝ} (G : TrialShellBounds S C a ζ) {Q : Op H} (L : ℝ)
    (hFree : Commute (S.P (Iic L)) Q)
    (hLocal : ∀ k, a * (2 : ℝ)^k / 2 ≤ L → Commute (C k) Q) :
    Commute (G.compression L) Q := by
  unfold TrialShellBounds.compression
  apply Commute.sum_left
  intro k _
  by_cases hk : a * (2 : ℝ)^k / 2 ≤ L
  · exact (hFree.mul_left (hLocal k hk)).mul_left hFree
  · rw [mul_assoc, TrialShellBounds.shell_mul_energyCut_zero G (lt_of_not_ge hk), mul_zero]
    exact Commute.zero_left _

/-- Reduction of the two marginals implies reduction of all product Borel events. -/
private theorem productEvent_commutes_of_marginals {H : Hilbert}
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (S : Spectral H (X × Y)) (Q : Op H)
    (hFirst : ∀ U : Set X, MeasurableSet U → Commute Q (S.P (Prod.fst ⁻¹' U)))
    (hSecond : ∀ V : Set Y, MeasurableSet V → Commute Q (S.P (Prod.snd ⁻¹' V)))
    {D : Set (X × Y)} (hD : MeasurableSet D) : Commute Q (S.P D) := by
  induction D, hD using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => rw [jointEvent_empty]; exact Commute.zero_right _
  | basic _ h =>
    obtain ⟨U, hU, V, hV, rfl⟩ := h
    change Commute Q (S.P (U ×ˢ V))
    rw [show U ×ˢ V = (Prod.fst ⁻¹' U) ∩ (Prod.snd ⁻¹' V) from rfl,
      S.inter _ _ (measurable_fst hU) (measurable_snd hV)]
    exact (hFirst U hU).mul_right (hSecond V hV)
  | compl D hD hQD =>
    rw [jointEvent_compl S hD]
    exact (Commute.one_right Q).sub_right hQD
  | iUnion D hd hD hQD =>
    apply ContinuousLinearMap.ext
    intro v
    change Q (S.P (⋃ i, D i) v) = S.P (⋃ i, D i) (Q v)
    refine HasSum.unique ?_ (S.add D hD hd (Q v))
    apply ((S.add D hD hd v).mapL Q).congr_fun
    intro i
    exact (DFunLike.congr_fun (hQD i).eq v).symm

variable {c : Constants} (x : Realized c)

theorem frozenTrialCount_isStarProjection {V : Set Space3} (hV : MeasurableSet V) (p : ℕ) :
    IsStarProjection ((trialActiveCountSpectrum x.F hV).P {p}) := by
  let S := trialActiveCountSpectrum x.F hV
  have hp := measurableSet_singleton p
  refine ⟨?_, S.symm _ hp⟩
  change S.P {p} * S.P {p} = S.P {p}
  rw [← S.inter _ _ hp hp, inter_self]

/-- Frozen count and free joint charge are multiplication by indicators
in the same original Fock sector coordinates. -/
theorem frozenTrialCount_commutes_charge {V : Set Space3} (hV : MeasurableSet V) (p : ℕ)
    {B : Set Four} (hB : MeasurableSet B) :
    Commute ((trialActiveCountSpectrum x.F hV).P {p}) (x.F.charge.P B) := by
  let Q := (trialActiveCountSpectrum x.F hV).P {p}
  apply ContinuousLinearMap.ext
  intro v
  show Q (x.F.charge.P B v) = x.F.charge.P B (Q v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [trialActiveCountSpectrum_wave x.F hV n p (x.F.charge.P B v),
    trialActiveCountSpectrum_wave x.F hV n p v, x.F.particles B hB n v,
    x.F.particles B hB n (Q v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  by_cases hk : k ∈ trialActiveCountEvent V n p
  · simp only [indicator_of_mem hk] at h₂ ⊢
    rw [h₂, h₃]
  · simp only [indicator_of_notMem hk] at h₂ ⊢
    rw [h₂, ite_self]

variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

/-- The physical active region is another multiplication by an indicator,
so freezing a count band does not change the active region. -/
theorem frozenTrialCount_commutes_active {V : Set Space3} (hV : MeasurableSet V) (p : ℕ) :
    Commute ((trialActiveCountSpectrum x.F hV).P {p}) A.active := by
  let Q := (trialActiveCountSpectrum x.F hV).P {p}
  apply ContinuousLinearMap.ext
  intro v
  show Q (A.active v) = A.active (Q v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [trialActiveCountSpectrum_wave x.F hV n p (A.active v),
    trialActiveCountSpectrum_wave x.F hV n p v, A.wave n v, A.wave n (Q v)]
    with k h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  by_cases hk : k ∈ trialActiveCountEvent V n p
  · simp only [indicator_of_mem hk] at h₂ ⊢
    rw [h₂, h₃]
  · simp only [indicator_of_notMem hk] at h₂ ⊢
    rw [h₂, ite_self]

/-- A single physical coarse boundary uses only the dyads below its own
two-sided compression cap. -/
theorem coarseRoundedShellTrialCut_commutes_local {r ζ b : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ζ) (hb : 0 < b) (s : ℝ) (Q : Op x.H)
    (hQ : IsStarProjection Q)
    (hEnergy : ∀ U : Set ℝ, MeasurableSet U → Commute Q (x.F.energy.P U))
    (hSpatial : Commute Q (coarseSpatialCut x b))
    (hLocal : ∀ k, r * (2 : ℝ)^k / 2 ≤ 32*b → Commute (C k) Q) :
    Commute (coarseRoundedTrialCut x hb (G.compression_selfAdjoint (32*b)) s) Q :=
  coarseRoundedTrialCut_commutes_class x hb _ s Q hQ
    (G.compression_commutes_local (32*b) (hEnergy _ measurableSet_Iic).symm hLocal)
    (coarseFreeEnergy_commutes_of_events x hb Q hEnergy)
    (hEnergy _ measurableSet_Iio).symm (hEnergy _ measurableSet_Ico).symm hSpatial.symm

/-- The assigned row is the difference of its two incident rounded
coarse cuts, with just the upper cut at the initial row. -/
theorem coarseTrialRow_commutes_incident {H : Hilbert} (K : ℕ → Op H) (Q : Op H)
    (i : ℕ) (hUpper : Commute (K i) Q)
    (hLower : ∀ k, i = k + 1 → Commute (K k) Q) :
    Commute (coarseTrialRow K i) Q := by
  cases i with
  | zero => exact hUpper
  | succ k => exact hUpper.sub_left (hLower k rfl)

/-- Second compression and both Gram columns only need count reduction at
the assigned row and at its own finite compression cap. -/
theorem shellSecondTrialRow_commutes_local {r ζ : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ζ) (F : FixedRowHilbertSum x.H)
    (q : ℕ → ℝ) (hq : ∀ i, 0 < q i) (s : ℕ → ℝ) (i : ℕ) (Q : Op x.H)
    (hQ : IsStarProjection Q) (hRowQ : Commute (F.projection (some i)) Q)
    (hEnergy : ∀ U : Set ℝ, MeasurableSet U → Commute Q (x.F.energy.P U))
    (hLocal : ∀ k, r * (2 : ℝ)^k / 2 ≤ 32 * q i → Commute (C k) Q) :
    Commute (shellSecondTrialRow x G F q hq s (some i))
      (restrictOp F Q (some i) hRowQ) := by
  unfold shellSecondTrialRow
  exact secondTrialRowOperator_commutes F (some i)
    (coarseFreeEnergy_selfAdjoint x (hq i)) (G.compression_selfAdjoint (32 * q i)) (s i)
    hQ.isSelfAdjoint hRowQ (coarseFreeEnergy_commutes_of_events x (hq i) Q hEnergy)
    (G.compression_commutes_local (32*q i) (hEnergy _ measurableSet_Iic).symm hLocal)

open CellReserve (Blocks)
open UpperClock (fittedCell)

/-- The active fine decision lies on one coarse row. Equality on that
component gives ambient commutation without any hypothesis on other rows. -/
theorem roundedTrial_fittedCell_active_commutes_onCoarseRow {M : RadialDelay.UpperMesh}
    (B : Blocks M) (hFloor : 4 / c.mass ≤ B.Eres)
    (F : FixedRowHilbertSum x.H) (hFixed : F.fixed = 1) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four)
    (hRow : ∀ i, coarseSpatialCut x (trialPhysicalCoarseEdge c B i) * F.row i = F.row i)
    (hSpatial : ∀ U : Set Space3, MeasurableSet U →
      E.P (Prod.snd ⁻¹' U) = x.F.charge.P (Prod.snd ⁻¹' U))
    (hActive : ∀ U, MeasurableSet U → Commute A.active (E.P U))
    (hCoordinates : ∀ i : ℕ, ∀ U, MeasurableSet U → ∀ v,
      F.coordinates (E.P U (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge (trialPhysicalCoarseEdge c B) i ⁻¹' U)
          (F.coordinates (A.active v) (some i)))
    (j : ℕ) (Q : Op x.H) (hQA : Commute Q A.active)
    (hRowQ : Commute (F.projection (some (B.block j))) Q)
    (hReduce : ∀ U, MeasurableSet U →
      Commute (restrictOp F Q (some (B.block j)) hRowQ) ((R (some (B.block j))).P U)) :
    Commute Q (fittedCell E M j * A.active) := by
  let i := B.block j
  let K := fittedCell E M j * A.active
  let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hD : MeasurableSet D := ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  have hPlace : F.row i * K = K :=
    roundedTrial_fittedCell_coarseRow x A B hFloor F hFixed E R hRow hSpatial hActive hCoordinates j
  apply ContinuousLinearMap.ext
  intro v
  show Q (K v) = K (Q v)
  have hEqual : F.coordinates (Q (K v)) (some i) = F.coordinates (K (Q v)) (some i) := by
    rw [coordinates_restrictOp F Q (some i) hRowQ]
    change restrictOp F Q (some i) hRowQ (F.coordinates (E.P D (A.active v)) (some i)) =
      F.coordinates (E.P D (A.active (Q v))) (some i)
    rw [hCoordinates i D hD v, hCoordinates i D hD (Q v)]
    rw [← show Q (A.active v) = A.active (Q v) from DFunLike.congr_fun hQA.eq v,
      coordinates_restrictOp F Q (some i) hRowQ]
    exact DFunLike.congr_fun (hReduce _ (measurable_coarseRowTrialCharge _ _ hD)).eq _
  calc
    Q (K v) = Q (F.row i (K v)) := congrArg Q (DFunLike.congr_fun hPlace v).symm
    _ = F.row i (Q (K v)) := (DFunLike.congr_fun hRowQ.eq (K v)).symm
    _ = F.row i (K (Q v)) := by simpa only [F.coordinates_some] using congrArg Subtype.val hEqual
    _ = K (Q v) := DFunLike.congr_fun hPlace (Q v)

/-- A fixed fine cell uses the same rounded spectrum and the same second
operator as the shell construction. The only Wick reductions needed are
those below the upper incident boundary's finite compression cap. -/
theorem roundedShell_fittedCell_commutes_local {M : RadialDelay.UpperMesh}
    (B : Blocks M) (hFloor : 4 / c.mass ≤ B.Eres)
    {r ζ : ℝ} {C : ℕ → Op x.H} (G : TrialShellBounds x.F.energy C r ζ)
    (F : FixedRowHilbertSum x.H) (hFixed : F.fixed = 1) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four)
    (s₀ s₁ : ℕ → ℝ) (hq : ∀ i, 0 < trialPhysicalCoarseEdge c B i)
    (hRows : F.row = coarseTrialRow (fun i =>
      coarseRoundedTrialCut x (hq i)
        (G.compression_selfAdjoint (32 * trialPhysicalCoarseEdge c B i)) (s₀ i)))
    (hRowSpatial : ∀ i, coarseSpatialCut x (trialPhysicalCoarseEdge c B i) * F.row i = F.row i)
    (hSpatial : ∀ U : Set Space3, MeasurableSet U →
      E.P (Prod.snd ⁻¹' U) = x.F.charge.P (Prod.snd ⁻¹' U))
    (hActive : ∀ U, MeasurableSet U → Commute A.active (E.P U))
    (hOutside : ∀ U, MeasurableSet U → E.P U * (1 - A.active) = x.F.charge.P U * (1 - A.active))
    (hCoordinates : ∀ i : ℕ, ∀ U, MeasurableSet U → ∀ v,
      F.coordinates (E.P U (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge (trialPhysicalCoarseEdge c B) i ⁻¹' U)
          (F.coordinates (A.active v) (some i)))
    (j : ℕ)
    (hEnergyRow : ∀ U, MeasurableSet U → (R (some (B.block j))).P (Prod.fst ⁻¹' U) =
      (boundedSpectrum (shellSecondTrialRow x G F (trialPhysicalCoarseEdge c B) hq s₁
        (some (B.block j))) (shellSecondTrialRow_selfAdjoint x G F (trialPhysicalCoarseEdge c B) hq s₁
          (some (B.block j)))).P U)
    (hSpatialRow : ∀ U : Set Space3, MeasurableSet U →
      ∃ h : Commute (F.projection (some (B.block j))) (x.F.charge.P (Prod.snd ⁻¹' U)),
        (R (some (B.block j))).P (Prod.snd ⁻¹' U) =
          restrictOp F (x.F.charge.P (Prod.snd ⁻¹' U)) (some (B.block j)) h)
    (Q : Op x.H) (hQ : IsStarProjection Q) (hQA : Commute Q A.active)
    (hCharge : ∀ U : Set Four, MeasurableSet U → Commute Q (x.F.charge.P U))
    (hLocal : ∀ k, r * (2 : ℝ)^k / 2 ≤ 32 * trialPhysicalCoarseEdge c B (B.block j) →
      Commute (C k) Q) :
    Commute Q (fittedCell E M j * A.active) ∧ Commute Q (fittedCell E M j) := by
  let i := B.block j
  let q := trialPhysicalCoarseEdge c B
  let K := fun k => coarseRoundedTrialCut x (hq k) (G.compression_selfAdjoint (32*q k)) (s₀ k)
  have hEnergy (U : Set ℝ) (hU : MeasurableSet U) : Commute Q (x.F.energy.P U) := by
    rw [x.F.totalEnergy U hU]
    exact hCharge _ (measurable_fst hU)
  obtain ⟨_, hMono, _, _, _, _⟩ := trialPhysicalCoarseEdge_spec c B hFloor
  have hBoundary (k : ℕ) (hk : k ≤ i) : Commute (K k) Q :=
    coarseRoundedShellTrialCut_commutes_local x G (hq k) (s₀ k) Q hQ hEnergy
      (hCharge _ (coarseSpatialCut_measurable (q k)))
      (fun l hl => hLocal l (hl.trans (mul_le_mul_of_nonneg_left (hMono hk) (by norm_num))))
  have hRowQ : Commute (F.projection (some i)) Q := by
    change Commute (F.row i) Q
    rw [hRows]
    exact coarseTrialRow_commutes_incident K Q i (hBoundary i le_rfl)
      (fun k hk => hBoundary k (by omega))
  have hT := shellSecondTrialRow_commutes_local x G F q hq s₁ i Q hQ hRowQ hEnergy hLocal
  let Qᵢ := restrictOp F Q (some i) hRowQ
  have hQᵢ := restrictOp_projection F Q hQ (some i) hRowQ
  have hReduce (U : Set Four) (hU : MeasurableSet U) : Commute Qᵢ ((R (some i)).P U) := by
    apply productEvent_commutes_of_marginals (R (some i)) Qᵢ _ _ hU
    · intro V hV
      rw [hEnergyRow V hV]
      exact (boundedSpectrum_commutes _ _ Qᵢ hQᵢ hT hV).symm
    · intro V hV
      obtain ⟨_, hV⟩ := hSpatialRow V hV
      rw [hV]
      apply ContinuousLinearMap.ext
      intro v
      apply Subtype.ext
      exact DFunLike.congr_fun (hCharge _ (measurable_snd ‹MeasurableSet V›)).eq v.val
  have hLocalActive := roundedTrial_fittedCell_active_commutes_onCoarseRow x A B hFloor
    F hFixed E R hRowSpatial hSpatial hActive hCoordinates j Q hQA hRowQ hReduce
  refine ⟨hLocalActive, ?_⟩
  let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hD : MeasurableSet D := ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  have hSplit : fittedCell E M j = fittedCell E M j * A.active + x.F.charge.P D * (1 - A.active) := by
    rw [← hOutside D hD]
    change E.P D = E.P D * A.active + E.P D * (1 - A.active)
    rw [← mul_add, add_sub_cancel, mul_one]
  rw [hSplit]
  exact hLocalActive.add_right ((hCharge D hD).mul_right ((Commute.one_right _).sub_right hQA))

end QG.Scalar.Scattering
