import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalCountReduction

/-! A shell multiplier reduces the actual rounded fine event using the
already exported active-coordinate law. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open CellReserve (Blocks)
open UpperClock (fittedCell)
open FixedSpectrumAssembly (restrictOp restrictOp_projection coordinates_restrictOp)
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_commutes)
open private productEvent_commutes_of_marginals from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalCountReduction
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private coarseRowTrialCharge_snd from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedSpectrum
open private coarseSpatialCut_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

private theorem shellMultiplier_commutes_charge (Q : Op x.H) (classes : ∀ n, Set (Shell n))
    (hWave : ∀ n v, x.F.wave n (Q v) =ᵐ[volume] fun k =>
      if k ∈ classes n then x.F.wave n v k else 0)
    {U : Set Four} (hU : MeasurableSet U) : Commute Q (x.F.charge.P U) := by
  apply ContinuousLinearMap.ext
  intro v
  show Q (x.F.charge.P U v) = x.F.charge.P U (Q v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [hWave n (x.F.charge.P U v), hWave n v, x.F.particles U hU n v,
    x.F.particles U hU n (Q v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  split_ifs <;> rfl

theorem shellMultiplier_commutes_active (Q : Op x.H) (classes : ∀ n, Set (Shell n))
    (hWave : ∀ n v, x.F.wave n (Q v) =ᵐ[volume] fun k =>
      if k ∈ classes n then x.F.wave n v k else 0) : Commute Q A.active := by
  apply ContinuousLinearMap.ext
  intro v
  show Q (A.active v) = A.active (Q v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [hWave n (A.active v), hWave n v, A.wave n v, A.wave n (Q v)]
    with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  split_ifs <;> rfl

private theorem coordinates_of_rowVector (F : FixedRowHilbertSum x.H) (i : Option ℕ)
    (u : (F.block i).E) : F.coordinates u.val i = u := by
  apply Subtype.ext
  rw [F.coordinates_apply]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact DFunLike.congr_fun (F.isStarProjection i).isIdempotentElem.eq v

/-- The exported spatial marginal and active-coordinate identity determine
the joint spatial event on the active row. There is no premise on its
restriction to vectors outside the active part of that row. -/
private theorem activeRow_spatialClass_commutes
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four) (q : ℕ → ℝ) (i : ℕ)
    (hSpatial : ∀ U : Set Space3, MeasurableSet U →
      E.P (Prod.snd ⁻¹' U) = x.F.charge.P (Prod.snd ⁻¹' U))
    (hCoordinates : ∀ U, MeasurableSet U → ∀ v,
      F.coordinates (E.P U (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge q i ⁻¹' U) (F.coordinates (A.active v) (some i)))
    (hRowA : Commute (F.projection (some i)) A.active)
    (Q : Op x.H) (hRowQ : Commute (F.projection (some i)) Q) (hQA : Commute Q A.active)
    (hCharge : ∀ U : Set Four, MeasurableSet U → Commute Q (x.F.charge.P U))
    {U : Set Space3} (hU : MeasurableSet U) :
    Commute (restrictOp F Q (some i) hRowQ * restrictOp F A.active (some i) hRowA)
      ((R (some i)).P (Prod.snd ⁻¹' U)) := by
  let P := restrictOp F A.active (some i) hRowA
  let L := restrictOp F Q (some i) hRowQ
  let D : Set Four := Prod.snd ⁻¹' U
  let V := (R (some i)).P D
  let X := x.F.charge.P D
  have hD : MeasurableSet D := measurable_snd hU
  have hP : IsStarProjection P :=
    restrictOp_projection F A.active ⟨A.projection.2, A.projection.1⟩ (some i) hRowA
  have hV : IsSelfAdjoint V := (R (some i)).symm D hD
  have hPre : coarseRowTrialCharge q i ⁻¹' D = D := by
    ext p
    simp only [D, mem_preimage, coarseRowTrialCharge_snd]
  have hVX (u : (F.block (some i)).E) :
      V (P u) = F.coordinates (X (A.active u.val)) (some i) := by
    have h := hCoordinates D hD u.val
    rw [hSpatial U hU, hPre, coordinates_restrictOp F A.active (some i) hRowA,
      coordinates_of_rowVector x F (some i) u] at h
    exact h.symm
  have hAP (v : x.H.E) : A.active (A.active v) = A.active v :=
    DFunLike.congr_fun A.projection.2 v
  have hStable : P * (V * P) = V * P := by
    apply ContinuousLinearMap.ext
    intro u
    change P (V (P u)) = V (P u)
    rw [hVX, ← coordinates_restrictOp F A.active (some i) hRowA]
    rw [show A.active (X (A.active u.val)) = X (A.active u.val) from
      (DFunLike.congr_fun (active_commutes_charge x A hD).eq (A.active u.val)).trans (congrArg X (hAP u.val))]
  have hPV : Commute P V := by
    have hStar := congrArg star hStable
    simp only [star_mul, hP.isSelfAdjoint.star_eq, hV.star_eq] at hStar
    exact hStar.symm.trans (by simpa only [mul_assoc] using hStable)
  have hLVP : L * (V * P) = V * (L * P) := by
    apply ContinuousLinearMap.ext
    intro u
    have hLP : Commute L P := by
      apply ContinuousLinearMap.ext
      intro w
      apply Subtype.ext
      exact DFunLike.congr_fun hQA.eq w.val
    change L (V (P u)) = V (L (P u))
    have hLu : L (P u) = P (L u) := DFunLike.congr_fun hLP.eq u
    rw [hLu, hVX, hVX, ← coordinates_restrictOp F Q (some i) hRowQ]
    have hX : Q (X (A.active u.val)) = X (A.active (L u).val) := by
      change Q (X (A.active u.val)) = X (A.active (Q u.val))
      calc
        _ = X (Q (A.active u.val)) := DFunLike.congr_fun (hCharge D hD).eq (A.active u.val)
        _ = _ := congrArg X (DFunLike.congr_fun hQA.eq u.val)
    rw [hX]
  change Commute (L * P) V
  calc
    (L * P) * V = L * (V * P) := by rw [mul_assoc, hPV.eq]
    _ = V * (L * P) := hLVP

/-- The local shell reduction for an arbitrary physical multiplier class.
For the rounded block joint spectrum this consumes the exported energy
marginal and active-coordinate identity. -/
theorem roundedShell_fittedCell_commutes_of_shellMultiplier {M : RadialDelay.UpperMesh}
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
    (Q : Op x.H) (hQ : IsStarProjection Q) (classes : ∀ n, Set (Shell n))
    (hWave : ∀ n v, x.F.wave n (Q v) =ᵐ[volume] fun k =>
      if k ∈ classes n then x.F.wave n v k else 0)
    (hLocalActive : ∀ k, r * (2 : ℝ)^k / 2 ≤ 32 * trialPhysicalCoarseEdge c B (B.block j) →
      Commute (C k) A.active)
    (hLocal : ∀ k, r * (2 : ℝ)^k / 2 ≤ 32 * trialPhysicalCoarseEdge c B (B.block j) →
      Commute (C k) Q) :
    Commute Q (fittedCell E M j * A.active) ∧ Commute Q (fittedCell E M j) := by
  let i := B.block j
  let q := trialPhysicalCoarseEdge c B
  let K := fun k => coarseRoundedTrialCut x (hq k) (G.compression_selfAdjoint (32*q k)) (s₀ k)
  let T := shellSecondTrialRow x G F q hq s₁ (some i)
  have hSecond (Y : Op x.H) (hY : IsStarProjection Y)
      (hCharge : ∀ U : Set Four, MeasurableSet U → Commute Y (x.F.charge.P U))
      (hLocal : ∀ k, r * (2 : ℝ)^k / 2 ≤ 32 * q i → Commute (C k) Y) :
      ∃ hRowY : Commute (F.projection (some i)) Y,
        Commute T (restrictOp F Y (some i) hRowY) := by
    have hEnergy (U : Set ℝ) (hU : MeasurableSet U) : Commute Y (x.F.energy.P U) := by
      rw [x.F.totalEnergy U hU]
      exact hCharge _ (measurable_fst hU)
    obtain ⟨_, hMono, _, _, _, _⟩ := trialPhysicalCoarseEdge_spec c B hFloor
    have hBoundary (k : ℕ) (hk : k ≤ i) : Commute (K k) Y :=
      coarseRoundedShellTrialCut_commutes_local x G (hq k) (s₀ k) Y hY hEnergy
        (hCharge _ (coarseSpatialCut_measurable (q k)))
        (fun l hl => hLocal l (hl.trans (mul_le_mul_of_nonneg_left (hMono hk) (by norm_num))))
    have hRowY : Commute (F.projection (some i)) Y := by
      change Commute (F.row i) Y
      rw [hRows]
      exact coarseTrialRow_commutes_incident K Y i (hBoundary i le_rfl)
        (fun k hk => hBoundary k (by omega))
    exact ⟨hRowY, shellSecondTrialRow_commutes_local x G F q hq s₁ i Y hY hRowY hEnergy hLocal⟩
  have hQA := shellMultiplier_commutes_active x A Q classes hWave
  have hCharge (U : Set Four) (hU : MeasurableSet U) := shellMultiplier_commutes_charge x Q classes hWave hU
  have hA : IsStarProjection A.active := ⟨A.projection.2, A.projection.1⟩
  obtain ⟨hRowQ, hTQ⟩ := hSecond Q hQ hCharge hLocal
  obtain ⟨hRowA, hTA⟩ := hSecond A.active hA (fun _ hU => active_commutes_charge x A hU) hLocalActive
  let Y := Q * A.active
  have hYA : Commute Y A.active := hQA.mul_left (Commute.refl A.active)
  have hRowY : Commute (F.projection (some i)) Y := hRowQ.mul_right hRowA
  have hRestrict : restrictOp F Y (some i) hRowY =
      restrictOp F Q (some i) hRowQ * restrictOp F A.active (some i) hRowA := rfl
  have hReduce (U : Set Four) (hU : MeasurableSet U) :
      Commute (restrictOp F Y (some i) hRowY) ((R (some i)).P U) := by
    rw [hRestrict]
    apply productEvent_commutes_of_marginals (R (some i)) _ _ _ hU
    · intro V hV
      rw [hEnergyRow V hV]
      exact ((boundedSpectrum_commutes _ _ _ (restrictOp_projection F Q hQ (some i) hRowQ)
        hTQ hV).symm).mul_left
        ((boundedSpectrum_commutes _ _ _ (restrictOp_projection F A.active hA (some i) hRowA)
          hTA hV).symm)
    · intro V hV
      exact activeRow_spatialClass_commutes x A F E R q i hSpatial (hCoordinates i) hRowA
        Q hRowQ hQA hCharge hV
  have hY := roundedTrial_fittedCell_active_commutes_onCoarseRow x A B hFloor F hFixed E R
    hRowSpatial hSpatial hActive hCoordinates j Y hYA hRowY hReduce
  let D : Set Four := {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hD : MeasurableSet D := ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  let P := fittedCell E M j * A.active
  have hRight : P * A.active = P := by
    change (fittedCell E M j * A.active) * A.active = fittedCell E M j * A.active
    rw [mul_assoc, hA.isIdempotentElem.eq]
  have hLeft : A.active * P = P := by
    change A.active * (E.P D * A.active) = E.P D * A.active
    rw [← mul_assoc, (hActive D hD).eq, mul_assoc, hA.isIdempotentElem.eq]
  have hQP : Commute Q P := calc
    Q * P = (Q * A.active) * P := by rw [mul_assoc, hLeft]
    _ = P * (Q * A.active) := hY.eq
    _ = P * Q := by rw [hQA.eq, ← mul_assoc, hRight]
  refine ⟨hQP, ?_⟩
  have hSplit : fittedCell E M j = P + x.F.charge.P D * (1 - A.active) := by
    rw [← hOutside D hD]
    change E.P D = E.P D * A.active + E.P D * (1 - A.active)
    rw [← mul_add, add_sub_cancel, mul_one]
  rw [hSplit]
  exact hQP.add_right ((hCharge D hD).mul_right ((Commute.one_right _).sub_right hQA))

end QG.Scalar.Scattering
