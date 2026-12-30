import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramRounded

/-! The momentum guard survives coarse rounding. The clipped fine
resolution on each active row has exactly that row's half-open band. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open private coarseLower coarseMiddle from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private coarseSpatialCut_measurable coarseSpatialCut_projection coarseSpatialCut_freeEnergy
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private trialStep from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding

variable {c : Constants} (x : Realized c)

/-- A rounded coarse cut has no columns or range outside its exact
spatial momentum event. -/
theorem coarseRoundedTrialCut_spatialSupport {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hSpatial : Commute C (coarseSpatialCut x b)) :
    coarseRoundedTrialCut x hb hC s * coarseSpatialCut x b =
      coarseRoundedTrialCut x hb hC s ∧
    coarseSpatialCut x b * coarseRoundedTrialCut x hb hC s =
      coarseRoundedTrialCut x hb hC s := by
  let Q := coarseSpatialCut x b
  let P := coarseTrialJointCut x hb hC s
  let T := coarseLower x b + coarseMiddle x b * P * coarseMiddle x b
  have hQ : Canonical.CellFrame.IsProjection Q := coarseSpatialCut_projection x b
  have hP := coarseTrialJointCut_projection x hb hC s hSpatial
  have hLQ : coarseLower x b * Q = coarseLower x b := by
    have hAbs : coarseSpatialCut x (b/2) * Q = coarseSpatialCut x (b/2) := by
      dsimp only [Q]
      have hsub : {p : Four | ‖p.2‖ < b/2} ⊆ {p : Four | ‖p.2‖ < b} :=
        fun _ hp => lt_trans hp (show b/2 < b by linarith)
      simp only [coarseSpatialCut, ← x.F.charge.inter _ _
        (coarseSpatialCut_measurable (b/2)) (coarseSpatialCut_measurable b),
        inter_eq_left.mpr hsub]
    change x.F.energy.P (Iio (b/2)) * Q = x.F.energy.P (Iio (b/2))
    conv_lhs => rw [← coarseSpatialCut_freeEnergy x (b/2), mul_assoc, hAbs]
    exact coarseSpatialCut_freeEnergy x (b/2)
  have hFQ : Commute (coarseMiddle x b) Q := by
    dsimp only [Q]
    rw [coarseMiddle, x.F.totalEnergy _ measurableSet_Ico, coarseSpatialCut]
    change x.F.charge.P (Prod.fst ⁻¹' Ico (b/2) (2*b)) * x.F.charge.P {p | ‖p.2‖ < b} =
      x.F.charge.P {p | ‖p.2‖ < b} * x.F.charge.P (Prod.fst ⁻¹' Ico (b/2) (2*b))
    rw [← x.F.charge.inter _ _ (measurable_fst measurableSet_Ico) (coarseSpatialCut_measurable b),
      ← x.F.charge.inter _ _ (coarseSpatialCut_measurable b) (measurable_fst measurableSet_Ico),
      inter_comm]
  have hPQ : P * Q = P := by
    change (coarseTrialEnergyCut x hb hC s * Q) * Q = coarseTrialEnergyCut x hb hC s * Q
    rw [mul_assoc, hQ.2]
  have hTQ : T * Q = T := by
    let F := coarseMiddle x b
    have h : (F * P * F) * Q = F * P * F := calc
      _ = F * (P * (F * Q)) := by noncomm_ring
      _ = F * (P * (Q * F)) := by rw [hFQ.eq]
      _ = F * ((P * Q) * F) := by rw [mul_assoc]
      _ = _ := by rw [hPQ, mul_assoc]
    dsimp only [T]
    rw [add_mul, hLQ, h]
  have hT : IsSelfAdjoint T := by
    change star T = T
    dsimp only [T]
    have hL : IsSelfAdjoint (coarseLower x b) := x.F.energy.symm _ measurableSet_Iio
    have hF : IsSelfAdjoint (coarseMiddle x b) := x.F.energy.symm _ measurableSet_Ico
    rw [star_add, star_mul, star_mul, hP.1.star_eq, hL.star_eq, hF.star_eq, mul_assoc]
  have hZ : T * (1 - Q) = 0 := by rw [mul_sub, mul_one, hTQ, sub_self]
  have hRight := (roundedTrialCut_exact_columns T 0 (1-Q) hT (mul_zero _) hZ).2
  rw [mul_sub, mul_one, sub_eq_zero] at hRight
  have hR : IsSelfAdjoint (roundedTrialCut T) := cfc_predicate trialStep T
  refine ⟨hRight.symm, ?_⟩
  change Q * roundedTrialCut T = roundedTrialCut T
  simpa only [star_mul, hQ.1.star_eq, hR.star_eq] using congrArg star hRight.symm

private theorem coarseSpatialCut_absorb {b d : ℝ} (h : b ≤ d) :
    coarseSpatialCut x d * coarseSpatialCut x b = coarseSpatialCut x b := by
  have hsub : {p : Four | ‖p.2‖ < b} ⊆ {p : Four | ‖p.2‖ < d} :=
    fun _ hp => lt_of_lt_of_le hp h
  simp only [coarseSpatialCut, ← x.F.charge.inter _ _
    (coarseSpatialCut_measurable d) (coarseSpatialCut_measurable b),
    inter_eq_right.mpr hsub]

/-- The spatial bound belongs to the same adjacent rounded row used
by the second compression. -/
theorem coarseTrialRow_spatialSupport (q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
    (hMono : Monotone q) (T : ℕ → Op x.H) (hT : ∀ i, IsSelfAdjoint (T i))
    (s : ℕ → ℝ) (hsp : ∀ i, Commute (T i) (coarseSpatialCut x (q i))) (i : ℕ) :
    let K := fun j => coarseRoundedTrialCut x (hq j) (hT j) (s j)
    coarseSpatialCut x (q i) * coarseTrialRow K i = coarseTrialRow K i := by
  intro K
  have h (j : ℕ) : coarseSpatialCut x (q j) * K j = K j :=
    (coarseRoundedTrialCut_spatialSupport x (hq j) (hT j) (s j) (hsp j)).2
  cases i with
  | zero => exact h 0
  | succ i =>
    change coarseSpatialCut x (q (i+1)) * (K (i+1) - K i) = K (i+1) - K i
    rw [mul_sub, h (i+1)]
    have hprev : coarseSpatialCut x (q (i+1)) * K i = K i := calc
      _ = coarseSpatialCut x (q (i+1)) * (coarseSpatialCut x (q i) * K i) := by rw [h i]
      _ = _ := by
        rw [← mul_assoc, coarseSpatialCut_absorb x (hMono (Nat.le_succ i)), h i]
    rw [hprev]

/-- On the active input, the row of the installed projection at its
entire clipped coarse band is the original coarse coordinate. -/
theorem roundedTrial_coarseBand_coordinate {W : Canonical.RadialDelay.Windows}
    {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x W a m)
    (q : ℕ → ℝ)
    (hHeadroom : ∀ i, q i ≤ q (i+1) - Real.exp (-q (i+1)))
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four)
    (hRow : ∀ i, coarseSpatialCut x (q i) * F.row i = F.row i)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hCoordinates : ∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
      F.coordinates (E.P B (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge q i ⁻¹' B) (F.coordinates (A.active v) (some i)))
    (i : ℕ) (v : x.H.E) :
    let lower := Nat.casesOn i 0 q
    let B := {p : Four | max p.1 ‖p.2‖ ∈ Ico lower (q i)}
    F.coordinates (E.P B (A.active v)) (some i) = F.coordinates (A.active v) (some i) := by
  intro lower B
  let U : Set Space3 := {P | ‖P‖ < q i}
  let U' : Set Four := Prod.snd ⁻¹' U
  have hU : MeasurableSet U := measurableSet_lt continuous_norm.measurable measurable_const
  have hU' : MeasurableSet U' := measurable_snd hU
  have hB : MeasurableSet B := (measurable_fst.max measurable_snd.norm) measurableSet_Ico
  have hpreU : coarseRowTrialCharge q i ⁻¹' U' = U' := by
    cases i <;> rfl
  have hpreB : coarseRowTrialCharge q i ⁻¹' B = U' := by
    ext p
    change max (coarseRowTrialCharge q i p).1 ‖(coarseRowTrialCharge q i p).2‖ ∈
      Ico lower (q i) ↔ ‖p.2‖ < q i
    have hs : (coarseRowTrialCharge q i p).2 = p.2 := by cases i <;> rfl
    rw [hs]
    constructor
    · intro hp
      exact (le_max_right _ _).trans_lt hp.2
    · intro hp
      cases i with
      | zero => exact roundedTrialCharge_initial_band hp
      | succ k => exact roundedTrialCharge_later_band hp (hHeadroom k)
  have hSupp : F.row i * coarseSpatialCut x (q i) = F.row i := by
    have hQ := (coarseSpatialCut_projection x (q i)).1
    have hF := (F.rowProjection i).isSelfAdjoint
    simpa only [star_mul, hQ.star_eq, hF.star_eq] using congrArg star (hRow i)
  have hEq (u : x.H.E) :
      F.coordinates (coarseSpatialCut x (q i) u) (some i) = F.coordinates u (some i) := by
    apply Subtype.ext
    rw [F.coordinates_some, F.coordinates_some]
    exact DFunLike.congr_fun hSupp u
  have hEq' : E.P U' = coarseSpatialCut x (q i) := hSpatial U hU
  have h := hCoordinates i U' hU' v
  rw [hpreU, hEq', hEq] at h
  rw [hCoordinates i B hB v, hpreB, ← h]

end QG.Scalar.Scattering
