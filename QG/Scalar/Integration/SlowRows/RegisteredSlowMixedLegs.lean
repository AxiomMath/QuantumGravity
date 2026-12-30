import QG.Scalar.Integration.SlowRows.RegisteredSlowActiveOne
import QG.Scalar.Fields.Occupation.OccupiedMixedRow

/-! The literal mixed splitter pairs with the annular cuts of its labelled columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Fields.OccupiedSandwich
open ContinuousLinearMap
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private mixedPullback mixedPullback_ae mixedPullback_qmp mixedPullback_norm
  cubicMixedInJoin cubicMixedInJoin_measurable cubicMixedInJoin_map_le
  cubicMixedOutJoin cubicMixedOutJoin_measurable cubicMixedOutJoin_map_le
  from QG.Scalar.Fields.Occupation.OccupiedMixedColumns
open private cubicMixedSplitter cubicMixedKernel cubicMixedKernel_measurable
  cubicMixedMajorant_memLp cubicMixedKernel_le from QG.Scalar.Fields.Occupation.OccupiedMixedRow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem mixed_scaled_pullback_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (he : Measurable e) (hμ : μ.map e ≤ ν)
    (r : ℝ) (u : Lp ℂ 2 ν) :
    ⇑((r : ℂ) • (mixedPullback he hμ u)) =ᵐ[μ] fun p => (r : ℂ) * u (e p) := by
  filter_upwards [Lp.coeFn_smul (r : ℂ) (mixedPullback he hμ u),
    mixedPullback_ae he hμ u] with p hs hp
  rw [hs, Pi.smul_apply]
  exact congrArg ((r : ℂ) * ·) hp

private theorem mixed_scaled_pullback_norm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (he : Measurable e) (hμ : μ.map e ≤ ν)
    (r : ℝ) (hr : 0 ≤ r) (u : Lp ℂ 2 ν) :
    ‖(r : ℂ) • (mixedPullback he hμ u)‖ ≤ r * ‖u‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left ((le_opNorm _ u).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mixedPullback_norm he hμ))) hr

private theorem mixed_scaled_cut_pullback_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} {e : X → Modes n} (he : Measurable e) (hμ : μ.map e ≤ dm n)
    {A : Set (Modes n)} (hA : MeasurableSet A) (r : ℝ) (u : Lp ℂ 2 (dm n)) :
    ⇑((r : ℂ) • (mixedPullback he hμ (hardModeCut hA u))) =ᵐ[μ]
      fun p => (r : ℂ) * A.indicator (⇑u) (e p) := by
  filter_upwards [mixed_scaled_pullback_ae he hμ r (hardModeCut hA u),
    (mixedPullback_qmp he hμ).ae_eq_comp (hardModeCut_ae hA u)] with p hs hp
  rw [hs]
  exact congrArg ((r : ℂ) * ·) hp

variable {H : Hilbert} {h : ℝ} (F : Fock H h) {ann : Set Space3} (ha : MeasurableSet ann)

private def mixedAnnularIn (m : ℕ) (a : Component) (v : H.E) : Lp ℂ 2 (incidentMeasure (dm m)) :=
  (mixedRemovalFactor 1 m : ℂ) •
    (mixedPullback (cubicMixedInJoin_measurable a) (cubicMixedInJoin_map_le a)
      (hardModeCut (slowActiveEvent_measurable ha (Fin.castAddEmb (n := 1) m))
        (hardFockColumn F (1+m) v)))

private def mixedAnnularOut (m : ℕ) (a : Spins 2) (u : H.E) : Lp ℂ 2 (splitMeasure (dm m)) :=
  (mixedRemovalFactor 2 m : ℂ) •
    (mixedPullback (cubicMixedOutJoin_measurable a) (cubicMixedOutJoin_map_le a)
      (hardModeCut (slowActiveEvent_measurable ha (Fin.castAddEmb (n := 2) m))
        (hardFockColumn F (2+m) u)))

private theorem mixedAnnularIn_norm (m : ℕ) (a : Component) (v : H.E) :
    ‖mixedAnnularIn F ha m a v‖ ≤ mixedRemovalFactor 1 m *
      ‖hardModeCut (slowActiveEvent_measurable ha (Fin.castAddEmb (n := 1) m))
        (hardFockColumn F (1+m) v)‖ :=
  mixed_scaled_pullback_norm _ _ _ (Real.sqrt_nonneg _) _

private theorem mixedAnnularOut_norm (m : ℕ) (a : Spins 2) (u : H.E) :
    ‖mixedAnnularOut F ha m a u‖ ≤ mixedRemovalFactor 2 m *
      ‖hardModeCut (slowActiveEvent_measurable ha (Fin.castAddEmb (n := 2) m))
        (hardFockColumn F (2+m) u)‖ :=
  mixed_scaled_pullback_norm _ _ _ (Real.sqrt_nonneg _) _

private theorem mixedAnnularIn_mem {m : ℕ} (a : Component) (p : Space3 × Modes m)
    (hp : p.1 ∈ ann) :
    cubicMixedInJoin a p ∈ slowActiveEvent ann (Fin.castAddEmb (n := 1) m) := by
  intro i
  change Fin.append (fun _ : Fin 1 => p.1) p.2.1 (i.castAdd m) ∈ ann
  rwa [Fin.append_left]

private theorem mixedAnnularOut_mem {m : ℕ} (a : Spins 2) (p : SplitPlane × Modes m)
    (hp : p.1.1 ∈ ann) (hq : p.1.2 ∈ ann) :
    cubicMixedOutJoin a p ∈ slowActiveEvent ann (Fin.castAddEmb (n := 2) m) := by
  intro i
  change Fin.append ![p.1.1, p.1.2] p.2.1 (i.castAdd m) ∈ ann
  rw [Fin.append_left]
  fin_cases i
  · exact hp
  · exact hq

/-- A coefficient supported on the three active annular momenta permits
both cuts in the pairing of the original mixed block. -/
private theorem mixedAnnular_pair (c : Constants) (cut : ShearCut) (j m : ℕ) (a : Spins 3)
    (hAnn : ∀ q : Space3 × Space3, cubicLabMixed c cut j (cubicMixedPlane q) a ≠ 0 →
      q.1 ∈ ann ∧ q.2 ∈ ann ∧ q.1+q.2 ∈ ann) (u v : H.E) :
    ⟪u, cubicMixedSpinBlock F c cut j m a v⟫_ℂ =
      ⟪mixedAnnularOut F ha m ![a 0, a 1] u,
        cubicMixedSplitter c cut j m a (mixedAnnularIn F ha m (a 2) v)⟫_ℂ := by
  let K := cubicMixedSplitter c cut j m a
  let V := hardFockColumn F (1+m) v
  let U := hardFockColumn F (2+m) u
  let E₁ := slowActiveEvent ann (Fin.castAddEmb (n := 1) m)
  let E₂ := slowActiveEvent ann (Fin.castAddEmb (n := 2) m)
  let h₁ := slowActiveEvent_measurable ha (Fin.castAddEmb (n := 1) m)
  let h₂ := slowActiveEvent_measurable ha (Fin.castAddEmb (n := 2) m)
  let η := ![a 0, a 1]
  have hSplit (w : Lp ℂ 2 (incidentMeasure (dm m))) :
      ⇑(K w) =ᵐ[splitMeasure (dm m)] fun p =>
        cubicMixedKernel c cut j m a p * w (p.1.1+p.1.2, p.2) :=
    rareReturn_splitBlock_ae (dm m) (cubicMixedKernel_measurable c cut j m a)
      (cubicMixedMajorant_memLp c cut) (cubicMixedKernel_le c cut j m a) w
  have hi : ⇑(cubicMixedInColumn F m (a 2) v) =ᵐ[incidentMeasure (dm m)]
      fun p => (mixedRemovalFactor 1 m : ℂ) * V (cubicMixedInJoin (a 2) p) :=
    mixed_scaled_pullback_ae (cubicMixedInJoin_measurable (a 2))
      (cubicMixedInJoin_map_le (a 2)) (mixedRemovalFactor 1 m) V
  have hci : ⇑(mixedAnnularIn F ha m (a 2) v) =ᵐ[incidentMeasure (dm m)]
      fun p => (mixedRemovalFactor 1 m : ℂ) * E₁.indicator (⇑V) (cubicMixedInJoin (a 2) p) :=
    mixed_scaled_cut_pullback_ae (cubicMixedInJoin_measurable (a 2))
      (cubicMixedInJoin_map_le (a 2)) h₁ (mixedRemovalFactor 1 m) V
  have ho : ⇑(cubicMixedOutColumn F m η u) =ᵐ[splitMeasure (dm m)]
      fun p => (mixedRemovalFactor 2 m : ℂ) * U (cubicMixedOutJoin η p) :=
    mixed_scaled_pullback_ae (cubicMixedOutJoin_measurable η)
      (cubicMixedOutJoin_map_le η) (mixedRemovalFactor 2 m) U
  have hco : ⇑(mixedAnnularOut F ha m η u) =ᵐ[splitMeasure (dm m)]
      fun p => (mixedRemovalFactor 2 m : ℂ) * E₂.indicator (⇑U) (cubicMixedOutJoin η p) :=
    mixed_scaled_cut_pullback_ae (cubicMixedOutJoin_measurable η)
      (cubicMixedOutJoin_map_le η) h₂ (mixedRemovalFactor 2 m) U
  change ⟪u, (cubicMixedOutColumn F m η).adjoint (K (cubicMixedInColumn F m (a 2) v))⟫_ℂ =
    ⟪mixedAnnularOut F ha m η u, K (mixedAnnularIn F ha m (a 2) v)⟫_ℂ
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hSplit (cubicMixedInColumn F m (a 2) v), hSplit (mixedAnnularIn F ha m (a 2) v),
    (splitIncident_quasiPreserving (dm m)).ae_eq_comp hi,
    (splitIncident_quasiPreserving (dm m)).ae_eq_comp hci, ho, hco] with p hp hcp hI hcI hO hcO
  change cubicMixedInColumn F m (a 2) v (p.1.1+p.1.2, p.2) =
    (mixedRemovalFactor 1 m : ℂ) * V (cubicMixedInJoin (a 2) (p.1.1+p.1.2, p.2)) at hI
  change mixedAnnularIn F ha m (a 2) v (p.1.1+p.1.2, p.2) =
    (mixedRemovalFactor 1 m : ℂ) *
      E₁.indicator (⇑V) (cubicMixedInJoin (a 2) (p.1.1+p.1.2, p.2)) at hcI
  rw [hp, hcp, hI, hcI, hO, hcO]
  by_cases hK : cubicMixedKernel c cut j m a p = 0
  · simp [hK]
  · obtain ⟨hp, hq, hsum⟩ := hAnn p.1 hK
    rw [indicator_of_mem (mixedAnnularIn_mem (a 2) (p.1.1+p.1.2, p.2) hsum),
      indicator_of_mem (mixedAnnularOut_mem η p hp hq)]

end QG.Scalar.Integration.RegisteredSplitting
