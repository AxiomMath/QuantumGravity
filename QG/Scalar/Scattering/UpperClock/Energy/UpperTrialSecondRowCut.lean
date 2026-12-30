import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly

/-! The ambient energy cuts of the free extension act as the actual second
spectral decisions on the rounded coarse rows. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator boundedSpectrum_commutes)
open FixedSpectrumAssembly (restrictOp restrictOp_apply)
open QG.Scalar.Fields (bounded_commutes_of_events)
open private tendsto_apply_uniformly_bounded delayFreeConjugate_bound
  from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private event_union from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private secondTrialBlock_reduces_row from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondBlock
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseFreeEnergy_commutes_of_events from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation

private theorem trialRowResolution_bounded {H : Hilbert} (D : FixedRowHilbertSum H)
    (S : Spectrum H) (i : Option ℕ)
    (hS : ∀ B, MeasurableSet B → Commute (D.projection i) (S.P B))
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : (D.block i).E) :
    ((trialRowResolution D S i hS).bounded f v).val = S.bounded f v.val := by
  let T := restrictOp D (S.bounded f) i (bounded_commutes_of_events S _ hS hf)
  have hT : (trialRowResolution D S i hS).bounded f = T := by
    apply operatorDiag
    intro u
    rw [boundedDiag _ hf]
    change ∫ e, f e ∂S.law u.val = ⟪u.val, S.bounded f u.val⟫_ℂ
    exact (boundedDiag S hf u.val).symm
  rw [hT]
  rfl

private theorem secondTrialFreeExtension_commutes {c : Constants} (x : Realized c)
    {U E C : Op x.H} (hU : IsStarProjection U) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C)
    (s : ℝ) : Commute (secondTrialFreeExtension x U E C s) U := by
  have hL : U * (1 - U) = 0 := by rw [mul_sub, mul_one, hU.isIdempotentElem.eq, sub_self]
  have hR : (1 - U) * U = 0 := by rw [sub_mul, one_mul, hU.isIdempotentElem.eq, sub_self]
  apply (secondTrialBlock_reduces_row hU hE hC s).symm.add_left
  show ((1 - U) * E * (1 - U)) * U = U * ((1 - U) * E * (1 - U))
  rw [mul_assoc _ (1 - U) U, hR, mul_zero, ← mul_assoc U, ← mul_assoc U, hL, zero_mul, zero_mul]

private theorem secondTrialFreeExtension_row {c : Constants} (x : Realized c)
    (D : FixedRowHilbertSum x.H) (i : Option ℕ) {E C : Op x.H}
    (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ) (v : (D.block i).E) :
    secondTrialFreeExtension x (D.projection i) E C s v.val =
      (secondTrialRowOperator D i E C hE hC s v).val := by
  rw [secondTrialRowOperator_apply]
  have hv : (D.projection i) v.val = v.val := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw]
    exact DFunLike.congr_fun (D.isStarProjection i).isIdempotentElem.eq w
  simp only [secondTrialFreeExtension, add_apply, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, hv, sub_self, map_zero, add_zero]

/-- The row spectrum and the ambient extension agree on each Borel energy
decision applied to a vector of the actual coarse row. -/
theorem secondTrialFreeExtension_cut_row {c : Constants} (x : Realized c)
    (D : FixedRowHilbertSum x.H) (i : Option ℕ) {E C : Op x.H}
    (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) (v : (D.block i).E) :
    let T := secondTrialFreeExtension x (D.projection i) E C s
    let S := boundedSpectrum T (secondTrialFreeExtension_selfAdjoint x (D.isStarProjection i) hE hC s)
    S.P B v.val = ((boundedSpectrum (secondTrialRowOperator D i E C hE hC s)
      (secondTrialRowOperator_selfAdjoint D i E C hE hC s)).P B v).val := by
  intro T S
  let R := secondTrialRowOperator D i E C hE hC s
  let hR := secondTrialRowOperator_selfAdjoint D i E C hE hC s
  have hS (U : Set ℝ) (hU : MeasurableSet U) : Commute (D.projection i) (S.P U) :=
    (boundedSpectrum_commutes T _ _ (D.isStarProjection i)
      (secondTrialFreeExtension_commutes x (D.isStarProjection i) hE hC s) hU).symm
  let P : Spectrum (D.block i) := trialRowResolution D S i hS
  have hOp : P.operator = everywhere R := by
    apply graphExt
    intro u w
    have hr : Graph S.operator u.val (R u).val := by
      rw [boundedSpectrum_operator T _, everywhereGraph]
      exact secondTrialFreeExtension_row x D i hE hC s u
    have hc := (graphCuts S freqMeas _ _).mp hr
    have h : Graph P.operator u (R u) := by
      apply (graphCuts P freqMeas _ _).mpr
      apply tendsto_subtype_rng.mpr
      simpa only [P, trialRowResolution_bounded D S i hS (cutBB freqMeas _)] using hc
    rw [everywhereGraph]
    exact ⟨fun hw => graphUnique h hw, fun hw => hw ▸ h⟩
  rw [← boundedCoordinate_cut_eq hOp (boundedSpectrum_operator R hR) hB,
    trialRowResolution_cut _ _ _ _ hB, restrictOp_apply]

private theorem coarseFreeRow_eq {c : Constants} (x : Realized c) (q : ℕ → ℝ)
    (hMono : Monotone q) (i : ℕ) :
    coarseTrialRow (fun k => x.F.energy.P (Iio (q k))) i =
      x.F.energy.P (Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))) := by
  cases i with
  | zero => rfl
  | succ i =>
    change x.F.energy.P (Iio (q (i+1))) - x.F.energy.P (Iio (q i)) = x.F.energy.P (Ico (q i) (q (i+1)))
    have hd : Disjoint (Iio (q i)) (Ico (q i) (q (i+1))) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.not_ge h₂.1
    have hUnion : Iio (q i) ∪ Ico (q i) (q (i+1)) = Iio (q (i+1)) := by
      ext e
      exact ⟨fun h => h.elim (fun h => h.trans_le (hMono (Nat.le_succ i))) (fun h => h.2),
        fun h => (lt_or_ge e (q i)).elim Or.inl (fun he => Or.inr ⟨he,h⟩)⟩
    rw [← hUnion, ← event_union x.F.energy measurableSet_Iio measurableSet_Ico hd]
    abel

/-- Both free limits of an actual adjacent rounded coarse row. -/
theorem coarseRoundedShellTrialRow_free {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (G : TrialShellBounds x.F.energy C a ζ)
    (F : FixedRowHilbertSum x.H) (q : ℕ → ℝ) (hq : ∀ i, 0 < q i) (hMono : Monotone q)
    (s₀ : ℕ → ℝ)
    (hF : F.row = coarseTrialRow
      (fun i => coarseRoundedTrialCut x (hq i) (G.compression_selfAdjoint (32*q i)) (s₀ i)))
    (hSpace : ∀ i k, Commute (C k) (coarseSpatialCut x (q i)))
    (hDecay : ∀ k, Canonical.CellFrame.decaysOnFree x (C k))
    (i : ℕ) (sign : Bool) (w : x.H.E) :
    let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
    Tendsto (fun t => delayFreeConjugate x (F.row i) t w) (times sign)
      (𝓝 (x.F.energy.P D w)) := by
  intro D
  rw [hF]
  let K := fun j => coarseRoundedTrialCut x (hq j) (G.compression_selfAdjoint (32*q j)) (s₀ j)
  have hl (j : ℕ) := coarseRoundedShellTrialCut_free x G (hq j) (s₀ j) (hSpace j) hDecay sign w
  have he := coarseFreeRow_eq x q hMono i
  change coarseTrialRow _ i = x.F.energy.P D at he
  rw [← he]
  change Tendsto (fun t => delayFreeConjugate x (coarseTrialRow K i) t w) (times sign) _
  cases i with
  | zero => exact hl 0
  | succ k =>
    simpa only [coarseTrialRow, delayFreeConjugate_apply, sub_apply, map_sub]
      using (hl (k+1)).sub (hl k)

/-- At a positive energy below the bounded cap, the actual second energy
decision applied to its rounded row converges to the sharp free cut on
the corresponding free row. -/
theorem shellSecondTrialRow_cut_free {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (G : TrialShellBounds x.F.energy C a ζ)
    (F : FixedRowHilbertSum x.H) (q : ℕ → ℝ) (hq : ∀ i, 0 < q i) (hMono : Monotone q)
    (s₀ s₁ : ℕ → ℝ)
    (hF : F.row = coarseTrialRow
      (fun i => coarseRoundedTrialCut x (hq i) (G.compression_selfAdjoint (32*q i)) (s₀ i)))
    (hSpace : ∀ i k, Commute (C k) (coarseSpatialCut x (q i)))
    (hDecay : ∀ k, Canonical.CellFrame.decaysOnFree x (C k))
    (i : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 32*q i) (out : Bool) (v : x.H.E) :
    let Q := x.F.energy.P (Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1))))
    let R := boundedSpectrum (shellSecondTrialRow x G F q hq s₁ (some i))
      (shellSecondTrialRow_selfAdjoint x G F q hq s₁ (some i))
    Tendsto (fun t => x.F.free (-t) ((R.P (Iio p) (F.coordinates (x.F.free t v) (some i))).val))
      (times out) (𝓝 (x.F.energy.P (Iio p) (Q v))) := by
  intro Q R
  let D : Set ℝ := Nat.casesOn i (Iio (q 0)) (fun k => Ico (q k) (q (k+1)))
  have hD : MeasurableSet D := by
    cases i with
    | zero => exact measurableSet_Iio
    | succ _ => exact measurableSet_Ico
  have hQ : IsStarProjection Q := by
    refine ⟨?_, x.F.energy.symm _ hD⟩
    change x.F.energy.P D * x.F.energy.P D = _
    rw [← x.F.energy.inter D D hD hD, inter_self]
  have hU (sign : Bool) (w : x.H.E) :
      Tendsto (fun t => delayFreeConjugate x (F.row i) t w) (times sign) (𝓝 (Q w)) :=
    coarseRoundedShellTrialRow_free x G F q hq hMono s₀ hF hSpace hDecay i sign w
  have heq : Commute (coarseFreeEnergy x (q i)) Q := by
    apply coarseFreeEnergy_commutes_of_events x (hq i)
    intro B hB
    change Commute (x.F.energy.P D) (x.F.energy.P B)
    show x.F.energy.P D * x.F.energy.P B = x.F.energy.P B * x.F.energy.P D
    rw [← x.F.energy.inter B D hB hD, ← x.F.energy.inter D B hD hB, inter_comm]
  have hc := secondTrialFreeExtension_cut_tendsto x (hq i) hp hp'
    (F.rowProjection i) hQ heq (G.compression_selfAdjoint (32*q i)) (s₁ i) hU
    (shellCompression_decaysOnFree x G (32*q i) hDecay) out
  let T := secondTrialFreeExtension x (F.row i) (coarseFreeEnergy x (q i)) (G.compression (32*q i)) (s₁ i)
  let S := boundedSpectrum T (secondTrialFreeExtension_selfAdjoint x (F.rowProjection i)
    (coarseFreeEnergy_selfAdjoint x (hq i)) (G.compression_selfAdjoint (32*q i)) (s₁ i))
  have hl := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x (S.P (Iio p)))
    (hU out v) (hc (Q v))
  refine hl.congr fun t => ?_
  rw [delayFreeConjugate_apply, delayFreeConjugate_apply, delay_free_cancel]
  have hr := secondTrialFreeExtension_cut_row x F (some i) (coarseFreeEnergy_selfAdjoint x (hq i))
    (G.compression_selfAdjoint (32*q i)) (s₁ i) (measurableSet_Iio (a := p))
    (F.coordinates (x.F.free t v) (some i))
  change S.P (Iio p) (F.coordinates (x.F.free t v) (some i)).val = _ at hr
  rw [F.coordinates_some] at hr
  rw [hr]
  rfl

end QG.Scalar.Scattering
