import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCalculus

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding FittedRoundedSymmetry
open Canonical.CellRegion (Data)
open Canonical.CellReserve (Blocks)
open UpperClock (fittedCell)
open private coarseFreeEnergy_selfAdjoint coarseTrialEnergy_selfAdjoint trialEnergyClamp
  trialEnergyClamp_bounded from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseLower coarseMiddle from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private shellRowBoundary from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly
open private clippedTrialEnergyBelow clippedTrialEnergyBelow_measurable
  fittedBoundary_coordinate charge_fittedCell_free from
    QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree
open private event_union from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

variable {c : Constants} {x : Realized c}

private theorem compression_real_commutes {H : Hilbert} {S : Spectrum H}
    {C : ℕ → Op H} {r ζ : ℝ} (G : TrialShellBounds S C r ζ)
    (J : H.E ≃ₗᵢ[ℝ] H.E) (L : ℝ)
    (hFree : Function.Commute (S.P (Iic L)) J) (hC : ∀ k, Function.Commute (C k) J) :
    Function.Commute (G.compression L) J := by
  intro v
  unfold TrialShellBounds.compression
  simp only [sum_apply, map_sum, mul_apply_eq_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [hFree v, hC k _, hFree _]

private theorem coarseRoundedTrialCut_real_commutes (J : x.H.E ≃ₗᵢ[ℝ] x.H.E)
    {b : ℝ} (hb : 0 < b) {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hCJ : Function.Commute C J)
    (hEnergy : ∀ U, MeasurableSet U → Function.Commute (x.F.energy.P U) J)
    (hSpatial : Function.Commute (coarseSpatialCut x b) J) :
    Function.Commute (coarseRoundedTrialCut x hb hC s) J := by
  have hFree : Function.Commute (coarseFreeEnergy x b) J :=
    bounded_real_commutes J x.F.energy hEnergy (trialEnergyClamp_bounded hb)
  have hT : Function.Commute (coarseTrialEnergy x b C s) J :=
    commute_add J (commute_add J hFree hCJ) (commute_real_smul J (commute_mul J hCJ hCJ) s)
  have hTest : Function.Commute (coarseTrialEnergyCut x hb hC s) J :=
    boundedSpectrum_commutes_real J _ (coarseTrialEnergy_selfAdjoint x hb hC s) hT measurableSet_Iio
  have hJoint : Function.Commute (coarseTrialJointCut x hb hC s) J :=
    commute_mul J hTest hSpatial
  have hL : Function.Commute (coarseLower x b) J := hEnergy _ measurableSet_Iio
  have hM : Function.Commute (coarseMiddle x b) J := hEnergy _ measurableSet_Ico
  unfold coarseRoundedTrialCut
  let T := coarseLower x b + coarseMiddle x b * coarseTrialJointCut x hb hC s * coarseMiddle x b
  change Function.Commute (roundedTrialCut T) J
  by_cases hSelf : IsSelfAdjoint T
  · exact roundedTrialCut_commutes_real J T hSelf
      (commute_add J hL (commute_mul J (commute_mul J hM hJoint) hM))
  · unfold roundedTrialCut
    rw [cfc_apply_of_not_predicate _ hSelf]
    intro v
    simp only [zero_apply, map_zero]

private def restrictIsometry {H : Hilbert} (F : FixedRowHilbertSum H) (i : Option ℕ)
    (J : H.E ≃ₗᵢ[ℝ] H.E) (h : Function.Commute (F.projection i) J) :
    (F.block i).E ≃ₗᵢ[ℝ] (F.block i).E where
  toFun v := ⟨J v.val, by
    obtain ⟨w, hw⟩ := v.property
    exact ⟨J w, (h w).trans (congrArg J hw)⟩⟩
  invFun v := ⟨J.symm v.val, by
    obtain ⟨w, hw⟩ := v.property
    refine ⟨J.symm w, J.injective ?_⟩
    calc
      J (F.projection i (J.symm w)) = F.projection i (J (J.symm w)) := (h (J.symm w)).symm
      _ = J (J.symm v.val) := by rw [J.apply_symm_apply, J.apply_symm_apply]; exact hw⟩
  left_inv v := Subtype.ext (J.symm_apply_apply v.val)
  right_inv v := Subtype.ext (J.apply_symm_apply v.val)
  map_add' v w := Subtype.ext (J.map_add v.val w.val)
  map_smul' r v := Subtype.ext (J.map_smul r v.val)
  norm_map' v := J.norm_map v.val

private theorem coordinates_isometry {H : Hilbert} (F : FixedRowHilbertSum H) (i : Option ℕ)
    (J : H.E ≃ₗᵢ[ℝ] H.E) (h : Function.Commute (F.projection i) J) (v : H.E) :
    F.coordinates (J v) i = restrictIsometry F i J h (F.coordinates v i) := by
  apply Subtype.ext
  change (F.coordinates (J v) i).val = J (F.coordinates v i).val
  rw [F.coordinates_apply, F.coordinates_apply]
  exact h v

private theorem secondTrialBlock_real_commutes {H : Hilbert} (J : H.E ≃ₗᵢ[ℝ] H.E)
    {U D C : Op H} (hU : IsSelfAdjoint U) (hD : IsSelfAdjoint D) (hC : IsSelfAdjoint C)
    (hUJ : Function.Commute U J) (hDJ : Function.Commute D J) (hCJ : Function.Commute C J)
    (s : ℝ) : Function.Commute (secondTrialBlock U D C s) J := by
  have hCompl := commute_sub J (commute_one J) hUJ
  unfold secondTrialBlock secondTrialGram
  rw [star_mul, star_mul, star_mul, star_sub, star_one, hU.star_eq, hD.star_eq, hC.star_eq]
  exact commute_add J (commute_mul J (commute_mul J hUJ (commute_add J hDJ hCJ)) hUJ)
    (commute_real_smul J (commute_add J
      (commute_mul J (commute_mul J hUJ hCJ) (commute_mul J hCJ hUJ))
      (commute_mul J (commute_mul J hUJ (commute_mul J hDJ hCompl))
        (commute_mul J (commute_mul J hCompl hDJ) hUJ))) s)

/-- The rounded cell commutes with an ambient real-linear isometric symmetry
of the literal Taylor rows, the free energy cuts, the radial momentum cuts,
and the active projection. The spectral data are the two resolutions in
the supplied rounded controls for this same cell. -/
theorem fittedCell_commutes_real {M : RadialDelay.UpperMesh} (d : RadialDelay.Design c M)
    {a : ℝ} {m : ℕ} (A : Data x d.windows a m) {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) {r ζ : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ζ) (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (hControls : TrialRoundedControls x d A V G F E)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hOutside : ∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (j : ℕ) (hInside : F.row (V.blocks.block j) * (fittedCell E M j * A.active) =
      fittedCell E M j * A.active)
    (J : x.H.E ≃ₗᵢ[ℝ] x.H.E)
    (hRows : ∀ k, Function.Commute (C k) J)
    (hEnergy : ∀ U, MeasurableSet U → Function.Commute (x.F.energy.P U) J)
    (hRadial : ∀ p, Function.Commute (coarseSpatialCut x p) J)
    (hA : Function.Commute A.active J) : Function.Commute (fittedCell E M j) J := by
  let i := V.blocks.block j
  let q := trialPhysicalCoarseEdge c V.blocks
  obtain ⟨hq, s₀, s₁, R, hCoarseRows, hSecond, hCoord⟩ := hControls.resolution
  obtain ⟨_, _, _, _, hHeadroom, _⟩ := trialPhysicalCoarseEdge_spec c V.blocks hControls.floor
  have hCompress (k : ℕ) : Function.Commute (G.compression (32*q k)) J :=
    compression_real_commutes G J _ (hEnergy _ measurableSet_Iic) hRows
  let K := fun k => coarseRoundedTrialCut x (hq k) (G.compression_selfAdjoint (32*q k)) (s₀ k)
  have hCoarse (k : ℕ) : Function.Commute (K k) J :=
    coarseRoundedTrialCut_real_commutes J (hq k) _ _ (hCompress k) hEnergy (hRadial _)
  have hRow : Function.Commute (F.projection (some i)) J := by
    change Function.Commute (F.row i) J
    rw [hCoarseRows]
    change Function.Commute (coarseTrialRow K i) J
    have aux (k : ℕ) : Function.Commute (coarseTrialRow K k) J := by
      cases k with
      | zero => exact hCoarse 0
      | succ k => exact commute_sub J (hCoarse (k+1)) (hCoarse k)
    exact aux i
  let Jᵢ := restrictIsometry F (some i) J hRow
  have hRowEnergy : Function.Commute (shellSecondTrialRow x G F q hq s₁ (some i)) Jᵢ := by
    have hFree : Function.Commute (coarseFreeEnergy x (q i)) J :=
      bounded_real_commutes J x.F.energy hEnergy (trialEnergyClamp_bounded (hq i))
    have hBlock := secondTrialBlock_real_commutes J
      (F.isStarProjection (some i)).isSelfAdjoint (coarseFreeEnergy_selfAdjoint x (hq i))
      (G.compression_selfAdjoint (32*q i)) hRow hFree (hCompress i) (s₁ i)
    intro w
    apply Subtype.ext
    exact hBlock w.val
  have hFirst (U : Set ℝ) (hU : MeasurableSet U) :
      Function.Commute ((R (some i)).P (Prod.fst ⁻¹' U)) Jᵢ := by
    rw [hSecond _ U hU]
    exact boundedSpectrum_commutes_real Jᵢ _
      (shellSecondTrialRow_selfAdjoint x G F q hq s₁ (some i)) hRowEnergy hU
  have hBoundary {p : ℝ} (hp : 0 < p) (hpq : p ≤ q i) (v : x.H.E) :
      F.coordinates (E.P {u : Four | max u.1 ‖u.2‖ < p} (A.active (J v))) (some i) =
        Jᵢ (F.coordinates (E.P {u : Four | max u.1 ‖u.2‖ < p} (A.active v)) (some i)) := by
    rw [fittedBoundary_coordinate A F E R q hHeadroom hSpatial hCoord i hp hpq,
      fittedBoundary_coordinate A F E R q hHeadroom hSpatial hCoord i hp hpq,
      hA v, hRadial p _, coordinates_isometry F (some i) J hRow]
    exact hFirst _ (clippedTrialEnergyBelow_measurable q i p) _
  let b := c.mass * M.edge j
  let e := c.mass * M.edge (j+1)
  let D : Set Four := {u | max u.1 ‖u.2‖ / c.mass ∈ M.cell j}
  let L : Set Four := {u | max u.1 ‖u.2‖ < b}
  let U : Set Four := {u | max u.1 ‖u.2‖ < e}
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hb : 0 < b := mul_pos hm (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le j)))
  have hbe : b < e := mul_lt_mul_of_pos_left (M.ordered (Nat.lt_succ_self j)) hm
  have he : e ≤ q i := by
    have hh : M.edge (j+1) ≤ CellReserve.coarseEdge V.blocks.firstPower i := by
      by_contra! hn
      let t := max (M.edge j) (CellReserve.coarseEdge V.blocks.firstPower i)
      have ht : t ∈ M.cell j :=
        ⟨le_max_left _ _, max_lt_iff.mpr ⟨M.ordered (Nat.lt_succ_self j), hn⟩⟩
      exact (not_lt_of_ge (le_max_right (M.edge j) (CellReserve.coarseEdge V.blocks.firstPower i)))
        (V.blocks.cellInBlock j ht).2
    exact mul_le_mul_of_nonneg_left hh hm.le
  have hD : MeasurableSet D :=
    ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  have hL : MeasurableSet L := (measurable_fst.max measurable_snd.norm) measurableSet_Iio
  have hMem (u : Four) : u ∈ D ↔ b ≤ max u.1 ‖u.2‖ ∧ max u.1 ‖u.2‖ < e := by
    change (M.edge j ≤ max u.1 ‖u.2‖ / c.mass ∧ max u.1 ‖u.2‖ / c.mass < M.edge (j+1)) ↔ _
    rw [le_div_iff₀ hm, div_lt_iff₀ hm, mul_comm (M.edge j), mul_comm (M.edge (j+1))]
  have hUnion : L ∪ D = U := by
    ext u
    change (max u.1 ‖u.2‖ < b ∨ u ∈ D) ↔ max u.1 ‖u.2‖ < e
    rw [hMem]
    exact ⟨fun h => h.elim (fun h => h.trans hbe) And.right,
      fun h => (lt_or_ge (max u.1 ‖u.2‖) b).elim Or.inl (fun hl => Or.inr ⟨hl, h⟩)⟩
  have hDisj : Disjoint L D := Set.disjoint_left.mpr fun u hu hd => (hMem u).mp hd |>.1.not_gt hu
  have hDiff : E.P D = E.P U - E.P L := by
    rw [← hUnion, ← event_union E hL hD hDisj]
    abel
  let T := fittedCell E M j * A.active
  have hT : Function.Commute T J := by
    intro v
    have hTcoord (w : x.H.E) : F.coordinates (T w) (some i) =
        F.coordinates (E.P U (A.active w)) (some i) -
          F.coordinates (E.P L (A.active w)) (some i) := by
      change F.coordinates (E.P D (A.active w)) (some i) = _
      rw [hDiff, sub_apply, map_sub]
      rfl
    have hCoordEq : F.coordinates (T (J v)) (some i) = F.coordinates (J (T v)) (some i) := by
      rw [coordinates_isometry F (some i) J hRow, hTcoord, hTcoord, map_sub,
        hBoundary (hb.trans hbe) he, hBoundary hb (hbe.le.trans he)]
    have hVal := congrArg Subtype.val hCoordEq
    rw [F.coordinates_apply, F.coordinates_apply, hRow (T v)] at hVal
    change F.row i (T (J v)) = J (F.row i (T v)) at hVal
    rw [show F.row i (T (J v)) = T (J v) from DFunLike.congr_fun hInside (J v),
      show F.row i (T v) = T v from DFunLike.congr_fun hInside v] at hVal
    exact hVal
  have hExterior : fittedCell E M j = T + x.F.charge.P D * (1 - A.active) := by
    rw [← hOutside D hD]
    change E.P D = E.P D * A.active + E.P D * (1 - A.active)
    rw [← mul_add, add_sub_cancel, mul_one]
  have hFreeCell : Function.Commute (x.F.charge.P D) J := by
    change Function.Commute (fittedCell x.F.charge M j) J
    rw [charge_fittedCell_free x]
    exact hEnergy _ (UpperClock.cellEvent_measurable c M j)
  rw [hExterior]
  exact commute_add J hT (commute_mul J hFreeCell (commute_sub J (commute_one J) hA))

end QG.Scalar.Scattering
