import QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalFloor
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicInstall
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate

/-! The common and subtracted outer rows vanish on bounded, sufficiently
soft spectra, uniformly over every physical row index. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open private outerDyadic outerVisibleCut outerVisibleCarrierObservable outerVisibleCarrier_mem
  outerVisible_le_total from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

open private energy_bounded_wave from QG.Boson.JointFlight
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private incident_cap_of_wave
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c}

private theorem outgoing_outer_selected_absurd {first j n : ℕ} {p : Shell n}
    {a : ℝ} (he : (freeTotal c.hbar p).1 ≤ c.mass*a)
    (hLeg : ∀ i, frequency c (p i) < (a^4)⁻¹)
    (hj : outerVisibleSelected c first j p) : False := by
  rw [reached_prefix_energy_eq] at he
  have hCap : Body.energy c p ≤ a :=
    (le_of_mul_le_mul_left he (reached_prefix_mass_pos (c := c)))
  have hr : 0 < outerDyadic j := by
    dsimp only [outerDyadic]
    positivity
  have hrCap : outerDyadic j ≤ a := hj.1.2.trans ((outerVisible_le_total c j p).trans hCap)
  have hCut : (a^4)⁻¹ ≤ outerVisibleCut j :=
    inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hrCap _)
  have hZero : rareReturn_outerVisibleEnergy c (outerVisibleCut j) p = 0 := by
    unfold rareReturn_outerVisibleEnergy
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (not_le_of_gt ((hLeg i).trans_le hCut))
  exact hr.not_ge (hj.1.2.trans_eq hZero)

/-- The right support projections of the literal common and polarized
subtracted outer colour are zero on the same bounded soft vector.
Here the sum of the energies may grow with the cap and the one-leg
ceiling uses the inverse fourth power of that cap in Planck units. -/
theorem rareReturn_outgoing_outer_soft_guards (S : Sectors x.H)
    (first j : ℕ) (stage : ℕ → ℕ) (B price : ℝ) {a : ℝ}
    {v : x.H.E}
    (hv : ∀ n, ∀ᵐ p ∂volume, S.wave n v p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) :
    outerVisibleCarrierProjection S c first j stage v = 0 ∧
      outerSubtractionProjection S c first B price v = 0 := by
  have hZero (A : ShellObservable ℝ)
      (hA : ∀ n (p : Shell n), A.value n p ∈ ({1} : Set ℝ) →
        ∃ k, outerVisibleSelected c first k p) : (A.spectral S).P {1} v = 0 := by
    apply S.ext
    intro n
    filter_upwards [A.spectral_event S {1} (measurableSet_singleton 1) n v, wave_zero S n, hv n]
      with p hEvent h0 hs
    rw [hEvent,h0]
    split
    · by_contra hne
      obtain ⟨he,hLeg⟩ := hs hne
      obtain ⟨k,hk⟩ := hA n p ‹_›
      exact outgoing_outer_selected_absurd he hLeg hk
    · rfl
  constructor
  · exact hZero (outerVisibleCarrierObservable c first j stage) (fun _ p hp =>
      ⟨j, ((outerVisibleCarrier_mem c first j stage p).mp hp).1⟩)
  · refine hZero (outerSubtractionObservable c first B price) (fun _ p hp => ?_)
    obtain ⟨k,hk,_,_⟩ := ((outerSubtraction_mem c first B price p).mp hp).2.2
    exact ⟨k,hk⟩

private theorem outgoing_outer_soft_multiplier (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) {v : x.H.E} {a : ℝ}
    (hv : ∀ n, ∀ᵐ p ∂volume, S.wave n v p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) :
    ∀ n, ∀ᵐ p ∂volume, S.wave n (x.F.energy.bounded f v) p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹ := by
  intro n
  rw [hF]
  filter_upwards [energy_bounded_wave S (h := c.hbar) hf n v, hv n] with p hp hSoft hne
  apply hSoft
  intro hzero
  exact hne (by rw [hp, hzero, smul_zero])

private theorem outgoing_outer_soft_numberCut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : ℕ) {v : x.H.E} {a : ℝ}
    (hv : ∀ n, ∀ᵐ p ∂volume, S.wave n v p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) :
    ∀ n, ∀ᵐ p ∂volume, S.wave n (x.F.number.P (Iic (d : ℝ)) v) p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹ := by
  intro n
  rw [hF]
  have hCount := (S.fock c.hbar).count (Iic (d : ℝ)) measurableSet_Iic n v
  change ∀ᵐ p ∂volume, S.wave n ((S.fock c.hbar).number.P (Iic (d : ℝ)) v) p =
    (if (n : ℝ) ∈ Iic (d : ℝ) then S.wave n v p else 0) at hCount
  filter_upwards [hCount, hv n] with p hp hSoft hne
  apply hSoft
  intro hzero
  exact hne (by simp only [hp, hzero, ite_self])

/-- The exact interval-compressed outer colour generator vanishes on the
bounded ultrasoft input. Both right guards vanish after the physical
count and energy core cut and the signed cutoff multipliers. -/
theorem rareReturn_outgoing_outer_soft_colour_kernel (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar)
    (G : Spectrum x.H) (first : ℕ) (stage : ℕ → ℕ)
    {A : Set ℝ} (hA : MeasurableSet A)
    (common subtracted : ℕ → Finset ℕ) (B price : ℕ → ℝ)
    (K near middle T : ℕ → Op x.H) (χ χwide : ℕ → ℝ → ℂ)
    (hχ : ∀ d j, j ∈ subtracted d → IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j))
    (hRead : ∀ (d : ℕ) (u : x.H.E), boundedEnergy x d u → finiteCount x d u →
      let E := x.F.energy
      let D (j : ℕ) := outerVisibleCarrierProjection S c first j stage
      let P (j : ℕ) := outerSubtractionProjection S c first (B j) (price j)
      let R (j : ℕ) (v : x.H.E) :=
        P j (near j (middle j (T j (middle j (near j (P j v))))))
      let v := E.P A u
      Graph G.operator u (E.P A
        ((∑ j ∈ common d, D j (K j (D j v))) +
          ∑ j ∈ subtracted d, (1/2 : ℂ) •
            (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) v)) +
              E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) v))))))
    {v : x.H.E} {a : ℝ}
    (hSoft : ∀ n, ∀ᵐ p ∂volume, S.wave n v p ≠ 0 →
      (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) :
    Graph G.operator v 0 := by
  have hv : x.F.energy.P (Iic (c.mass*a)) v = v := by
    apply incident_cap_of_wave
    intro n
    rw [hF]
    filter_upwards [hSoft n] with p hp hgt
    by_contra hne
    exact hgt.not_ge (hp hne).1
  let E := x.F.energy
  let u (d : ℕ) : x.H.E := compressionInput x d d v
  have hU : Tendsto u atTop (𝓝 v) := by
    refine (spectrum_Iic_tendsto x.F.number v).congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (c.mass*a)] with d hd
    change x.F.number.P (Iic (d : ℝ)) v = (E.P (Iic (d : ℝ)) * x.F.number.P (Iic (d : ℝ))) v
    rw [← (number_energy_commute x d d).eq]
    change x.F.number.P (Iic (d : ℝ)) v = x.F.number.P (Iic (d : ℝ)) (E.P (Iic (d : ℝ)) v)
    have hFix : E.P (Iic (d : ℝ)) v = v := by
      calc
        _ = (E.P (Iic (d : ℝ)) * E.P (Iic (c.mass*a))) v :=
          congrArg (E.P (Iic (d : ℝ))) hv.symm
        _ = v := by
          rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
            inter_eq_right.mpr (Iic_subset_Iic.mpr hd)]
          exact hv
    rw [hFix]
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0) hU
  · refine Eventually.of_forall fun d => ?_
    let D (j : ℕ) := outerVisibleCarrierProjection S c first j stage
    let P (j : ℕ) := outerSubtractionProjection S c first (B j) (price j)
    let R (j : ℕ) (w : x.H.E) := P j (near j (middle j (T j (middle j (near j (P j w))))))
    let w := E.P A (u d)
    have hProj {J : Set ℝ} (hJ : MeasurableSet J) {z : x.H.E}
        (hz : ∀ n, ∀ᵐ p ∂volume, S.wave n z p ≠ 0 →
          (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) :
        ∀ n, ∀ᵐ p ∂volume, S.wave n (E.P J z) p ≠ 0 →
          (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹ := by
      rw [← boundedInd _ hJ]
      exact outgoing_outer_soft_multiplier S hF (indBB hJ) hz
    have hw : ∀ n, ∀ᵐ p ∂volume, S.wave n w p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹ :=
      hProj hA (hProj (measurableSet_Iic (a := (d : ℝ)))
        (outgoing_outer_soft_numberCut S hF d hSoft))
    have hD (j : ℕ) : D j w = 0 :=
      (rareReturn_outgoing_outer_soft_guards S first j stage (B j) (price j) hw).1
    have hR (j : ℕ) {f : ℝ → ℂ} (hf : IsBoundedBorel f) : R j (E.bounded f w) = 0 := by
      have hP : P j (E.bounded f w) = 0 :=
        (rareReturn_outgoing_outer_soft_guards S first j stage (B j) (price j)
          (outgoing_outer_soft_multiplier S hF hf hw)).2
      simp only [R, hP, map_zero]
    have hLeft : (∑ j ∈ common d, D j (K j (D j w))) = 0 := by
      exact Finset.sum_eq_zero fun j _ => by rw [hD, map_zero, map_zero]
    have hRight : (∑ j ∈ subtracted d, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
          E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w)))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hNarrow, hWide⟩ := hχ d j hj
      have hSquare : IsBoundedBorel (fun e => χ j e * χ j e) := bbMul hNarrow hNarrow
      rw [hR j hWide, hR j hSquare, map_zero, map_zero, zero_add, smul_zero]
    have hg := hRead d (u d) (compressionInput_energy d d v) (compressionInput_count d d v)
    change Graph G.operator (u d) (E.P A ((∑ j ∈ common d, D j (K j (D j w))) +
      ∑ j ∈ subtracted d, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
          E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w))))) at hg
    simpa only [hLeft, hRight, add_zero, map_zero] using hg
  · exact Eventually.of_forall fun _ => rfl

/-- The corrected dyadic colour fixes the entered vector if the literal
slab generators vanish on its projections and the full and diagonal
boundary flows fix it on their boundary projections. The conclusion
covers the inverse colour with the same input. -/
theorem rareReturn_outgoing_outer_dyadic_fixes_of_kernels {B : ℝ} (hB : 0 < B)
    (Z : ℕ → Spectrum x.H) {G : Spectrum x.H}
    (U : ℝ → Unitary x.H x.H) (hU : Stone G U)
    (C : Unitary x.H x.H) (full diag : ℕ → Unitary x.H x.H)
    (hGraph : ∀ j v w, x.F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      (Graph G.operator v w ↔ Graph (Z j).operator v w))
    (hCOff : ∀ v, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hC : ∀ j v, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      diag j (full j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)))
    (t : ℝ) (v : x.H.E)
    (hZ : ∀ j, Graph (Z j).operator (x.F.energy.P (rareReturn_outerDyadicSlab B j) v) 0)
    (hFull : ∀ j, full j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)
    (hDiag : ∀ j, diag j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) :
    (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  let E := x.F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let D := ⋃ j, J j
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hPart (j : ℕ) : E.P (I j) (E.P (I j) v) = E.P (I j) v := by
    change (E.P (I j) * E.P (I j)) v = _
    rw [← E.inter _ _ (hI j) (hI j), inter_self]
  have hUInt (j : ℕ) : U t (E.P (I j) v) = E.P (I j) v :=
    (rareReturn_outer_stone_fixes_kernel hU ((hGraph j _ 0 (hPart j)).mpr (hZ j)) t).1
  have hSumI : HasSum (fun j => E.P (I j) v) v := by
    simpa only [I, hCover, E.unit, one_apply_eq_self] using E.add I hI hId v
  have hUfixed : U t v = v := by
    have hSum := hSumI.mapL (unitaryOp (U t))
    change HasSum (fun j => U t (E.P (I j) v)) (U t v) at hSum
    have hSum' : HasSum (fun j => E.P (I j) v) (U t v) := by
      simpa only [hUInt] using hSum
    exact hSum'.unique hSumI
  have hSumJ := E.add J hJ hJd v
  have hCpiece (j : ℕ) : C (E.P (J j) v) = E.P (J j) v := by
    rw [hC, hFull, hDiag]
  have hCsum : C (E.P D v) = E.P D v := by
    have hSum := hSumJ.mapL (unitaryOp C)
    change HasSum (fun j => C (E.P (J j) v)) (C (E.P D v)) at hSum
    exact (by simpa only [hCpiece] using hSum : HasSum (fun j => E.P (J j) v) (C (E.P D v))).unique hSumJ
  have hCfixed : C v = v := by
    conv_lhs => rw [← response_projection_complement D (MeasurableSet.iUnion hJ) v, C.map_add]
    rw [hCsum, hCOff, response_projection_complement D (MeasurableSet.iUnion hJ) v]
  have hFix : (C.trans (U t)) v = v := by
    rw [LinearIsometryEquiv.trans_apply, hCfixed, hUfixed]
  exact ⟨hFix, (C.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields
