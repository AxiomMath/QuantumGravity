import QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalKernel

/-! The common visibility threshold gives the same positive laboratory
floor for both literal rows of the outer colour generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private outerDyadic outerVisibleCarrierObservable outerVisibleCarrier_mem
  outerVisible_le_total from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c}

private theorem outer_selected_energy_floor {first j n : ℕ} {k : Shell n}
    (h : outerVisibleSelected c first j k) :
    c.mass * outerDyadic first ≤ (freeTotal c.hbar k).1 := by
  rw [reached_prefix_energy_eq]
  refine mul_le_mul_of_nonneg_left ?_ reached_prefix_mass_pos.le
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.1.1).trans
    (h.1.2.trans (outerVisible_le_total c j k))

private theorem outer_observable_zero_below (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : ShellObservable ℝ) {d : ℝ}
    (hA : ∀ n (k : Shell n), A.value n k ∈ ({1} : Set ℝ) → d ≤ (freeTotal c.hbar k).1)
    {v : x.H.E} (hv : x.F.energy.P (Iio d) v = v) :
    (A.spectral S).P {1} v = 0 := by
  apply S.ext
  intro n
  have hEnergy := energy_wave (x := x) (measurableSet_Iio (a := d)) n v
  rw [hv, hF] at hEnergy
  filter_upwards [A.spectral_event S {1} (measurableSet_singleton 1) n v,
    hEnergy, wave_zero S n] with k hAevent hE hZero
  rw [hAevent, hZero]
  by_cases hk : A.value n k ∈ ({1} : Set ℝ)
  · rw [ite_eq_left hk]
    exact hE.trans (ite_eq_right (not_lt.mpr (hA n k hk)))
  · exact ite_eq_right hk

/-- Both original position-independent guards vanish below the first
visible dyad, uniformly in particle count, dyadic window and stage. -/
theorem rareReturn_outer_physical_guards_below (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (first j : ℕ) (stage : ℕ → ℕ) (B price : ℝ) {v : x.H.E}
    (hv : x.F.energy.P (Iio (c.mass * (2 : ℝ)^first)) v = v) :
    outerVisibleCarrierProjection S c first j stage v = 0 ∧
      outerSubtractionProjection S c first B price v = 0 := by
  constructor
  · exact outer_observable_zero_below S hF (outerVisibleCarrierObservable c first j stage)
      (fun _ k hk => outer_selected_energy_floor ((outerVisibleCarrier_mem c first j stage k).mp hk).1)
      hv
  · apply outer_observable_zero_below S hF (outerSubtractionObservable c first B price) _ hv
    intro n k hk
    obtain ⟨i, hi, _, _⟩ := ((outerSubtraction_mem c first B price k).mp hk).2.2
    exact outer_selected_energy_floor hi

/-- The exact closed generator of an interval-compressed literal outer
colour has zero graph on the initial energy slab. The conclusion has
no occupation bound and uses the same floor for the uncut common row
and the two polarized orientations. -/
theorem rareReturn_outer_physical_colour_floor (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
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
    {v : x.H.E} (hv : x.F.energy.P (Iio (c.mass * (2 : ℝ)^first)) v = v) :
    Graph G.operator v 0 := by
  let E := x.F.energy
  let I := Iio (c.mass * outerDyadic first)
  let u (d : ℕ) : x.H.E := compressionInput x d d v
  have hU : Tendsto u atTop (𝓝 v) := by
    refine (spectrum_Iic_tendsto x.F.number v).congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (c.mass * outerDyadic first)] with d hd
    change x.F.number.P (Iic (d : ℝ)) v = (E.P (Iic (d : ℝ)) * x.F.number.P (Iic (d : ℝ))) v
    rw [(energy_number_commute x measurableSet_Iic measurableSet_Iic).eq]
    change x.F.number.P (Iic (d : ℝ)) v = x.F.number.P (Iic (d : ℝ)) (E.P (Iic (d : ℝ)) v)
    have hLe : I ⊆ Iic (d : ℝ) := fun _ he => (mem_Iio.mp he).le.trans hd
    have hCut : E.P (Iic (d : ℝ)) v = v := by
      calc
        E.P (Iic (d : ℝ)) v = (E.P (Iic (d : ℝ)) * E.P I) v :=
          congrArg (E.P (Iic (d : ℝ))) hv.symm
        _ = v := by
          rw [← E.inter _ _ measurableSet_Iic measurableSet_Iio, inter_eq_right.mpr hLe]
          exact hv
    rw [hCut]
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0) hU
  · refine Eventually.of_forall fun d => ?_
    have hPres {f : ℝ → ℂ} (hf : IsBoundedBorel f) {w : x.H.E}
        (hw : E.P I w = w) : E.P I (E.bounded f w) = E.bounded f w := by
      rw [← boundedInd E measurableSet_Iio, boundedMul E (indBB measurableSet_Iio) hf,
        mul_comm, ← boundedMul E hf (indBB measurableSet_Iio),
        boundedInd E measurableSet_Iio, hw]
    have hProj {J : Set ℝ} (hJ : MeasurableSet J) {w : x.H.E}
        (hw : E.P I w = w) : E.P I (E.P J w) = E.P J w := by
      rw [← boundedInd E hJ]
      exact hPres (indBB hJ) hw
    have hNum : E.P I (x.F.number.P (Iic (d : ℝ)) v) =
        x.F.number.P (Iic (d : ℝ)) v := by
      change (E.P I * x.F.number.P (Iic (d : ℝ))) v = _
      rw [(energy_number_commute x measurableSet_Iio measurableSet_Iic).eq]
      exact congrArg (x.F.number.P (Iic (d : ℝ))) hv
    have hV := hProj hA (hProj (measurableSet_Iic (a := (d : ℝ))) hNum)
    let D (j : ℕ) := outerVisibleCarrierProjection S c first j stage
    let P (j : ℕ) := outerSubtractionProjection S c first (B j) (price j)
    let R (j : ℕ) (v : x.H.E) :=
      P j (near j (middle j (T j (middle j (near j (P j v))))))
    let v' := E.P A (u d)
    have hD (j : ℕ) : D j v' = 0 :=
      (rareReturn_outer_physical_guards_below S hF first j stage (B j) (price j) hV).1
    have hR (j : ℕ) {f : ℝ → ℂ} (hf : IsBoundedBorel f) : R j (E.bounded f v') = 0 := by
      have hP : P j (E.bounded f v') = 0 :=
        (rareReturn_outer_physical_guards_below S hF first j stage (B j) (price j) (hPres hf hV)).2
      simp only [R, hP, map_zero]
    have hLeft : (∑ j ∈ common d, D j (K j (D j v'))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp only [hD j, map_zero]
    have hRight : (∑ j ∈ subtracted d, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) v')) +
          E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) v')))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      obtain ⟨hχj, hWide⟩ := hχ d j hj
      have hSquare : IsBoundedBorel (fun e => χ j e * χ j e) := bbMul hχj hχj
      rw [hR j hWide, hR j hSquare, map_zero, map_zero, add_zero, smul_zero]
    have hg := hRead d (u d) (compressionInput_energy d d v) (compressionInput_count d d v)
    change Graph G.operator (u d) (E.P A ((∑ j ∈ common d, D j (K j (D j v'))) +
      ∑ j ∈ subtracted d, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) v')) +
          E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) v'))))) at hg
    simpa only [hLeft, hRight, add_zero, map_zero] using hg
  · exact Eventually.of_forall fun _ => rfl

end QG.Scalar.Fields
