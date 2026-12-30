import QG.Cutoffs.Identification
import QG.Scalar.Scattering.DatedPackets.FieldJoinSupport
import QG.Scalar.Scattering.Products.OrderedFinite

/-! The closed generator graph on vectors with fixed occupation and free-energy clips. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition Spectral
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower
open private fieldJoinSupport_colourClear fieldJoinSupport_colour_wave
  from QG.Scalar.Scattering.DatedPackets.FieldJoinSupport

private theorem datedColour_mask_commute {H : Hilbert} (S : Sectors H) (P Q : Op H)
    (A B : ∀ n, Shell n → Prop)
    (hP : ∀ n u, ∀ᵐ k ∂volume, S.wave n (P u) k = if A n k then S.wave n u k else 0)
    (hQ : ∀ n u, ∀ᵐ k ∂volume, S.wave n (Q u) k = if B n k then S.wave n u k else 0)
    (v : H.E) : P (Q v) = Q (P v) := by
  apply S.ext
  intro n
  filter_upwards [hP n (Q v), hQ n v, hQ n (P v), hP n v] with k hp hq hq' hp'
  rw [hp, hq, hq', hp']
  by_cases ha : A n k <;> by_cases hb : B n k <;> simp only [ha, hb, ↓reduceIte]

private theorem datedColour_energy_wave {H : Hilbert} (S : Sectors H) (ħ D : ℝ)
    (n : ℕ) (u : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.fock ħ).energy.P (Iic D) u) k =
      if (freeTotal ħ k).1 ≤ D then S.wave n u k else 0 := by
  have h := (S.fock ħ).particles (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n u
  rw [← (S.fock ħ).totalEnergy (Iic D) measurableSet_Iic] at h
  exact h

/-- The prefix graph on the increasing colour-tail windows and the uniform
bound on the joint clip give strong convergence to the closed generator there. -/
theorem datedColour_graph {H : Hilbert} (S : Sectors H) (d : ℕ)
    (J : ℕ → ℝ) (i : Fin 2) {G : Spectrum H} (ħ : ℝ) (M : ℕ → Op H)
    {D E K : ℝ} {m : ℕ} (he : E ≤ D) (hk : 0 ≤ K)
    (hg : ∀ j v, wickVertexDyadic_colourTailVacuum S d J i.val j v = v →
      (S.fock ħ).energy.P (Set.Iic D) v = v → Graph G.operator v (M j v))
    (hb : ∀ j v, v ∈ orderedLow S m →
      (S.fock ħ).energy.P (Set.Iic E) v = v → ‖M j v‖ ≤ K * ‖v‖)
    (v : H.E) (hN : v ∈ orderedLow S m)
    (hv : (S.fock ħ).energy.P (Set.Iic E) v = v) :
    ∃ w, Graph G.operator v w ∧
      Tendsto (fun j => M j v) atTop (𝓝 w) ∧ ‖w‖ ≤ K * ‖v‖ := by
  let Q := wickVertexDyadic_colourTailVacuum S d J i.val
  let A := (S.fock ħ).energy
  have hQlim : Tendsto (fun j => Q j v) atTop (𝓝 v) :=
    wickVertexDyadic_colourTailVacuum_tendsto S d J i.val v
  have hAbsorb (j k : ℕ) (hjk : j ≤ k) : Q k (Q j v) = Q j v :=
    DFunLike.congr_fun (wickVertexDyadic_colourTailVacuum_absorb S d J i.val hjk).1 v
  have hCount (j : ℕ) : Q j v ∈ orderedLow S m := by
    intro n hn
    have hWave (k : ℕ) (u : H.E) :
        ∀ᵐ q ∂volume, S.wave k (orderedCount S n u) q =
          if k = n then S.wave k u q else 0 := orderedCount_wave S n k u
    have hCommute := datedColour_mask_commute S (orderedCount S n) (Q j) (fun k _ => k = n)
      (fieldJoinSupport_colourClear d J i.val j) (by
        intro k u
        filter_upwards [hWave k u] with q h
        by_cases hkn : k = n <;> simpa only [hkn, ↓reduceIte] using h)
      (fieldJoinSupport_colour_wave S d J i.val j) v
    rw [hCommute, hN n hn, map_zero]
  have hEnergy (j : ℕ) : A.P (Iic E) (Q j v) = Q j v := by
    rw [datedColour_mask_commute S (A.P (Iic E)) (Q j) (fun _ k => (freeTotal ħ k).1 ≤ E)
      (fieldJoinSupport_colourClear d J i.val j) (datedColour_energy_wave S ħ E)
      (fieldJoinSupport_colour_wave S d J i.val j), hv]
  have hWindow (j : ℕ) : A.P (Iic D) (Q j v) = Q j v := by
    calc
      A.P (Iic D) (Q j v) = A.P (Iic D) (A.P (Iic E) (Q j v)) := by rw [hEnergy j]
      _ = Q j v := by
        rw [← mul_apply_eq_comp, ← A.inter _ _ measurableSet_Iic measurableSet_Iic,
          inter_eq_right.mpr (Iic_subset_Iic.mpr he), hEnergy j]
  have hGraph (j k : ℕ) (hjk : j ≤ k) : Graph G.operator (Q j v) (M k (Q j v)) :=
    hg k (Q j v) (hAbsorb j k hjk) (hWindow j)
  have hError (j k : ℕ) : dist (M k v) (M k (Q j v)) ≤ K * ‖v - Q j v‖ := by
    rw [dist_eq_norm, ← map_sub]
    exact hb k _ ((orderedLow S m).sub_mem hN (hCount j)) (by rw [map_sub, hv, hEnergy j])
  have hZero : Tendsto (fun j => K * ‖v - Q j v‖) atTop (𝓝 0) := by
    simpa [Real.norm_of_nonneg hk] using
      (((tendsto_const_nhds (x := v)).sub hQlim).norm.const_mul ‖K‖)
  have hDist (j k : ℕ) (hjk : j ≤ k) :
      dist (M k v) (M j v) ≤ 2 * (K * ‖v - Q j v‖) := by
    have hSame := graphUnique (hGraph j k hjk) (hGraph j j le_rfl)
    have hOther : dist (M k (Q j v)) (M j v) ≤ K * ‖v - Q j v‖ := by
      rw [hSame, dist_comm]
      exact hError j j
    calc
      _ ≤ dist (M k v) (M k (Q j v)) + dist (M k (Q j v)) (M j v) :=
        dist_triangle _ _ _
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (hError j k) hOther
  have hCauchy : CauchySeq fun j => M j v := by
    have hZero' : Tendsto (fun j => 2 * (K * ‖v - Q j v‖)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hZero.const_mul (2 : ℝ)
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN'⟩ := eventually_atTop.mp (hZero'.eventually_lt_const hε)
    refine ⟨N, fun k hk' j hj => ?_⟩
    rcases le_total j k with hjk | hkj
    · exact (hDist j k hjk).trans_lt (hN' j hj)
    · rw [dist_comm]
      exact (hDist k j hkj).trans_lt (hN' k hk')
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hClipped : Tendsto (fun j => M j (Q j v)) atTop (𝓝 w) :=
    hw.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun j => hError j j) hZero)
  refine ⟨w, Cutoffs.fixedGraphLimit (multClosed _ freqMeas)
    (Eventually.of_forall fun j => hGraph j j le_rfl) hQlim hClipped, hw, ?_⟩
  exact le_of_tendsto hw.norm (Eventually.of_forall fun j => hb j v hN hv)

end QG.Scalar.Scattering
