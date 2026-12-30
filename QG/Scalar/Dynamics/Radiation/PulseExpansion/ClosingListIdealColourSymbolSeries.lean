import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks

/-! Summing the two adjacent bands on the full coherent graph. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert}

private theorem idealColour_count_graph (S : Sectors H) (h q : ℝ) (n : ℕ) {v z : H.E}
    (hv : Graph ((S.fock h).energy.power q) v z) :
    Graph ((S.fock h).energy.power q) (orderedCount S n v) (orderedCount S n z) := by
  unfold Spectrum.power at hv ⊢
  rw [S.energy_graph (by fun_prop)] at hv ⊢
  intro j
  by_cases hj : j = n
  · subst j
    filter_upwards [orderedCount_wave_same S n z, orderedCount_wave_same S n v, hv n] with k hz hu he
    rw [hz, hu, he]
  · filter_upwards [orderedCount_wave_other S hj z, orderedCount_wave_other S hj v] with k hz hu
    simp only [hz, hu, Pi.zero_apply, smul_zero]

/-- Exact counts converge in both coordinates of the energy graph, so every
operator with a fixed graph bound can be evaluated by count truncation. -/
theorem idealColourSymbol_count_tendsto (S : Sectors H) (h q : ℝ)
    (T : ((S.fock h).energy.power q).domain →ₗ[ℂ] H.E) {C D : ℝ}
    (hBound : ∀ (u : ((S.fock h).energy.power q).domain) {z : H.E}, Graph ((S.fock h).energy.power q) (u : H.E) z → ‖T u‖ ≤ C * ‖(u : H.E)‖ + D * ‖z‖)
    (v : ((S.fock h).energy.power q).domain) :
    ∃ V : ℕ → ((S.fock h).energy.power q).domain,
      (∀ n, (V n : H.E) = orderedCount S n (v : H.E)) ∧
      Tendsto (fun k => ∑ n ∈ Finset.range k, T (V n)) atTop (𝓝 (T v)) := by
  let E := (S.fock h).energy.power q
  let z := E v
  have hz : Graph E (v : H.E) z := ⟨v.property, rfl⟩
  have hPart (n : ℕ) := idealColour_count_graph S h q n hz
  let V (n : ℕ) : E.domain := ⟨_, (hPart n).1⟩
  refine ⟨V, fun _ => rfl, ?_⟩
  let A (k : ℕ) := ∑ n ∈ Finset.range k, V n
  let W (k : ℕ) := ∑ n ∈ Finset.range k, orderedCount S n z
  have hGraph (k : ℕ) :
      Graph E ((A k - v : E.domain) : H.E) (W k - z) := by
    have hEach (n : ℕ) : E (V n) = orderedCount S n z := by
      obtain ⟨_, he⟩ := hPart n
      exact he
    refine ⟨(A k - v).property, ?_⟩
    change E.toFun (A k - v) = W k - z
    have he (n : ℕ) : E.toFun (V n) = orderedCount S n z := hEach n
    simp only [A, W, map_sub, map_sum, he]
    rfl
  have ht (u : H.E) : Tendsto (fun k => ∑ n ∈ Finset.range k, orderedCount S n u) atTop (𝓝 u) :=
    (wickVertexDyadic_numberSector_sum S u).tendsto_sum_nat
  have hRaw : Tendsto (fun k => ‖((A k - v : E.domain) : H.E)‖) atTop (𝓝 0) := by
    simpa only [Submodule.coe_sub, A, Submodule.coe_sum] using
      tendsto_iff_norm_sub_tendsto_zero.mp (ht (v : H.E))
  have hWeighted : Tendsto (fun k => ‖W k - z‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (ht z)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hTop : Tendsto (fun k => C * ‖((A k - v : E.domain) : H.E)‖ + D * ‖W k - z‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hRaw.const_mul C).add (hWeighted.const_mul D)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
    (fun _ => norm_nonneg _) (fun k => by
      simpa only [A, map_sub, map_sum] using hBound (A k - v) (hGraph k))

/-- Summation of the adjacent bands uses their respective input offsets,
one for splitting and two for merging. -/
theorem idealColourSymbol_sum (S : Sectors H) (a b : Amp) (v : ℕ → H.E) (y : H.E)
    (hy : Tendsto (fun k => ∑ n ∈ Finset.range k, v n) atTop (𝓝 y))
    (U D : ℂ)
    (hUp : ∀ m, ⟪datedGapPower S (2+m) a, v (1+m)⟫_ℂ =
      (pairAmp a b ^ m / m.factorial) * U)
    (hDown : ∀ m, ⟪datedGapPower S (1+m) a, v (2+m)⟫_ℂ =
      (pairAmp a b ^ m / m.factorial) * D)
    (hOff : ∀ i j : ℕ, (¬∃ m : ℕ, (i = 2+m ∧ j = 1+m) ∨ (i = 1+m ∧ j = 2+m)) →
      ⟪datedGapPower S i a, v j⟫_ℂ = 0) :
    ⟪S.expVec a, y⟫_ℂ = Complex.exp (pairAmp a b) * (U + D) := by
  let s (m : ℕ) := pairAmp a b ^ m / m.factorial
  let F (n : ℕ) := if 1 ≤ n then s (n-1) * U else 0
  let G (n : ℕ) := if 2 ≤ n then s (n-2) * D else 0
  have hTerm (n : ℕ) : ⟪S.expVec a, v n⟫_ℂ = F n + G n := by
    have hSum : HasSum (fun j => ⟪datedGapPower S j a, v n⟫_ℂ) ⟪S.expVec a, v n⟫_ℂ :=
      (wickVertexDyadic_numberSector_sum S (S.expVec a)).mapL (innerSLFlip ℂ (v n))
    have hUF := hasSum_ite_eq (n+1) (F n)
    have hDG := hasSum_ite_eq (n-1) (G n)
    apply hSum.unique
    refine (hUF.add hDG).congr_fun fun j => ?_
    symm
    change (if j = n+1 then F n else 0) + (if j = n-1 then G n else 0) =
      ⟪datedGapPower S j a, v n⟫_ℂ
    by_cases hj : j = n+1
    · have hn : j ≠ n-1 := by omega
      rw [ite_eq_left hj, ite_eq_right hn, add_zero]
      by_cases h : 1 ≤ n
      · have ha : j = 2+(n-1) := by omega
        have hb : n = 1+(n-1) := by omega
        simpa only [F, ite_eq_left h, ← ha, ← hb, s] using (hUp (n-1)).symm
      · dsimp only [F]
        rw [ite_eq_right h, hOff j n (by omega)]
    · by_cases hk : j = n-1
      · rw [ite_eq_right hj, ite_eq_left hk, zero_add]
        by_cases h : 2 ≤ n
        · have ha : j = 1+(n-2) := by omega
          have hb : n = 2+(n-2) := by omega
          simpa only [G, ite_eq_left h, ← ha, ← hb, s] using (hDown (n-2)).symm
        · dsimp only [G]
          rw [ite_eq_right h, hOff j n (by omega)]
      · rw [ite_eq_right hj, ite_eq_right hk, add_zero, hOff j n (by omega)]
  have hExp : HasSum s (Complex.exp (pairAmp a b)) := by
    simpa only [s, exponential_inner] using exponential_sum a b
  have hF : HasSum F (Complex.exp (pairAmp a b) * U) := by
    have hShift : HasSum (fun n => F (n+1)) (Complex.exp (pairAmp a b) * U) := by
      simpa only [F, show ∀ n : ℕ, 1 ≤ n+1 by omega, ite_true, Nat.add_sub_cancel] using
        hExp.mul_right U
    simpa [F] using (hasSum_nat_add_iff (f := F) 1).mp hShift
  have hG : HasSum G (Complex.exp (pairAmp a b) * D) := by
    have hShift : HasSum (fun n => G (n+2)) (Complex.exp (pairAmp a b) * D) := by
      simpa only [G, show ∀ n : ℕ, 2 ≤ n+2 by omega, ite_true, Nat.add_sub_cancel] using
        hExp.mul_right D
    simpa [G, Finset.sum_range_succ] using (hasSum_nat_add_iff (f := G) 2).mp hShift
  have hActual : Tendsto (fun k => ∑ n ∈ Finset.range k, ⟪S.expVec a, v n⟫_ℂ)
      atTop (𝓝 ⟪S.expVec a, y⟫_ℂ) := by
    simpa only [inner_sum] using tendsto_const_nhds.inner hy
  rw [mul_add]
  exact tendsto_nhds_unique hActual (((hF.add hG).congr_fun hTerm).tendsto_sum_nat)

end QG.Scalar.Dynamics.Radiation
