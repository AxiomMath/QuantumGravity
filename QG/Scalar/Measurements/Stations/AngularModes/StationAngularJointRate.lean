import QG.Scalar.Measurements.Stations.AngularModes.StationAngularGramRate

/-! Control the cross-band costs of the simultaneous real normalization,
including the squared number of angular columns. -/

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem scaled_entry_cost {n δ K B N : ℝ} {r : ℕ}
    (hn : 0 ≤ n) (hδ : 0 < δ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hN : 1 ≤ N) (hc : n ≤ δ*N^2) (hLarge : 16*B^2*δ^2*K ≤ N) :
    let e := n^2 * (K/N^(r+5))
    B^2 * e ≤ 1/16 ∧ 2*B^3 * e ≤ (2*B^3*δ^2*K)/N^r := by
  intro e
  have hn₀ : 0 < N := zero_lt_one.trans_le hN
  have he : e ≤ δ^2*K/(N^r*N) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hc 2)
      (by positivity : 0 ≤ K/N^(r+5))).trans_eq ?_
    rw [pow_add]
    field_simp
  have hs : 1 ≤ N^r := one_le_pow₀ hN
  constructor
  · refine (mul_le_mul_of_nonneg_left he (sq_nonneg B)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < N^r*N)]
    linarith only [hLarge,mul_le_mul_of_nonneg_right hs hn₀.le]
  · refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*B^3)).trans ?_
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) hN)

/-- A single positive rapid bound pays for mixing between any two distinct
bands in the correction of each disk. The same raw entry bound supplies
the smallness test in the normalization. -/
theorem stationAngularJointRate {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) (L A u : ℝ) {D δ B : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (G : StationAngularLattice k p L A u D),
        (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∃ ζ ≥ (0:ℝ),
          (∀ d i j, i.2 ≠ j.2 →
            |stationAngularGram (fun t => (T d).raw N (G.m t)) i j| ≤ ζ) ∧
          B^2 * (((k.cols:ℝ)*k.s)^2 * ζ) ≤ 1/16 ∧
          2*B^3 * (((k.cols:ℝ)*k.s)^2 * ζ) ≤ ε N := by
  let good (N : ℕ) (a : ℝ) : Prop :=
    ∀ {k : Scale N} (G : StationAngularLattice k p L A u D), (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
      ∃ ζ ≥ (0:ℝ),
        (∀ d i j, i.2 ≠ j.2 → |stationAngularGram (fun t => (T d).raw N (G.m t)) i j| ≤ ζ) ∧
        B^2 * (((k.cols:ℝ)*k.s)^2 * ζ) ≤ 1/16 ∧ 2*B^3 * (((k.cols:ℝ)*k.s)^2 * ζ) ≤ a
  refine pilotRim_choose_rapid_bound good ?_ ?_
  · intro N a b ha hab k G hc
    obtain ⟨ζ,hζ,hg,hs,h⟩ := ha G hc
    exact ⟨ζ,hζ,hg,hs,h.trans hab⟩
  intro r
  choose C hC hGram using fun d => (T d).gram_rate L A u hD (r+5)
  let K := ∑ d, C d
  have hK : 0 ≤ K := Finset.sum_nonneg fun d _ => hC d
  refine ⟨2*B^3*δ^2*K,by positivity,?_⟩
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hNat.eventually_ge_atTop (16*B^2*δ^2*K)] with N hN hLarge
  intro k G hc
  have hN₁ : (1:ℝ) ≤ N := Nat.one_le_cast.mpr G.scale
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  refine ⟨K/(N:ℝ)^(r+5),by positivity,?_,
    scaled_entry_cost (by positivity) hδ hK hB hN₁ hc hLarge⟩
  intro d i j hij
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ)^(r+5)),mul_comm]
  exact (hGram d hN G i j hij).trans
    (Finset.single_le_sum (f := C) (fun e _ => hC e) (Finset.mem_univ _))

end QG.Scalar.Measurements.Stations
