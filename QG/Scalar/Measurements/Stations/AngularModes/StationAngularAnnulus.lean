import QG.Scalar.Measurements.Stations.AngularModes.StationAngularCarrier
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMenu
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMixBound

/-! Uniform estimates after the odd multiplier and the actual Gram correction. -/

open QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Every corrected column decays faster than any power of N + ℓ
off the degree annulus. The same constant works when the two frequency
intervals are narrowed inside the given aperture. -/
theorem stationAngularAnnulus {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ r : ℕ, ∃ C ≥ (0:ℝ), ∀ {l A u Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l A u Δ K W ε k),
        l+A ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ i (m : ModeIndex), (m.degree:ℝ) < d*N ∨ D*N < (m.degree:ℝ) →
          ((N:ℝ)+m.degree)^r * |M.menu.column i m| ≤ C := by
  obtain ⟨B,hB,hSym⟩ := stationAngularFive_symbol T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK r
  choose C hC h using fun j => (T j).carrier_bound ha hv hd hD hlo hhi (hSym ha j) (r+2)
  have hSum : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => hC j
  refine ⟨δ*K*(∑ j, C j),by positivity,?_⟩
  intro l A u Δ ε W N k M hl hu hvu hc i m hm
  let G := M.grid
  let j := i.2.2
  have hN : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr G.scale
  have hCard : (Fintype.card (Fin k.cols × Fin k.s):ℝ) ≤ δ*(N:ℝ)^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hc
  have hRaw (i : Fin k.cols × Fin k.s) :
      (N:ℝ)^2 * ((N:ℝ)+m.degree)^r *
        |stationOddColumn Barriers.modes ((T j).raw N (G.m i)) m| ≤ ∑ e, C e := by
    have h₁ := (G.freq i).1
    have h₂ := (G.freq i).2.1
    have hX : |(p:ℝ)*(G.m i).1/N| ≤ a := by
      rw [abs_of_pos (G.aperture.1.trans h₁.1)]
      exact h₁.2.le.trans hl
    have hY : |(p:ℝ)*(G.m i).2/N| ≤ a := by
      rw [abs_of_pos (G.aperture.2.2.1.trans h₂.1)]
      exact h₂.2.le.trans hu
    have hCarrier := h j hN hX hY (hvu.trans h₂.1.le) ⟨m.degree,m.component⟩ hm
    exact ((T j).raw_read_bound hN (hC j) (G.m i) m r hCarrier).trans
      (Finset.single_le_sum (f := C) (fun e _ => hC e) (Finset.mem_univ j))
  rw [StationOddMenu.column,M.test]
  exact stationAngularMix_bound (fun i => (T j).raw N (G.m i))
    (fun i => ((T j).raw_supported N (G.m i)).1.continuous)
    (M.mix j) Barriers.modes m (by positivity) (zero_lt_one.trans_le hN) hSum
    (M.norm j) hCard hRaw (i.1,i.2.1)

end QG.Scalar.Measurements.Stations
