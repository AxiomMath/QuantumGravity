import QG.Scalar.Scattering.DatedPackets.DatedLegFloor
import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailReduction

/-! Propagation of an individual leg floor through the scheduled colour. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice

/-- On a fixed low-energy and occupation window, a stronger input leg
floor implies the output leg floor at the inverse dating scale. -/
theorem datedColour_separation
    {N : ℕ} {c : Constants} {w : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H} {i : Fin 2}
    {R : WickShellRamp} {ρ : ℝ → ℝ} {U : ℕ → Op x.H}
    (hU : w.DatedWindow C R ρ S U) (hl : w.DatedLimit x S i U G)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m → boundedEnergy x E v →
      datedLegFloor S (L^(-1+ε)) v = v →
      datedLegFloor S (1/L) (datedColourApply G v) = datedColourApply G v := by
  obtain ⟨L₀, hL₀, hLimit⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hl m)).exists
  have hL₀pos : 0 < L₀ := zero_lt_one.trans_le hL₀
  refine ⟨c.hbar * (1/L₀), mul_pos c.quantum (one_div_pos.mpr hL₀pos), ?_⟩
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let D := (2*w.C₁+1)*((1 : ℕ)+1 : ℝ)
  let T := w.datedShell S U
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hStage (n : ℕ) : 1 ≤ ℓ n ∧ ℓ n ≤ 3 + Real.log (1+r n) :=
    colour_length (w.stage n).1 (w.stage n).2
  filter_upwards [poleDyad_annular (K := 6) (b := 1) (by norm_num) zero_lt_one hε,
    eventually_ge_atTop (1 : ℝ)] with L hTail hL v hv hE hIn
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let P := datedLegFloor S (1/L)
  let Q := datedLegFloor S (L^(-1+ε))
  let A := {k : Space3 | ‖k‖ ≤ 1/L}
  let B := {k : Space3 | ‖k‖ ≤ L^(-1+ε)}
  let ann (n : ℕ) := {k : Space3 | ‖k‖ ∈ Icc (1/(24*r n*ℓ n)) (6/r n)}
  have hA : MeasurableSet A := measurableSet_Iic.preimage continuous_norm.measurable
  have hB : MeasurableSet B := measurableSet_Iic.preimage continuous_norm.measurable
  have hRadii : 1/L ≤ L^(-1+ε) := by
    rw [Real.rpow_add hLpos, Real.rpow_neg_one, one_div]
    exact le_mul_of_one_le_right (inv_nonneg.mpr hLpos.le) (Real.one_le_rpow hL hε.le)
  have hAbsorb : P.comp Q = Q :=
    (wickVertexDyadic_annularVacuum_absorb S hA hB (fun _ hk => hk.trans hRadii)).1
  have hInput : P v = v := by
    have he := DFunLike.congr_fun hAbsorb v
    change P (Q v) = Q v at he
    rw [show Q v = v from hIn] at he
    exact he
  have hShell (n : ℕ) : P (T n v) = T n v := by
    by_cases hReach : L ≤ 24*r n*ℓ n
    · have hOneShell := hTail w.d ℓ hStage {n} (by
        intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        simpa only [mul_one, r] using hReach)
      have hRate : 6/r n ≤ L^(-1+ε) := by
        calc
          _ = 6 * 1 / r n := by rw [mul_one]
          _ ≤ 6 * ℓ n^120 / r n := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_pow₀ (hStage n).1) (by norm_num)) (hr n).le
          _ ≤ _ := by simpa only [Finset.sum_singleton, r] using hOneShell
      have hSub : ann n ⊆ B := fun _ hk => hk.2.trans hRate
      have hZero : (T n).comp Q = 0 :=
        (wickVertexDyadic_projectedShell_largerVacuum C c R ρ (hr n) (hStage n).1
          (w.I n) (w.meets n) S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n)
          D (w.C₁/r n) (w.C₂/(r n)^2) (U n) (hU n) hB hSub).1
      have hvZero := DFunLike.congr_fun hZero v
      change T n (Q v) = 0 at hvZero
      rw [show Q v = v from hIn] at hvZero
      rw [hvZero, map_zero]
    · have hGap : 1/L < 1/(24*r n*ℓ n) :=
        one_div_lt_one_div_of_lt (by have := hr n; have := (hStage n).1; positivity)
          (lt_of_not_ge hReach)
      have hDisjoint : Disjoint (ann n) A :=
        Set.disjoint_left.mpr fun _ hk ha => (not_le_of_gt hGap) (hk.1.trans ha)
      have hComm : (T n).comp P = P.comp (T n) :=
        wickVertexDyadic_projectedShell_spectator_event C c R ρ (hr n) (hStage n).1
          (w.I n) (w.meets n) S (w.cap n) (w.F n) D (w.C₁/r n) (w.C₂/(r n)^2)
          (U n) (hU n) (B := Iic (1/L)) measurableSet_Iic hDisjoint measurableSet_Iio
      have he := DFunLike.congr_fun hComm v
      change T n (P v) = P (T n v) at he
      rw [hInput] at he
      exact he.symm
  let z (j : ℕ) := (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i j, T n) v
  have hFix (j : ℕ) : P (z j) = z j := by
    simp only [z, sum_apply, map_sum, hShell]
  have hConv : Tendsto z atTop (𝓝 (datedColourApply G v)) := hLimit v hv hE
  exact tendsto_nhds_unique ((P.continuous.tendsto _).comp hConv)
    (hConv.congr fun j => (hFix j).symm)

end QG.Scalar.Scattering
