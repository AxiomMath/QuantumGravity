import QG.Scalar.Scattering.DatedPackets.DatedColourTerm

/-! A single physical colour has small Taylor coefficients and next-degree remainder. -/

noncomputable section

open Filter

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

private theorem datedColourSingle_bound {L ε t : ℝ} (hL : 0 < L) (ht : |t| ≤ L ^ (ε/2))
    (k : ℕ) (v y : x.H.E) (hy : ‖y‖ ≤ (L ^ (-1+ε/2))^k * ‖v‖) :
    |t|^k * ‖y‖ / (k.factorial : ℝ) ≤ (L ^ (-1+ε))^k * ‖v‖ := by
  have hFactorial : (1 : ℝ) ≤ k.factorial :=
    by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  calc
    _ ≤ |t|^k * ‖y‖ := div_le_self (by positivity) hFactorial
    _ ≤ (L ^ (ε/2))^k * ((L ^ (-1+ε/2))^k * ‖v‖) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht k) hy (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, ← Real.rpow_add hL, show ε/2 + (-1+ε/2) = -1+ε by ring]

/-- A degree-`k` colour coefficient adds its degree to the occupation test
and pays the small factor to the `k`th power. -/
theorem DatedColourStep.term (h : DatedColourStep x S G) (n j k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, DatedDegree S n j v → boundedEnergy x (c.hbar * (1/L)) v →
      let y := datedColourTerm c G k v
      DatedDegree S n (j+k) y ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧
        ‖y‖ ≤ (L ^ (-1+ε))^k * ‖v‖ := by
  let t : ℝ := -1/c.hbar
  have hεhalf : 0 < ε/2 := half_pos hε
  filter_upwards [h.iterate (n+j) k hεhalf,
    (tendsto_rpow_atTop hεhalf).eventually (eventually_ge_atTop |t|),
    eventually_ge_atTop (1 : ℝ)] with L hIter ht hL v hv hvE
  let z := (datedColourApply G)^[k] v
  let a : ℂ := ((t : ℂ)*Complex.I)^k / (k.factorial : ℂ)
  obtain ⟨_, _, hEnergy, hNorm, hReach⟩ := hIter v hv.low hvE
  change DatedDegree S n (j+k) (a • z) ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) (a • z) ∧
    ‖a • z‖ ≤ (L ^ (-1+ε))^k * ‖v‖
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have hm' : orderedCount S m z ≠ 0 := fun hz => hm (by rw [map_smul, hz, smul_zero])
    obtain ⟨b, hb, hPos, hUpper, hLower, hParity⟩ := hReach m hm'
    obtain ⟨hbPos, hbUpper, hbLower, hbParity⟩ := hv b hb
    exact ⟨fun hn => hPos (hbPos hn), by omega, by omega, by omega⟩
  · have hRadius : L ^ (-1+ε/2) ≤ L ^ (-1+ε) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have hEnergy' : boundedEnergy x (c.hbar * L ^ (-1+ε)) z :=
      boundedEnergy_mono (mul_le_mul_of_nonneg_left hRadius c.quantum.le) hEnergy
    unfold boundedEnergy at hEnergy' ⊢
    rw [map_smul, hEnergy']
  · have ha : ‖a‖ = |t|^k / (k.factorial : ℝ) := by
      simp [a, norm_pow, Real.norm_eq_abs]
    rw [norm_smul, ha, div_mul_eq_mul_div]
    exact datedColourSingle_bound (zero_lt_one.trans_le hL) ht k v z hNorm

/-- At physical time one the Taylor remainder pays the next degree's
small factor uniformly on the same initial energy and occupation windows. -/
theorem DatedColourStep.remainder (h : DatedColourStep x S G) {V : ℝ → Unitary x.H x.H}
    (hs : Stone G (fun t => V (-t*c.hbar))) (m k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m → boundedEnergy x (c.hbar * (1/L)) v →
      ‖V 1 v - ∑ i ∈ Finset.range (k+1), datedColourTerm c G i v‖ ≤
        (L ^ (-1+ε))^(k+1) * ‖v‖ := by
  let t : ℝ := -1/c.hbar
  have hTime : -t * c.hbar = 1 := by
    dsimp [t]
    field_simp [c.quantum.ne']
  have hεhalf : 0 < ε/2 := half_pos hε
  filter_upwards [h.iterate m (k+1) hεhalf,
    (tendsto_rpow_atTop hεhalf).eventually (eventually_ge_atTop |t|),
    eventually_gt_atTop (0 : ℝ)] with L hIter ht hL v hv hvE
  let y (i : ℕ) := (datedColourApply G)^[i] v
  obtain ⟨hGraph, _, _, hNorm, _⟩ := hIter v hv hvE
  have hTaylor := datedColour_taylor hs t y k
    (fun i hi => hGraph i (Nat.lt_succ_of_le hi))
  change ‖V (-t*c.hbar) v - ∑ i ∈ Finset.range (k+1), datedColourTerm c G i v‖ ≤
    |t|^(k+1) * ‖y (k+1)‖ / ((k+1).factorial : ℝ) at hTaylor
  rw [hTime] at hTaylor
  exact hTaylor.trans (datedColourSingle_bound hL ht (k+1) v (y (k+1)) hNorm)

end QG.Scalar.Scattering
