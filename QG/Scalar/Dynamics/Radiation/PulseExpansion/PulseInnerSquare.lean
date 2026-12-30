import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerCentre
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquare
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTail
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

/-! The count cutoff on the displaced reference orbit. The square
threshold here uses the laboratory one-leg energy, including ħ. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {H : Hilbert}

private theorem pulse_square_cut (S : Sectors H) (c : Constants) (J : ℝ) (v : H.E) :
    ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici J) v =
      responseSquareCut S (J/c.hbar^2) v := by
  apply S.ext
  intro n
  filter_upwards [(relativeEntry_countSquareEnergy c.hbar).spectral_event S (Ici J) measurableSet_Ici n v,
    responseSquareObservable.spectral_event S (Ici (J/c.hbar^2)) measurableSet_Ici n v]
    with k hk hk'
  have he : responseSquareObservable.value n k ∈ Ici (J/c.hbar^2) ↔
      (relativeEntry_countSquareEnergy c.hbar).value n k ∈ Ici J := by
    simp only [mem_Ici, div_le_iff₀ (sq_pos_of_pos c.quantum),
      responseSquareObservable, relativeEntry_countSquareEnergy, mul_pow, ← Finset.mul_sum]
    rw [mul_comm]
  rw [responseSquareCut, hk, hk', he]

private theorem pulse_square_margin (c : Constants) (M : ℕ → ℝ) :
    ∀ᶠ L : ℝ in atTop, L^(-3/20 : ℝ) ≤ L^(-1/8 : ℝ)/c.hbar^2 ∧
      ∀ {y}, PulseCentre c L M y →
        responseCoherentSquareCenter (toAmp c y) ≤ (L^(-1/8 : ℝ)/c.hbar^2)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).eventually_ge_atTop (c.hbar^2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 17/20)).eventually_ge_atTop (2*M 1/c.hbar)]
    with L hL h₁ h₂
  have hL₀ := zero_lt_one.trans_le hL
  have h : L^(-3/20 : ℝ) ≤ L^(-1/8 : ℝ)/c.hbar^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos c.quantum)]
    refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hL₀.le (-3/20))).trans_eq ?_
    rw [← Real.rpow_add hL₀, show (-3/20:ℝ) + 1/40 = -1/8 by norm_num]
  refine ⟨h,?_⟩
  intro y hy
  refine (softLabel_squareCenter c (hy.smooth 1)).trans
    (le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)))
  rw [div_le_iff₀ c.quantum]
  apply (mul_le_mul_iff_right₀ hL₀).mp
  refine (hy.small 1).trans ?_
  rw [div_le_iff₀ c.quantum] at h₂
  have he : L * L^(-3/20:ℝ) = L^(17/20:ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀, show (1:ℝ) + -3/20 = 17/20 by norm_num]
  rw [← he] at h₂
  linarith

private theorem pulse_square_incident {j N : ℕ} (hN : 200*(j+1) ≤ N)
    (E : Spectrum H) {L : ℝ} (hL : 1 ≤ L) {B : ℝ} {v : H.E}
    (hGraph : E.graphBound N v (B * (L^(181/200:ℝ))^N)) :
    ‖E.P (Ioi (L^(91/100:ℝ))) v‖ ≤ L^(-((j:ℝ)+1))*B := by
  obtain ⟨z,hz,hn⟩ := hGraph
  have hL₀ := zero_lt_one.trans_le hL
  have hN₀ := Nat.cast_nonneg (α := ℝ) N
  refine (softFlight_high_tail E hN₀ (Real.rpow_nonneg hL₀.le _) hz).trans ?_
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) (by positivity)
  calc
    _ ≤ (L^(91/100:ℝ))^(-(N:ℝ)) * (B * (L^(181/200:ℝ))^N) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
        (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr hN₀)) hn
        (norm_nonneg _) (by positivity)
    _ = L^(91/100 * -(N:ℝ) + 181/200 * (N:ℝ)) * B := by
      rw [← Real.rpow_mul hL₀.le, ← Real.rpow_natCast (L^(181/200:ℝ)) N, ← Real.rpow_mul hL₀.le,
        Real.rpow_add hL₀]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      apply Real.rpow_le_rpow_of_exponent_le hL
      have hN' : (200:ℝ)*((j:ℝ)+1) ≤ N := by exact_mod_cast hN
      linarith

/-- Simultaneous tail estimate on the original column. A single
comoving graph suffices for the incident cut at L^.91. -/
theorem pulseCentre_square (S : Sectors H) (c : Constants) (M : ℕ → ℝ) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y}, PulseCentre c L M y →
      ∀ {N : ℕ}, 200*(j+1) ≤ N → ∀ {v : H.E} {B : ℝ}, ‖v‖ ≤ B →
      (S.fock c.hbar).energy.graphBound N v (B * (L^(181/200:ℝ))^N) →
        ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8:ℝ)))
          (S.scaling L (S.displacement (L • toAmp c y) v))‖ ≤ L^(-(j:ℝ))*B := by
  let A (m : ℕ) (_ : ℝ) := 2^m * Real.sqrt (M m)
  filter_upwards [pulse_square_margin c M, eventually_ge_atTop (2:ℝ),
    softSquare_rapidTail_variable (c := c) S A (fun _ => radialSubpower_const _) (j+1)]
    with L hMargin hL hCut
  intro y hy N hN v B hv hTop
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hB := (norm_nonneg _).trans hv
  let E := (S.fock c.hbar).energy
  let D := L^(91/100:ℝ)
  let U := (S.displacement (L • toAmp c y)).trans (S.scaling L)
  let J := L^(-1/8:ℝ)/c.hbar^2
  let P := responseSquareCut S J
  let w := E.P (Iic D) v
  let u := E.P (Ioi D) v
  have hw : E.P (Iic D) w = w := by
    change (E.P (Iic D) * E.P (Iic D)) v = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSmall : ‖P (U w)‖ ≤ L^(-((j:ℝ)+1))*B := by
    have h := hCut hMargin.1 hy.amplitude (hMargin.2 hy) (hy.weight hL₁) hw
    rw [Nat.cast_add, Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract _ measurableSet_Iic v).trans hv) (by positivity))
  have hLarge : ‖P (U u)‖ ≤ L^(-((j:ℝ)+1))*B :=
    (reached_projection_contract (responseSquareObservable.spectral S) measurableSet_Ici (U u)).trans
      ((U.norm_map u).le.trans (pulse_square_incident hN E hL₁ hTop))
  rw [pulse_square_cut]
  change ‖P (U v)‖ ≤ _
  rw [← show w + u = v from idealColourCut_energy_split E D v, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add hSmall hLarge).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ L * (L^(-((j:ℝ)+1)) * B) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      rw [← mul_assoc]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀, show 1 + -((j:ℝ)+1) = -(j:ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
