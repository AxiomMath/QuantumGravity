import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLegPrice
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationRate
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! Rapid high-leg exclusion and its simultaneous lower-energy restriction. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Scattering
open private softLegModes softLeg_displacement_price softLeg_cutoff_support from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLegPrice
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c}

/-- A displacement can be replaced, at every inverse dilation order, by
one with literal one-leg support below any polynomially large ceiling.
The replacement preserves the incident vector's Hilbert norm. -/
theorem softLeg_highLeg (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {β : ℝ} (hβ : 0 < β) (A : ℕ → ℝ → ℝ)
    (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {B d : ℝ}, L^β ≤ B → d ≤ L^(3 : ℝ) →
      ∀ {g : Amp}, Amplitude g →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
        normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) →
      ∀ {v : x.H.E}, boundedEnergy x B v →
      ∃ u : x.H.E, ‖S.displacement g v - u‖ ≤ L^(-(j : ℝ))*‖v‖ ∧
        ‖u‖ = ‖v‖ ∧ RareReturnLegCap x B u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (((j : ℝ)+3)/β)
  have hOrder : (j : ℝ)+3 ≤ β*(N : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hβ).mp hN
  obtain ⟨K, _, hPrice⟩ := softLeg_displacement_price (c := c) S N
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop K,
    hA (N+1) (1/2) (by norm_num)] with L hL hKL hAprice
  intro B d hBL hd g hg hWeights v hv
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hB : 1 ≤ B := (Real.one_le_rpow hL hβ.le).trans hBL
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hCap : (S.fock c.hbar).energy.P (Iic B) v = v := by
    simpa only [boundedEnergy, hF] using hv
  have hW : normAmp (weightAmp (softConcentrationWeight c (N+1)) g) ≤ L^(2 : ℝ) := by
    calc
      _ ≤ Real.sqrt d * A (N+1) L := (hWeights (N+1)).2
      _ ≤ Real.sqrt d * L^(1/2 : ℝ) := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (by simpa only [id_eq, zero_add] using hAprice)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (L^(3 : ℝ)) * L^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
        norm_num
  have hBpow : L^((j : ℝ)+3) ≤ B^N := by
    calc
      _ ≤ L^(β*(N : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL hOrder
      _ = (L^β)^N := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hBL _
  have hPriceL : K / B^N * normAmp (weightAmp (softConcentrationWeight c (N+1)) g)
      ≤ L^(-(j : ℝ)) := by
    calc
      _ ≤ (L / L^((j : ℝ)+3)) * L^(2 : ℝ) := by
        apply mul_le_mul _ hW (Real.sqrt_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right hKL (by positivity) |>.trans
          (div_le_div_of_nonneg_left hL₀.le (by positivity) hBpow)
      _ = _ := by
        have he : L = L^(1 : ℝ) := (Real.rpow_one L).symm
        nth_rw 1 [he]
        rw [← Real.rpow_sub hL₀, ← Real.rpow_add hL₀]
        congr 1
        ring
  refine ⟨S.displacement ((softLegModes c B).indicator g) v, ?_,
    LinearIsometryEquiv.norm_map _ _, softLeg_cutoff_support S hF hg hv⟩
  exact (hPrice hB hg (hWeights (N+1)).1 hCap).trans
    (mul_le_mul_of_nonneg_right hPriceL (norm_nonneg _))

/-- Simultaneous rapid exclusion of lower total energy and high individual
leg energy on a single contractive replacement of the displaced column. -/
theorem softLeg_jointExclusion (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {η : ℝ} (hη : 0 < η) (A : ℕ → ℝ → ℝ)
    (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Amp}, Amplitude g →
      let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      L^η < d → d ≤ L^(3 : ℝ) →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
        normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) →
      ∀ {v : x.H.E}, boundedEnergy x (min (d*L^(-η)) (L^(91/100 : ℝ))) v →
      ∃ u : x.H.E, ‖S.displacement g v - u‖ ≤ L^(-(j : ℝ))*‖v‖ ∧
        ‖u‖ ≤ ‖v‖ ∧ x.F.energy.P (Ici (d/2)) u = u ∧
        RareReturnLegCap x (min (d*L^(-η/2)) (L^(15/16 : ℝ))) u := by
  let β := min (η/2) (15/16)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    softLeg_highLeg S hF hβ A hA (j+1),
    softConcentration_lowerEnergy (c := c) S hη A hA (j+1)] with L hL hLeg hEnergy
  intro g hg d hd hdUpper hgWeights v hv
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hd₀ : 0 ≤ d := (Real.rpow_nonneg hL₀.le _).trans hd.le
  let B := min (d*L^(-η/2)) (L^(15/16 : ℝ))
  have hB : L^β ≤ B := by
    apply le_min
    · calc
        _ ≤ L^(η/2) := Real.rpow_le_rpow_of_exponent_le hL₁ (min_le_left ..)
        _ = L^η * L^(-η/2) := by rw [← Real.rpow_add hL₀]; congr 1; ring
        _ ≤ d*L^(-η/2) := mul_le_mul_of_nonneg_right hd.le (by positivity)
    · exact Real.rpow_le_rpow_of_exponent_le hL₁ (min_le_right ..)
  have hIncident : boundedEnergy x B v := boundedEnergy_mono (min_le_min
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)) hd₀)
    (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))) hv
  obtain ⟨w, hwDist, hwNorm, hwLeg⟩ := hLeg hB hdUpper hg hgWeights hIncident
  have hvEnergy : (S.fock c.hbar).energy.P (Iic (d*L^(-η))) v = v := by
    simpa only [boundedEnergy, hF] using
      (boundedEnergy_mono (min_le_left ..) hv : boundedEnergy x (d*L^(-η)) v)
  have hLow : ‖x.F.energy.P (Iio (d/2)) (S.displacement g v)‖ ≤
      L^(-((j+1 : ℕ) : ℝ))*‖v‖ := by
    rw [hF]
    exact hEnergy hg hd hgWeights hvEnergy
  let P := x.F.energy.P (Ici (d/2))
  let Q := x.F.energy.P (Iio (d/2))
  have hSplit : Q (S.displacement g v) + P (S.displacement g v) = S.displacement g v := by
    simpa only [compl_Iio] using
      (response_projection_complement (x := x) (Iio (d/2)) measurableSet_Iio (S.displacement g v))
  have hIdem : P (P w) = P w := by
    change (P * P) w = P w
    dsimp only [P]
    rw [← x.F.energy.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]
  have hNorm (z : x.H.E) : ‖P z‖ ≤ ‖z‖ :=
    response_projection_contract (x := x) x.F.energy measurableSet_Ici z
  refine ⟨P w, ?_, (hNorm w).trans_eq hwNorm, hIdem, hwLeg.projection measurableSet_Ici⟩
  have hDecomp : S.displacement g v - P w = Q (S.displacement g v) + P (S.displacement g v - w) := by
    rw [map_sub, ← add_sub_assoc, hSplit]
  rw [hDecomp]
  calc
    _ ≤ ‖Q (S.displacement g v)‖ + ‖P (S.displacement g v - w)‖ := norm_add_le _ _
    _ ≤ L^(-((j+1 : ℕ) : ℝ))*‖v‖ + L^(-((j+1 : ℕ) : ℝ))*‖v‖ :=
      add_le_add hLow ((hNorm _).trans hwDist)
    _ ≤ L^(-(j : ℝ))*‖v‖ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hL₀, Real.rpow_neg_one]
      have hInv : 2*L⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hL₀, one_mul]; exact hL
      calc
        _ = L^(-(j : ℝ)) * (2*L⁻¹) := by ring
        _ ≤ L^(-(j : ℝ)) * 1 := mul_le_mul_of_nonneg_left hInv (by positivity)
        _ = _ := mul_one _

end QG.Scalar.Dynamics.Radiation
