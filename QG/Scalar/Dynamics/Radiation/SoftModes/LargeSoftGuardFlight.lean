import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuard
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftCountFlight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInverseCount

/-! On the strict stage-dependent square cap, the upper radial insertion
and the lower clock have the same inverse-occupation price. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral Fields
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private energy_bounded_wave from QG.Boson.JointFlight
open private softFlight_low from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softCount_floor_free from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftCountFlight
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softGuard_bounded (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {r : ℝ} {v : x.H.E} (hv : QG.Scalar.Integration.SquareCap x r v)
    {q : ℝ → ℂ} (hq : IsBoundedBorel q) :
    QG.Scalar.Integration.SquareCap x r (x.F.energy.bounded q v) := by
  intro n
  have h := energy_bounded_wave S (h := c.hbar) hq n v
  have hw : x.F.wave n = S.wave n := by rw [hF]; rfl
  rw [← hF, ← hw] at h
  filter_upwards [h, hv n] with k hk hSupport σ hσ
  exact hSupport σ (fun hz => hσ (by rw [hk]; simp [hz]))

/-- The physical-energy graph defect at every inverse occupation order,
split over energies below and at or above `d = c.mass * R.M.B`. -/
theorem softGuard_radial_energy (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) :
    ∃ δ > (0 : ℝ), ∀ m : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {v y : x.H.E}, boundedEnergy x (c.mass*L^3) v →
      QG.Scalar.Integration.SquareCap x (Real.sqrt (δ/(1+(R.d.windows.stage (L^5) : ℝ)))) v →
      Graph x.F.energy.operator v y →
      ∃ e, Graph x.F.energy.operator (f.radial v) (f.radial y + e) ∧
        ‖e‖ ≤ K*‖closingInverseNumber S c.hbar m v‖ := by
  obtain ⟨δ,hδ,hUpper⟩ := softGuard_upperDefect R S hF hUpper
  refine ⟨δ,hδ,fun m => ?_⟩
  obtain ⟨A,hA,hLow⟩ := rareReturn_outgoing_lower_radial_of_inverse_count R S hF
    (by norm_num : (1/2 : ℝ) ≤ 3) m (hLower m)
  obtain ⟨B,hB,hHigh⟩ := hUpper m
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hHigh] with L hHigh
  intro v y hCap hSquare hy
  let E := x.F.energy
  let d := c.mass * R.M.B
  let lo := E.P (Iio d)
  let hi := E.P (Ici d)
  have hLo : lo (lo v) = lo v := by
    change (E.P (Iio d) * E.P (Iio d)) v = _
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hHi : E.P (Icc d (c.mass*L^3)) (hi v) = hi v := by
    have hEq : E.P (Icc d (c.mass*L^3)) v = hi v := by
      rw [← Ici_inter_Iic, E.inter _ _ measurableSet_Ici measurableSet_Iic,
        mul_apply_eq_comp, show E.P (Iic (c.mass*L^3)) v = v from hCap]
    change (E.P (Icc d (c.mass*L^3)) * E.P (Ici d)) v = _
    rw [← E.inter _ _ measurableSet_Icc measurableSet_Ici,
      inter_eq_left.mpr (fun _ h => h.1), hEq]
  have hSq := softGuard_bounded S hF hSquare (indBB (measurableSet_Ici (a := d)))
  rw [boundedInd _ measurableSet_Ici] at hSq
  obtain ⟨e₀,he₀,hN₀⟩ := hLow hLo (projectionGraph measurableSet_Iio freqMeas hy)
  obtain ⟨e₁,he₁,hN₁⟩ := hHigh hHi hSq (projectionGraph measurableSet_Ici freqMeas hy)
  have hSplit (w : x.H.E) : lo w + hi w = w := by
    simpa only [lo, hi, compl_Iio] using response_projection_complement (Iio d) measurableSet_Iio w
  have hGraph := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp he₀) (graphMem.mp he₁))
  change Graph E.operator (f.radial (lo v) + f.radial (hi v))
    (f.radial (lo y) + e₀ + (f.radial (hi y) + e₁)) at hGraph
  rw [← map_add, hSplit, show f.radial (lo y) + e₀ + (f.radial (hi y) + e₁) =
    (f.radial (lo y) + f.radial (hi y)) + (e₀+e₁) by abel, ← map_add, hSplit] at hGraph
  refine ⟨e₀+e₁, hGraph, (norm_add_le _ _).trans ?_⟩
  have hContract {I : Set ℝ} (hI : MeasurableSet I) :
      ‖closingInverseNumber S c.hbar m (E.P I v)‖ ≤ ‖closingInverseNumber S c.hbar m v‖ := by
    simpa only [E, hF] using rareReturn_outgoing_inverse_count_projection S c.hbar m hI v
  rw [add_mul]
  exact add_le_add (hN₀.trans (mul_le_mul_of_nonneg_left (hContract measurableSet_Iio) hA))
    (hN₁.trans (mul_le_mul_of_nonneg_left (hContract measurableSet_Ici) hB))

/-- At laboratory energy up to mass times L cubed, each signed flight
has arbitrary inverse dilation gain on this joint cap. No higher graph of
the incident vector enters the price. -/
theorem softGuard_radial_flight (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) :
    ∃ δ > (0 : ℝ), ∀ {α : ℝ}, 0 < α → ∀ j : ℕ,
      ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {h : ℝ}, 0 < h → ∀ {v : x.H.E},
      RareReturnLegCap x h v → x.F.energy.P (Ici (L^α*h)) v = v →
      boundedEnergy x (c.mass*L^3) v →
      QG.Scalar.Integration.SquareCap x (Real.sqrt (δ/(1+(R.d.windows.stage (L^5) : ℝ)))) v →
      ∀ T : ℝ, ‖x.F.free (L*T) (f.radial v) - f.radial (x.F.free (L*T) v)‖ ≤
        K * (|T|/c.hbar) * L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨δ,hδ,hEnergy⟩ := softGuard_radial_energy R S hF hLower hUpper
  refine ⟨δ,hδ,?_⟩
  intro α hα j
  obtain ⟨m,hm⟩ := exists_nat_ge (((j : ℝ)+1)/α)
  have hm' : (j : ℝ)+1 ≤ α*(m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hα).mp hm
  obtain ⟨K,hK,hGen⟩ := hEnergy m
  refine ⟨K,hK,?_⟩
  filter_upwards [hGen, eventually_ge_atTop (1:ℝ)] with L hGen hL
  intro h hh v hLeg hFloor hCap hSquare T
  have hL₀ := zero_lt_one.trans_le hL
  let d := c.mass*L^3
  have hd : 0 < d := mul_pos (planck_pos c) (by positivity)
  have hy : Graph x.F.energy.operator v (coarseFreeEnergy x (d/32) v) := by
    have hCut : 32*(d/32) = d := by ring
    simpa only [hCut, show x.F.energy.P (Iic d) v = v from hCap] using
      coarseFreeEnergy_graph x (b := d/32) (by positivity) v
  have hPrice : L^(-α*(m : ℝ)) ≤ L^(-(j : ℝ)-1) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  refine (softFlight_low f.radial hy (L*T)
    (M := K * (L^(-(j : ℝ)-1) * ‖v‖)) ?_).trans_eq ?_
  · intro s _
    let t := L*T*s
    obtain ⟨e,he,heN⟩ := hGen (response_free_boundedEnergy t hCap)
      (softGuard_bounded S hF hSquare (forwardBB c.hbar t))
      (boundedPreserves freqMeas (forwardBB c.hbar t) hy)
    have hCount := softCount_inverseNumber S hF hL₀ hh m (hLeg.free S hF t)
      (softCount_floor_free t _ hFloor)
    have hNorm : ‖x.F.free t v‖ = ‖v‖ := (lowerClock_freeUnitary x t).norm_map _
    rw [hNorm] at hCount
    exact ⟨e,he,heN.trans (mul_le_mul_of_nonneg_left
      (hCount.trans (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))) hK)⟩
  · have hScale : L * L^(-(j : ℝ)-1) = L^(-(j : ℝ)) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀, show 1+(-(j:ℝ)-1) = -(j:ℝ) by ring]
    rw [abs_mul, abs_of_pos hL₀]
    calc
      _ = K * (|T|/c.hbar) * (L * L^(-(j : ℝ)-1)) * ‖v‖ := by ring
      _ = _ := by rw [hScale]

end QG.Scalar.Dynamics.Radiation
