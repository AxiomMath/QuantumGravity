import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftCountOccupation
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

/-! Rapid signed radial free flight on the count-forced soft column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral Fields
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private softFlight_low softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softCount_project {H : Hilbert} (E : Spectrum H) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {v : H.E} (hv : E.P A v = v) :
    E.P A (E.P B v) = E.P B v := by
  change (E.P A * E.P B) v = _
  have hComm : E.P A * E.P B = E.P B * E.P A := by
    rw [← E.inter _ _ hA hB, ← E.inter _ _ hB hA, inter_comm]
  rw [hComm, mul_apply_eq_comp, hv]

private theorem softCount_floor_free (t d : ℝ) {v : x.H.E}
    (hv : x.F.energy.P (Ici d) v = v) :
    x.F.energy.P (Ici d) (x.F.free t v) = x.F.free t v := by
  change x.F.energy.P (Ici d) (x.F.energy.bounded (forward c.hbar t) v) = _
  rw [← boundedInd _ measurableSet_Ici, boundedMul _ (indBB measurableSet_Ici) (forwardBB _ _),
    mul_comm, ← boundedMul _ (forwardBB _ _) (indBB measurableSet_Ici), boundedInd _ measurableSet_Ici]
  exact congrArg (x.F.free t) hv

private theorem softCount_radial_energy (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hRadial : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) {α : ℝ} (hα : 0 < α) (j : ℕ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ h : ℝ, 0 < h → h ≤ L^(-(1/16 : ℝ)) → ∀ {v y : x.H.E},
        RareReturnLegCap x h v → x.F.energy.P (Ici (L^α*h)) v = v →
        boundedEnergy x (c.mass * L^δ) v → Graph x.F.energy.operator v y →
        ∃ e, Graph x.F.energy.operator (f.radial v) (f.radial y + e) ∧
          ‖e‖ ≤ K * L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((j : ℝ)/α)
  have hm' : (j : ℝ) ≤ α*(m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hα).mp hm
  obtain ⟨A, hA, hLow⟩ := rareReturn_outgoing_lower_radial_of_inverse_count R S hF
    (by norm_num : (1/2 : ℝ) ≤ 3) m (hLower (1/2) (by norm_num) (by norm_num) m)
  obtain ⟨δ, hδ, _, B, hB, hHigh⟩ := softRadial_upper R S hF hRadial hUpper j
  refine ⟨δ, hδ, A+B, add_nonneg hA hB, ?_⟩
  filter_upwards [hHigh, eventually_ge_atTop (1 : ℝ)] with L hHigh hL
  intro h hh hScale v y hSoft hFloor hCap hy
  let E := x.F.energy
  let d := c.mass * R.M.B
  let lo := E.P (Iio d)
  let hi := E.P (Ici d)
  have hLo : lo (lo v) = lo v := by
    change (E.P (Iio d) * E.P (Iio d)) v = _
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hHi : hi (hi v) = hi v := by
    change (E.P (Ici d) * E.P (Ici d)) v = _
    rw [← E.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]
  have hCapHi : boundedEnergy x (c.mass * L^δ) (hi v) :=
    softCount_project E measurableSet_Iic measurableSet_Ici hCap
  obtain ⟨e₀, he₀, hN₀⟩ := hLow hLo (projectionGraph measurableSet_Iio freqMeas hy)
  obtain ⟨e₁, he₁, hN₁⟩ := hHigh h hh.le hScale (hSoft.projection measurableSet_Ici) hCapHi hHi
    (projectionGraph measurableSet_Ici freqMeas hy)
  have hCount := softCount_inverseNumber S hF (zero_lt_one.trans_le hL) hh m (v := lo v)
    (hSoft.projection measurableSet_Iio)
    (softCount_project E measurableSet_Ici measurableSet_Iio hFloor)
  have hPow : L^(-α*(m : ℝ)) ≤ L^(-(j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hSplit (w : x.H.E) : lo w + hi w = w := by
    simpa only [lo, hi, compl_Iio] using response_projection_complement (Iio d) measurableSet_Iio w
  have hGraph := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp he₀) (graphMem.mp he₁))
  change Graph E.operator (f.radial (lo v) + f.radial (hi v))
    (f.radial (lo y) + e₀ + (f.radial (hi y) + e₁)) at hGraph
  rw [← map_add, hSplit, show f.radial (lo y) + e₀ + (f.radial (hi y) + e₁) =
    (f.radial (lo y) + f.radial (hi y)) + (e₀+e₁) by abel, ← map_add, hSplit] at hGraph
  refine ⟨e₀+e₁, hGraph, (norm_add_le _ _).trans ?_⟩
  have hNonneg : 0 ≤ L^(-(j : ℝ)) := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hBound₀ : ‖e₀‖ ≤ A * L^(-(j : ℝ)) * ‖v‖ := by
    rw [mul_assoc]
    exact hN₀.trans (mul_le_mul_of_nonneg_left (hCount.trans
      (mul_le_mul hPow (response_projection_contract E measurableSet_Iio v)
        (norm_nonneg _) hNonneg)) hA)
  have hBound₁ : ‖e₁‖ ≤ B * L^(-(j : ℝ)) * ‖v‖ :=
    hN₁.trans (mul_le_mul_of_nonneg_left (response_projection_contract E measurableSet_Ici v)
      (mul_nonneg hB hNonneg))
  exact (add_le_add hBound₀ hBound₁).trans_eq (by ring)

/-- The signed free-flight commutator has arbitrary inverse dilation
decay in Hilbert norm at time `L*T`. A fixed physical energy graph
pays the full upper tail of the input. -/
theorem softCount_radial_free (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hRadial : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R S) {α : ℝ} (hα : 0 < α) (j : ℕ) :
    ∃ p ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ h : ℝ, 0 < h → h ≤ L^(-(1/16 : ℝ)) → ∀ {v z : x.H.E},
        RareReturnLegCap x h v → x.F.energy.P (Ici (L^α*h)) v = v →
        Graph (x.F.energy.power p) v z → ∀ T : ℝ,
        ‖x.F.free (L*T) (f.radial v) - f.radial (x.F.free (L*T) v)‖ ≤
          K * (1 + |T| / c.hbar) * L^(-(j : ℝ)) * ‖z‖ := by
  obtain ⟨δ, hδ, A, hA, hGen⟩ := softCount_radial_energy R S hF hRadial hLower hUpper hα (j+1)
  let p : ℝ := (j : ℝ)/δ
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hδ.le
  have hMass := planck_pos c
  let B := c.mass^(-p)
  have hB : 0 ≤ B := Real.rpow_nonneg hMass.le _
  refine ⟨p, hp, A+2*B, by positivity, ?_⟩
  filter_upwards [hGen, eventually_ge_atTop (1 : ℝ)] with L hGen hL
  intro h hh hScale v z hSoft hFloor hz T
  let E := x.F.energy
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let d := c.mass * L^δ
  have hd : 0 < d := mul_pos hMass (Real.rpow_pos_of_pos hL₀ _)
  let u := E.P (Iic d) v
  let w := E.P (Ioi d) v
  have hSplit : u + w = v := by
    simpa only [u, w, E, compl_Iic] using response_projection_complement (Iic d) measurableSet_Iic v
  have hCap : boundedEnergy x d u := by
    change (E.P (Iic d) * E.P (Iic d)) v = u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hU : RareReturnLegCap x h u := hSoft.projection measurableSet_Iic
  have hUF : E.P (Ici (L^α*h)) u = u :=
    softCount_project E measurableSet_Ici measurableSet_Iic hFloor
  have hUNorm : ‖u‖ ≤ ‖z‖ := (response_projection_contract E measurableSet_Iic v).trans
    (powerExpansive (Boson.freeOrbit x.F c.quantum).positive hp hz)
  let y := coarseFreeEnergy x (d/32) u
  have hy : Graph E.operator u y := by
    have hCut : 32*(d/32) = d := by ring
    simpa only [hCut] using coarseFreeEnergy_graph x (b := d/32) (by positivity) v
  let t := L*T
  let a := |T|/c.hbar
  let ε := L^(-(j : ℝ))
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) c.quantum.le
  have hε : 0 ≤ ε := Real.rpow_nonneg hL₀.le _
  let D (r : x.H.E) := x.F.free t (f.radial r) - f.radial (x.F.free t r)
  have hLow : ‖D u‖ ≤ a * (A * ε * ‖z‖) := by
    have hStone : ‖D u‖ ≤ |t|/c.hbar * (A * L^(-((j+1 : ℕ) : ℝ)) * ‖z‖) := by
      apply softFlight_low f.radial hy t
      intro s _
      have hy' : Graph E.operator (x.F.free (t*s) u) (x.F.free (t*s) y) :=
        boundedPreserves freqMeas (forwardBB c.hbar (t*s)) hy
      obtain ⟨e, he, hn⟩ := hGen h hh hScale (hU.free S hF (t*s))
        (softCount_floor_free (t*s) _ hUF) (response_free_boundedEnergy (t*s) hCap) hy'
      refine ⟨e, he, hn.trans ?_⟩
      change _ * ‖lowerClock_freeUnitary x (t*s) u‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left hUNorm (by positivity)
    have hTime : |t|/c.hbar = L*a := by
      dsimp only [t, a]
      rw [abs_mul, abs_of_pos hL₀, mul_div_assoc]
    have hDilation : L * L^(-((j+1 : ℕ) : ℝ)) = ε := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀]
      congr 1
      push_cast
      ring
    refine hStone.trans_eq ?_
    rw [hTime, ← hDilation]
    ring
  have hPrice : (1+d)^(-p) ≤ B * ε := by
    calc
      _ ≤ d^(-p) := Real.rpow_le_rpow_of_nonpos hd (by linarith) (neg_nonpos.mpr hp)
      _ = _ := by
        have hExp : δ * (-p) = -(j : ℝ) := by dsimp only [p]; field_simp [hδ.ne']
        dsimp only [d, B, ε]
        rw [Real.mul_rpow hMass.le (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le, hExp]
  have hTail : ‖D w‖ ≤ 2 * (B * ε * ‖z‖) := by
    calc
      _ ≤ 2 * ‖w‖ := by
        change ‖lowerClock_freeUnitary x t (f.radial w) - f.radial (lowerClock_freeUnitary x t w)‖ ≤ _
        simpa only [LinearIsometryEquiv.norm_map, two_mul] using
          norm_sub_le (lowerClock_freeUnitary x t (f.radial w)) (f.radial (lowerClock_freeUnitary x t w))
      _ ≤ _ := mul_le_mul_of_nonneg_left ((softFlight_high_tail E hp hd.le hz).trans
        (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))) (by norm_num)
  have hSum : D v = D u + D w := by
    rw [← hSplit]
    change lowerClock_freeUnitary x t (f.radial (u+w)) -
      f.radial (lowerClock_freeUnitary x t (u+w)) = _
    simp only [D, show ∀ r, x.F.free t r = lowerClock_freeUnitary x t r from fun _ => rfl, map_add]
    abel
  change ‖D v‖ ≤ (A+2*B) * (1+a) * ε * ‖z‖
  rw [hSum]
  calc
    _ ≤ ‖D u‖ + ‖D w‖ := norm_add_le _ _
    _ ≤ a * (A * ε * ‖z‖) + 2 * (B * ε * ‖z‖) := add_le_add hLow hTail
    _ ≤ _ := by
      have hA' : 0 ≤ A * ε * ‖z‖ := by positivity
      have hB' : 0 ≤ 2 * (B * ε * ‖z‖) := by positivity
      nlinarith [mul_nonneg ha hB']

end QG.Scalar.Dynamics.Radiation
