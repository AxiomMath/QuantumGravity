import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLeg
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.Fields.Transfers.MovingEnergyDilation

/-! Simultaneous occupation and leg restrictions after dilation. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Binding.PressureFillingDilation (dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

variable {c : Constants} {x : Realized c}

theorem softLeg_scale {L h : ℝ} (hL : 0 < L) {v : x.H.E}
    (hv : RareReturnLegCap x h v) : RareReturnLegCap x (h/L) (x.F.scaling L v) := by
  intro n
  have hScale := dilation_wave x (inv_pos.mpr hL) n v
  rw [momentumDilation_eq_scaling_inv x (inv_pos.mpr hL) v, inv_inv] at hScale
  filter_upwards [hScale, (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell n)) hL.ne').ae (hv n)] with k hk hSupport hHard
  obtain ⟨i, hi⟩ := hHard
  have hHard' : h < c.hbar * ‖(L • k) i‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hL.le]
    exact ((div_lt_iff₀ hL).mp hi).trans_eq (by ring)
  have hz : x.F.wave n v (L • k) = 0 := hSupport ⟨i, hHard'⟩
  funext σ
  rw [hk, hz]
  simp

theorem softFloor_scale (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L a : ℝ} (hL : 0 < L) {v : x.H.E} (hv : x.F.energy.P (Ici a) v = v) :
    x.F.energy.P (Ici (a/L)) (x.F.scaling L v) = x.F.scaling L v := by
  rw [hF] at hv ⊢
  let E := (S.fock c.hbar).energy
  have h := moving_free_energy_gate_dilation c S hL
    (indBB (measurableSet_Ici (a := a/L))) v
  have hSymbol : (fun t : ℝ => ind (Ici (a/L)) (t/L)) = ind (Ici a) := by
    funext t
    simp only [ind, indicator, mem_Ici, div_le_div_iff_of_pos_right hL, Pi.one_apply]
  change E.bounded (ind (Ici (a/L))) (S.scaling L v) =
    S.scaling L (E.bounded (fun t => ind (Ici (a/L)) (t/L)) v) at h
  rw [hSymbol, boundedInd E measurableSet_Ici, boundedInd E measurableSet_Ici] at h
  exact h.trans (congrArg (S.scaling L) hv)

private theorem softFloor_mono {H : Hilbert} (E : Spectrum H) {a b : ℝ} (hab : a ≤ b)
    {v : H.E} (hv : E.P (Ici b) v = v) : E.P (Ici a) v = v := by
  calc
    _ = (E.P (Ici a) * E.P (Ici b)) v := by rw [mul_apply_eq_comp, hv]
    _ = v := by
      rw [← E.inter _ _ measurableSet_Ici measurableSet_Ici,
        inter_eq_right.mpr (Ici_subset_Ici.mpr hab), hv]

/-- On the displaced low incident ball the physical total energy is bounded
below by the displaced centre divided by 2L, and by a growing multiple of
the leg cap, on one and the same approximating column. -/
theorem softLeg_scaledExclusion (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {η : ℝ} (hη : 0 < η) (A : ℕ → ℝ → ℝ)
    (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Amp}, Amplitude g →
      let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      L^η < d → d ≤ L^(3 : ℝ) →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
        normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) →
      ∀ {v : x.H.E}, boundedEnergy x (min (d*L^(-η)) (L^(91/100 : ℝ))) v →
      ∃ h > (0 : ℝ), h ≤ L^(-(1/16 : ℝ)) ∧ ∃ u : x.H.E,
        ‖x.F.scaling L (S.displacement g v) - u‖ ≤ L^(-(j : ℝ))*‖v‖ ∧
        ‖u‖ ≤ ‖v‖ ∧ x.F.energy.P (Ici (d/2/L)) u = u ∧
        x.F.energy.P (Ici (L^(η/4)*h)) u = u ∧ RareReturnLegCap x h u := by
  filter_upwards [softLeg_jointExclusion S hF hη A hA j, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < η/4 by positivity)).eventually (eventually_ge_atTop 2)]
    with L hCut hL hTwo
  intro g hg d hd hTop hWeight v hv
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ : 0 < d := (Real.rpow_pos_of_pos hL₀ _).trans hd
  obtain ⟨u, hu, hNorm, hFloor, hLeg⟩ := hCut hg hd hTop hWeight hv
  let B := min (d*L^(-η/2)) (L^(15/16 : ℝ))
  have hB : 0 < B := lt_min (by positivity) (by positivity)
  have hBound : B/L ≤ L^(-(1/16 : ℝ)) := by
    rw [div_le_iff₀ hL₀]
    refine (min_le_right ..).trans_eq ?_
    rw [← Real.rpow_add_one hL₀.ne']
    norm_num
  have hRatio : L^(η/4)*(B/L) ≤ d/2/L := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hL₀]
    calc
      _ ≤ L^(η/4)*(d*L^(-η/2)) := mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
      _ = d / L^(η/4) := by
        rw [mul_left_comm, ← Real.rpow_add hL₀, show η/4 + -η/2 = -(η/4) by ring,
          Real.rpow_neg hL₀.le, div_eq_mul_inv d]
      _ ≤ _ := by gcongr
  have hScaled := softFloor_scale S hF hL₀ hFloor
  refine ⟨B/L, by positivity, hBound, x.F.scaling L u, ?_, ?_, hScaled,
    softFloor_mono x.F.energy hRatio hScaled, softLeg_scale hL₀ hLeg⟩
  · rwa [← map_sub, LinearIsometryEquiv.norm_map]
  · rwa [LinearIsometryEquiv.norm_map]

end QG.Scalar.Dynamics.Radiation
