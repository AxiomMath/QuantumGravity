import QG.Scalar.Dynamics.Radiation.Shares.BroadHigh

/-! Dilation and the simultaneous laboratory cuts for the broad comparison. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Canonical.BodyPlacement Fields
open QG.Scalar.Binding.PressureFillingDilation (dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

theorem BroadHighCap.scale {c : Constants} {x : Realized c} {h A l : ℝ}
    (hl : 0 < l) {v : x.H.E} (hV : BroadHighCap x h A v) :
    BroadHighCap x (h / l) (A / l) (x.F.scaling l v) := by
  intro n
  have hScale := dilation_wave x (inv_pos.mpr hl) n v
  rw [momentumDilation_eq_scaling_inv x (inv_pos.mpr hl) v, inv_inv] at hScale
  filter_upwards [hScale, (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell n)) hl.ne').ae (hV n)] with k hk hSupport σ hne
  have hne' : x.F.wave n v (l • k) σ ≠ 0 := by
    intro hz
    exact hne (by rw [hk σ, hz, smul_zero])
  have hSum : (∑ i, if h / l < c.hbar * ‖k i‖ then c.hbar * ‖k i‖ else 0) =
      (∑ i, if h < c.hbar * ‖(l • k) i‖ then c.hbar * ‖(l • k) i‖ else 0) / l := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hFreq : c.hbar * ‖(l • k) i‖ = (c.hbar * ‖k i‖) * l := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hl.le]
      ring
    simp only [hFreq, div_lt_iff₀ hl]
    split
    · exact (mul_div_cancel_right₀ _ hl.ne').symm
    · rw [zero_div]
  exact hSum.le.trans (div_le_div_of_nonneg_right (hSupport σ hne') hl.le)

theorem broadHigh_inter {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {h A H B D δ : ℝ} {w u v : x.H.E}
    (hu : ‖w - u‖ ≤ δ) (hv : ‖w - v‖ ≤ δ) (hHigh : BroadHighCap x h A u)
    (hNorm : ‖v‖ ≤ D) (hLeg : RareReturnLegCap x H v) (hEnergy : boundedEnergy x B v) :
    ∃ z : x.H.E, ‖w - z‖ ≤ 3 * δ ∧ ‖z‖ ≤ D ∧ RareReturnLegCap x H z ∧
      boundedEnergy x B z ∧ BroadHighCap x h A z := by
  let g (k : Space3) := if h < c.hbar * ‖k‖ then c.hbar * ‖k‖ else 0
  have hg : Measurable g := by
    have he : Measurable (fun k : Space3 => c.hbar * ‖k‖) := by fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const he) he measurable_const
  let O := sharpAdditiveObservable g hg
  let P := (O.spectral S).P (Iic A)
  have hWave (q : x.H.E) (n : ℕ) : ∀ᵐ k ∂volume,
      x.F.wave n (P q) k = if O.value n k ∈ Iic A then x.F.wave n q k else 0 := by
    rw [hF]
    exact O.spectral_event S (Iic A) measurableSet_Iic n q
  have hExt {a b : x.H.E} (hs : ∀ n, x.F.wave n a =ᵐ[volume] x.F.wave n b) : a = b := by
    rw [hF] at hs
    exact S.ext hs
  have hFix : P u = u := by
    apply hExt
    intro n
    filter_upwards [hWave u n, hHigh n] with k hk hs
    by_cases hm : O.value n k ∈ Iic A
    · exact hk.trans (ite_eq_left hm)
    · rw [hk, ite_eq_right hm]
      funext σ
      exact (not_ne_iff.mp (fun hn => hm (hs σ hn))).symm
  have hContract (q : x.H.E) : ‖P q‖ ≤ ‖q‖ :=
    response_projection_contract (O.spectral S) measurableSet_Iic q
  have huv : ‖u - v‖ ≤ δ + δ :=
    (norm_sub_le_norm_sub_add_norm_sub u w v).trans (add_le_add (by rwa [norm_sub_rev]) hv)
  have hNear : ‖u - P v‖ ≤ δ + δ := by
    rw [← hFix, ← map_sub]
    exact (hContract (u - v)).trans huv
  refine ⟨P v, ?_, (hContract v).trans hNorm, ?_, ?_, ?_⟩
  · calc
      _ ≤ ‖w - u‖ + ‖u - P v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + (δ + δ) := add_le_add hu hNear
      _ = 3 * δ := by ring
  · intro n
    filter_upwards [hWave v n, hLeg n] with k hk hs hHard
    rw [hk, hs hHard, ite_self]
  · change x.F.energy.P (Iic B) (P v) = P v
    apply hExt
    intro n
    have hGate := energy_wave (x := x) (measurableSet_Iic (a := B)) n (P v)
    have hV := energy_wave (x := x) (measurableSet_Iic (a := B)) n v
    have hP := hWave v n
    rw [show x.F.energy.P (Iic B) v = v from hEnergy] at hV
    filter_upwards [hGate, hV, hP] with k hkGate hkV hkP
    by_cases hm : (freeTotal c.hbar k).1 ∈ Iic B
    · exact hkGate.trans (ite_eq_left hm)
    · have hz := hkV.trans (ite_eq_right hm)
      rw [hkGate, ite_eq_right hm, hkP, hz, ite_self]
  · intro n
    filter_upwards [hWave v n] with k hk σ hn
    by_contra hm
    exact hn (congrFun (hk.trans (ite_eq_right hm)) σ)

end QG.Scalar.Dynamics.Radiation
