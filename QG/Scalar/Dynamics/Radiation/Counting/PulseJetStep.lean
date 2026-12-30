import QG.Scalar.Dynamics.Radiation.Counting.PulseJet

/-! Transport of the two laboratory remainders through one letter. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private normAmp_real_smul normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private idealColourTaylorLabels idealColourTaylorPolar idealColourTaylorPolar_diag
  idealColourTaylorPolar_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra

variable {c : Constants} {H : Hilbert} {L t b G F K : ℝ} {u v X Y : Amp} {q p : ℕ}

theorem idealColourVelocity_sub (S : Sectors H) (c : Constants) (A : Op H)
    (hK : (3/c.hbar)*‖A‖ ≤ K) (hX : Amplitude X) (hY : Amplitude Y) :
    normAmp (idealColourVelocity S c A hX - idealColourVelocity S c A hY) ≤
      K*(normAmp X + normAmp Y)*normAmp (X-Y) := by
  let P := idealColourTaylorPolar S c A
  let x : idealColourTaylorLabels := ⟨X,hX⟩
  let y : idealColourTaylorLabels := ⟨Y,hY⟩
  have h : P x x - P y y = P (x-y) x + P y (x-y) := by
    rw [map_sub,LinearMap.sub_apply,map_sub]
    abel
  have h₁ := idealColourVelocity_amplitude S c A hX
  have h₂ := idealColourVelocity_amplitude S c A hY
  rw [← ampLp_norm (amplitude_sub h₁ h₂),ampLp_sub h₁ h₂]
  change ‖ampLp (idealColourVelocity S c A x.property) -
    ampLp (idealColourVelocity S c A y.property)‖ ≤ _
  rw [← idealColourTaylorPolar_diag,← idealColourTaylorPolar_diag,h]
  refine (norm_add_le _ _).trans ((add_le_add (idealColourTaylorPolar_norm S c A hK (x-y) x)
    (idealColourTaylorPolar_norm S c A hK y (x-y))).trans_eq ?_)
  change K*normAmp (X-Y)*normAmp X + K*normAmp Y*normAmp (X-Y) = _
  ring

theorem PulseJet.step (h : PulseJet L b G q u v X)
    {e d z : Amp} (he : Amplitude e) (hd : Amplitude d) (hz : Amplitude z)
    (hY : Amplitude Y) (hs : ∀ k ∉ pulseRegion L p, Y k = 0)
    (hout : Y =ᵐ[volume] b • e + (X + d))
    (h₁ : normAmp d ≤ K*L*b^2) (h₂ : normAmp (d - b^2 • z) ≤ K*L*|b|^3) :
    PulseJet L b (G+K) p (e+u) (v+z) Y := by
  have hbu := line_valid h.linear b
  have hE := amplitude_sub h.valid hbu
  have heq : Y - b • (e+u) =ᵐ[volume] X - b • u + d := by
    refine (hout.sub (EventuallyEq.rfl (f := b • (e+u)))).trans ?_
    rw [smul_add,show b • e + (X + d) - (b • e + b • u) = X - b • u + d by abel]
  refine ⟨hY,hs,amplitude_add he h.linear,amplitude_add h.second hz,?_,?_⟩
  · rw [normAmp_ae_eq heq]
    exact (normAmp_add_bound hE hd).trans ((add_le_add h.firstError h₁).trans_eq (by ring))
  · rw [normAmp_ae_eq (heq.sub (EventuallyEq.rfl (f := b^2 • (v+z)))),smul_add,
      show X - b • u + d - (b^2 • v + b^2 • z) =
        (X - b • u - b^2 • v) + (d - b^2 • z) by abel]
    exact (normAmp_add_bound (amplitude_sub hE (line_valid h.second _))
      (amplitude_sub hd (line_valid hz _))).trans ((add_le_add h.secondError h₂).trans_eq (by ring))

private theorem flight_sub_smul (t b : ℝ) (X u : Amp) :
    freeFlight t (X - b • u) = freeFlight t X - b • freeFlight t u := by
  change freeFlight t (X - (b:ℂ) • u) = freeFlight t X - (b:ℂ) • freeFlight t u
  rw [← flight_smul]
  funext k i
  simp only [freeFlight,Pi.sub_apply,mul_sub]

theorem PulseJet.wait (h : PulseJet L b G q u v X)
    (hL : 1 ≤ L) (hp : q ≤ p) (t : ℝ) :
    PulseJet L b G p (freeFlight t u) (freeFlight t v) (freeFlight t X) := by
  refine ⟨freeFlight_valid t h.valid,?_,freeFlight_valid t h.linear,freeFlight_valid t h.second,?_,?_⟩
  · intro k hk
    have hx := h.support k (mt (@pulseRegion_mono L hL q p hp k) hk)
    funext i
    simp [freeFlight,hx]
  · rw [← flight_sub_smul,normAmp_flight]
    exact h.firstError
  · rw [← flight_sub_smul,← flight_sub_smul,normAmp_flight]
    exact h.secondError

set_option maxHeartbeats 800000 in
theorem PulseJet.colour (S : Sectors H) {A : Op H}
    (h : PulseJet L b G q u v X) (hL : 0 < L) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hA : (3/c.hbar)*‖A‖ ≤ K/L) (hF : 1 ≤ F) (hu : normAmp u ≤ F*L)
    (hx : normAmp X ≤ F*L*|b|) (ht : |t| ≤ 1)
    {D : ℝ} {Z : IdealColourFinitePath (-1/c.hbar) t}
    (hZ : PulseColourPath S c A L b D p h.valid Z) :
    PulseJet L b (G+(D+K*(2*F)*G)) p u
      (v+t • idealColourVelocity S c A h.linear) (Z.centre t) := by
  have hs : t ∈ uIcc 0 t := right_mem_uIcc
  let g := idealColourVelocity S c A h.valid
  let f := idealColourVelocity S c A h.linear
  have hg : Amplitude g := idealColourVelocity_amplitude S c A _
  have hf : Amplitude f := idealColourVelocity_amplitude S c A _
  have hbu := line_valid h.linear b
  have hbuN : normAmp (b • u) ≤ F*L*|b| := by
    rw [normAmp_real_smul _ h.linear,mul_comm |b|]
    gcongr
  have hSub : normAmp (g - b^2 • f) ≤ K*(2*F)*G*L*|b|^3 := by
    rw [← normAmp_ae_eq ((EventuallyEq.rfl (f := g)).sub
      (idealColourVelocity_real_smul S c A h.linear b))]
    refine (idealColourVelocity_sub S c A hA h.valid hbu).trans ?_
    calc
      _ ≤ K/L*(F*L*|b| + F*L*|b|)*(G*L*b^2) := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact h.firstError
      _ = _ := by rw [← sq_abs b]; field_simp; ring
  let d := Z.centre t - X
  have hd : Amplitude d := amplitude_sub (Z.amplitude t) h.valid
  change PulseJet _ _ _ _ u (v+t • f) _
  conv => arg 5; rw [← zero_add u]
  apply h.step (d := d) zero_amplitude hd (line_valid hf t) (Z.amplitude t)
    (fun k hk => (hZ.support t hs k hk).1) (by simp [d])
  · exact (hZ.change t hs).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · rw [show d - b^2 • t • f = (d - t • g) + t • (g - b^2 • f) by
      rw [smul_sub,smul_comm t (b^2) f]; abel]
    refine (normAmp_add_bound (amplitude_sub hd (line_valid hg _))
      (line_valid (amplitude_sub hg (line_valid hf _)) _)).trans ?_
    rw [normAmp_real_smul _ (amplitude_sub hg (line_valid hf _))]
    exact (add_le_add (hZ.jet t hs) ((mul_le_of_le_one_left
      (Real.sqrt_nonneg _) ht).trans hSub)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
