import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftHomogeneous
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftPower
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-! Energy-ball transport through the actual displaced comoving radial clock. -/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- The norm and the top energy graph control all intermediate graphs at the same ball radius. -/
theorem softBall_intermediate (E : Spectrum H) (hE : E.nonnegative)
    {R B : ℝ} (hR : 1 ≤ R) {N : ℕ} {v : H.E} (hv : ‖v‖ ≤ B)
    (hTop : E.graphBound N v (B * R^N)) {p : ℝ} (hp : 0 ≤ p) (hpN : p ≤ N) :
    E.graphBound p v (2 * B * R^p) := by
  let I := Icc (0 : ℝ) (R-1)
  have hI : MeasurableSet I := measurableSet_Icc
  have hR₀ : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hCap : ∀ᵐ e ∂E.law (E.P I v), e ≤ R-1 := by
    rw [projLaw E hI]
    exact (ae_restrict_mem hI).mono fun _ he => he.2
  obtain ⟨z, hz, hzN⟩ := positivePower_of_upper_support E hE hp hR₀ hCap
  have hBase : 1 + (R-1) = R := by ring
  have hlo : E.graphBound p (E.P I v) (R^p * B) := by
    rw [hBase] at hzN
    exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract E hI v).trans hv) (by positivity : 0 ≤ R^p))⟩
  obtain ⟨w, hw, hwN⟩ := rareReturn_power_of_low_and_high E hE hR₀ hpN hlo hTop
  refine ⟨w, hw, hwN.trans_eq ?_⟩
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  rw [hBase, ← Real.rpow_natCast, ← mul_left_comm B, ← Real.rpow_add hRpos, sub_add_cancel]
  ring

private theorem softBall_weight_neg (w : Space3 → ℝ) (g : Amp) :
    weightAmp w (-g) = -weightAmp w g := by
  funext k
  exact smul_neg (w k : ℂ) (g k)

private theorem softBall_weight_flight (w : Space3 → ℝ) (T : ℝ) (g : Amp) :
    weightAmp w (freeFlight T g) = freeFlight T (weightAmp w g) := by
  funext k i
  simp only [weightAmp, freeFlight, Pi.smul_apply, smul_eq_mul]
  ring

/-- Both coherent displacements preserve the ball radius given the norm and the top graph. -/
theorem softBall_displacement (S : Sectors H) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {R B : ℝ}, 1 ≤ R → ∀ {g : Amp}, Amplitude g →
      1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R →
      Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) →
      normAmp (weightAmp (softConcentrationWeight c (N+2)) g) ≤ Real.sqrt R →
      ∀ {v : H.E}, ‖v‖ ≤ B → (S.fock c.hbar).energy.graphBound N v (B * R^N) →
        (S.fock c.hbar).energy.graphBound N (S.displacement g v) (C * B * R^N) ∧
        (S.fock c.hbar).energy.graphBound N ((S.displacement g).symm v) (C * B * R^N) := by
  obtain ⟨C, hC, hDisp⟩ := soft_displacement_power (c := c) S N
  refine ⟨2*C, by linarith, ?_⟩
  intro R B hR g hg hd hgW hgN v hv hTop
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  have hB : 0 ≤ 2*B := by positivity [(norm_nonneg v).trans hv]
  have hAll (p : ℝ) (hp : p ∈ Icc (0 : ℝ) (N : ℝ)) :
      E.graphBound p v ((2*B) * R^p) := softBall_intermediate E hE hR hv hTop hp.1 hp.2
  have hPrice : C * R^N * (2*B) = 2*C*B*R^N := by ring
  have hFwd := hDisp hR hB hg hd hgW hgN hAll
  rw [hPrice] at hFwd
  refine ⟨hFwd, ?_⟩
  have hPair : pairAmp (-g) (weightAmp (fun k => c.hbar*‖k‖) (-g)) =
      pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g) := by
    rw [softBall_weight_neg, ← neg_one_smul ℂ g, ← neg_one_smul ℂ (weightAmp _ g),
      pair_smul_left, pair_smul_right]
    simp
  have hNegD : 1 + (pairAmp (-g) (weightAmp (fun k => c.hbar*‖k‖) (-g))).re ≤ R := by
    rwa [hPair]
  have hNegW : Amplitude (weightAmp (softConcentrationWeight c (N+2)) (-g)) := by
    rw [softBall_weight_neg]
    exact amplitude_neg hgW
  have hNegN : normAmp (weightAmp (softConcentrationWeight c (N+2)) (-g)) ≤ Real.sqrt R := by
    rw [softBall_weight_neg, ← ampLp_norm (amplitude_neg hgW), ampLp_neg hgW, norm_neg, ampLp_norm hgW]
    exact hgN
  have hInv := hDisp hR hB (amplitude_neg hg) hNegD hNegW hNegN hAll
  rw [hPrice] at hInv
  rwa [S.displacement_symm hg]

/-- The installed radial wait in the frame moving with the freely transported label. -/
def softMovingClock (f : Factors x) (S : Sectors x.H) (L T : ℝ) (g : Amp) (v : x.H.E) : x.H.E :=
  (S.displacement (freeFlight T g)).symm
    ((S.scaling L).symm (f.radial.symm (x.F.free (L*T) (f.radial (S.scaling L (S.displacement g v))))))

/-- At each date, undoing the displacement and dilation leaves precisely the radial commutator norm. -/
theorem softMovingClock_sub_free_norm (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L) (T : ℝ)
    {g : Amp} (hg : Amplitude g) (v : x.H.E) :
    let z := S.scaling L (S.displacement g v)
    ‖softMovingClock f S L T g v - x.F.free T v‖ =
      ‖x.F.free (L*T) (f.radial z) - f.radial (x.F.free (L*T) z)‖ := by
  intro z
  let W := S.scaling L
  let D := S.displacement (freeFlight T g)
  let P := (f.radial.symm.trans W.symm).trans D.symm
  have h₁ : P (x.F.free (L*T) (f.radial z)) = softMovingClock f S L T g v := rfl
  have hFlight : x.F.free (L*T) z = W (D (x.F.free T v)) := by
    change x.F.free (L*T) (S.scaling L (S.displacement g v)) =
      S.scaling L (S.displacement (freeFlight T g) (x.F.free T v))
    rw [hF, S.free_scaling c.quantum hL, S.free_displacement c.quantum T hg]
  have h₂ : P (f.radial (x.F.free (L*T) z)) = x.F.free T v := by
    rw [hFlight]
    simp only [P, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← h₁, ← h₂, ← map_sub, P.norm_map]

/-- The moving radial clock preserves the energy-ball price, uniformly in scale and signed date. -/
theorem softBall_moving_clock (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Factors x} {d₀ : ℝ} (hd₀ : 0 < d₀) (N : ℕ)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ N N ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ N N) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (T : ℝ) {R B : ℝ}, 1 ≤ R →
      ∀ {g : Amp}, Amplitude g →
        1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R →
        Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) →
        normAmp (weightAmp (softConcentrationWeight c (N+2)) g) ≤ Real.sqrt R →
        ∀ {v : x.H.E}, ‖v‖ ≤ B → x.F.energy.graphBound N v (B * R^N) →
          x.F.energy.graphBound N (softMovingClock f S L T g v) (C * B * R^N) := by
  obtain ⟨K, hK, K', hK', hClock⟩ :=
    softHomogeneous_radial_clock S hF hd₀ (Nat.cast_nonneg N) hRadial hRadialInv hOrders
  obtain ⟨C, hC, hDisp⟩ := softBall_displacement (c := c) S N
  let M := K'*K*C
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK' hK) hC
  refine ⟨C*M, one_le_mul_of_one_le_of_one_le hC hM, ?_⟩
  intro L hL T R B hR g hg hd hw hwN v hv hTop
  let q := freeFlight T g
  let u := (S.scaling L).symm
    (f.radial.symm (x.F.free (L*T) (f.radial (S.scaling L (S.displacement g v)))))
  have hB : 0 ≤ B := (norm_nonneg v).trans hv
  rw [hF] at hTop
  have hIn := (hDisp hR hg hd hw hwN hv hTop).1
  rw [← hF] at hIn
  obtain ⟨y, hy, hyN⟩ := hIn
  obtain ⟨z, hz, hzN⟩ := (hClock hL hy).2.2 T
  have hMid : x.F.energy.graphBound N u ((M*B) * R^N) := by
    refine ⟨z, hz, hzN.trans ?_⟩
    calc
      _ ≤ K'*K * (C*B*R^N) := mul_le_mul_of_nonneg_left hyN (by positivity)
      _ = _ := by dsimp only [M]; ring
  have hNorm : ‖u‖ ≤ M*B := by
    have hFreeNorm := (lowerClock_freeUnitary x (L*T)).norm_map
      (f.radial (S.scaling L (S.displacement g v)))
    change ‖x.F.free (L*T) (f.radial (S.scaling L (S.displacement g v)))‖ =
      ‖f.radial (S.scaling L (S.displacement g v))‖ at hFreeNorm
    dsimp only [u]
    simp only [LinearIsometryEquiv.norm_map, hFreeNorm]
    exact hv.trans (le_mul_of_one_le_left hB hM)
  have hq : Amplitude q := freeFlight_valid T hg
  have hqD : 1 + (pairAmp q (weightAmp (fun k => c.hbar*‖k‖) q)).re ≤ R := by
    dsimp only [q]
    rw [softBall_weight_flight, flight_pair]
    exact hd
  have hqW : Amplitude (weightAmp (softConcentrationWeight c (N+2)) q) := by
    dsimp only [q]
    rw [softBall_weight_flight]
    exact freeFlight_valid T hw
  have hqN : normAmp (weightAmp (softConcentrationWeight c (N+2)) q) ≤ Real.sqrt R := by
    dsimp only [q]
    rw [softBall_weight_flight, normAmp_flight]
    exact hwN
  rw [hF] at hMid ⊢
  have hOut := (hDisp hR hq hqD hqW hqN hNorm hMid).2
  rwa [show C * (M*B) * R^N = C*M*B*R^N by ring] at hOut

end QG.Scalar.Dynamics.Radiation
