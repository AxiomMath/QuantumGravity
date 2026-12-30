import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockInverseCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator

/-! The entered-prefix energy commutator on the complement of its fixed cap. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private closing_energy_column closing_apply_graphControl
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {c : Constants} {x : Realized c}

/-- The generator commutator of an energy-graph-controlled unitary
fixing the closed cap depends only on the high-energy projection.
The bound holds in every fixed output order with a fixed input order. -/
theorem rareReturn_closing_prefix_commutator_on_tail (P : Unitary x.H x.H)
    (hP : GraphControl x.F.energy P) {d : ℝ}
    (hFix : ∀ v, boundedEnergy x d v → P v = v)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ {u y yP z : x.H.E},
      Graph x.F.energy.operator u y →
      Graph x.F.energy.operator (P u) yP →
      Graph (x.F.energy.power k) (x.F.energy.P (Ioi d) u) z →
      x.F.energy.graphBound p (yP - P y) (C * ‖z‖) := by
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, C, hq, hC, hAtP⟩ := hP p hp
  obtain ⟨r, B, hr, hB, hAtNext⟩ := hP (p+1) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge (max (q+1) r)
  refine ⟨k, 2*B+2*C, by positivity, ?_⟩
  intro u y yP z hy hyP hz
  let J := E.P (Iic d)
  let K := E.P (Ioi d)
  have cap (v : x.H.E) : P (J v) = J v := by
    apply hFix
    change (J * J) v = J v
    dsimp only [J]
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSplit (v : x.H.E) : J v + K v = v := by
    simpa only [J, K, compl_Iic] using
      response_projection_complement (x := x) (Iic d) measurableSet_Iic v
  have hTail : Graph E.operator (K u) (K y) := projectionGraph measurableSet_Ioi freqMeas hy
  have hTailP : Graph E.operator (P (K u)) (yP-J y) := by
    have hLow : Graph E.operator (J u) (J y) := projectionGraph measurableSet_Iic freqMeas hy
    have hEq : P u - J u = P (K u) := by
      calc
        P u - J u = P (J u + K u) - J u := by rw [hSplit]
        _ = P (K u) := by rw [map_add, cap]; abel
    rw [← hEq]
    exact graphSub hyP hLow
  obtain ⟨w, hw, hwN⟩ := powerMono hE ((le_max_left (q+1) r).trans hk) hz
  obtain ⟨y₁, hy₁, z₁, hz₁, hz₁N⟩ := closing_energy_column hE hq hw
  rw [graphUnique hy₁ hTail] at hz₁
  obtain ⟨w₁, hw₁, hw₁N⟩ := closing_apply_graphControl hAtP hz₁
  obtain ⟨v, hv, hvN⟩ := powerMono hE ((le_max_right (q+1) r).trans hk) hz
  obtain ⟨w₂, hw₂, hw₂N⟩ := closing_apply_graphControl hAtNext hv
  obtain ⟨y₂, hy₂, z₂, hz₂, hz₂N⟩ := closing_energy_column hE hp hw₂
  rw [graphUnique hy₂ hTailP] at hz₂
  have hDiff : yP - J y - P (K y) = yP - P y := by
    rw [← sub_add_eq_sub_sub, ← cap y, ← map_add, hSplit]
  refine ⟨z₂-w₁, ?_, ?_⟩
  · rw [← hDiff]
    exact graphSub hz₂ hw₁
  · calc
      ‖z₂-w₁‖ ≤ ‖z₂‖ + ‖w₁‖ := norm_sub_le _ _
      _ ≤ 2*(B*‖z‖) + C*(2*‖z‖) :=
        add_le_add (hz₂N.trans (mul_le_mul_of_nonneg_left
          (hw₂N.trans (mul_le_mul_of_nonneg_left hvN hB.le)) (by norm_num)))
        (hw₁N.trans (mul_le_mul_of_nonneg_left
          (hz₁N.trans (mul_le_mul_of_nonneg_left hwN (by norm_num))) hC.le))
      _ = _ := by ring

/-- A laboratory tail in a fixed input order controls the entered-prefix
term after all the actual carrying factors. This uses the same inverse
closing displacement as the installed-source price. -/
theorem rareReturn_closing_prefix_commutator_after_carry {factors : Factors x}
    (hfactors : Assigned x factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hRegular : factors.regular = Z.trans O)
    (hAfter : GraphControl x.F.energy (factors.regular.trans factors.radial))
    (m : ℕ) {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) {d : ℝ} :
    let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement)
    GraphControl x.F.energy P →
    (∀ v, boundedEnergy x d v → P v = v) →
    ∃ k j : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
      ∀ (b T σ : ℝ), L*b^2 ≤ 1 →
      let g := L • dilate L f
      let t := L*T
      let D := (x.F.scaling L).symm
      let U := x.J.trans x.energyMap
      let q := freeFlight t g
      let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
      ∀ {r y yP z : x.H.E},
        Graph x.F.energy.operator r y →
        Graph x.F.energy.operator (P (x.F.free (t*σ) r)) yP →
        Graph (x.F.energy.power k) (x.F.energy.P (Ioi d) r) z →
        x.F.energy.graphBound m
          (Q (D (x.F.free (t-t*σ) (factors.radial (O (Z (yP-P (x.F.free (t*σ) y))))))))
          (C * L^(j+3*m) * ‖z‖) := by
  intro P hP hFix
  obtain ⟨j, C, hC, hCarry⟩ := rareReturn_closing_clock_inverse_carry hfactors S hF m hδ hM hN
  obtain ⟨p, B, hp, hB, hAfterP⟩ := hAfter j (Nat.cast_nonneg _)
  obtain ⟨k, K, hK, hComm⟩ := rareReturn_closing_prefix_commutator_on_tail P hP hFix hp
  refine ⟨k, j, C*B*K, by positivity, ?_⟩
  intro L hL f hf hBand hfN b T σ hb g t D U q Q r y yP z hy hyP hz
  let E := x.F.energy
  have hL₀ := zero_lt_one.trans_le hL
  have hProj : E.P (Ioi d) (x.F.free (t*σ) r) = x.F.free (t*σ) (E.P (Ioi d) r) := by
    change E.P (Ioi d) (E.bounded (forward c.hbar (t*σ)) r) =
      E.bounded (forward c.hbar (t*σ)) (E.P (Ioi d) r)
    rw [← boundedInd E measurableSet_Ioi, boundedMul E (indBB measurableSet_Ioi) (forwardBB _ _),
      mul_comm, ← boundedMul E (forwardBB _ _) (indBB measurableSet_Ioi)]
  obtain ⟨hHigh, hNorm⟩ := response_free_energyGraph k (t*σ) hz
  rw [← hProj] at hHigh
  have hY := boundedPreserves freqMeas (forwardBB c.hbar (t*σ)) hy
  obtain ⟨a, ha, haN⟩ := hComm hY hyP hHigh
  have haN' := haN.trans (by rw [hNorm] : K*‖x.F.free (t*σ) z‖ ≤ K*‖z‖)
  obtain ⟨v, hv, hvN⟩ := closing_apply_graphControl hAfterP ha
  rw [hRegular] at hv
  change Graph (E.power j) (factors.radial (O (Z (yP-P (x.F.free (t*σ) y))))) v at hv
  obtain ⟨hV, hVN⟩ := response_free_energyGraph j (t-t*σ) hv
  rw [hF] at hV
  obtain ⟨w, hw, hwN⟩ := sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg j) hV
  rw [max_eq_right hL, Real.rpow_natCast] at hwN
  rw [← hF] at hw
  have hScale : (S.scaling L).symm = D := by
    dsimp only [D]
    rw [hF]
    rfl
  rw [hScale] at hw
  rw [hF] at hVN
  let α := -(((L*b : ℝ) : ℂ)) • freeFlight T f
  have hα : Amplitude α := amplitude_smul _ (freeFlight_valid _ hf)
  have hαBand : ∀ᵐ a ∂volume, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → α a = 0 := by
    apply ae_of_all
    intro a ha
    funext i
    change (-(((L*b : ℝ) : ℂ))) * freeFlight T f a i = 0
    rw [freeFlight, congrFun (hBand a ha) i]
    simp
  have hb₁ : |b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg b) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg b) hL).trans hb
  have hαN : normAmp α ≤ L*N := by
    rw [← ampLp_norm hα, ampLp_smul _ (freeFlight_valid T hf), norm_smul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm (freeFlight_valid T hf), normAmp_flight,
      abs_mul, abs_of_pos hL₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hb₁).trans hfN) hL₀.le
  have hLabel : dilate L α = -((b : ℂ) • q) := by
    change dilate L (-(((L*b : ℝ) : ℂ)) • freeFlight T f) =
      -((b : ℂ) • freeFlight (L*T) ((L : ℂ) • dilate L f))
    have hFlight : freeFlight (L*T) ((L : ℂ) • dilate L f) =
        (L : ℂ) • freeFlight (L*T) (dilate L f) := by
      funext a i
      simp only [freeFlight, Pi.smul_apply, smul_eq_mul]
      ring
    rw [dilate_smul_amp, hFlight, flight_dilate hL₀, Complex.ofReal_mul,
      smul_smul, mul_comm (b : ℂ), neg_smul]
  obtain ⟨s, hs, hsN⟩ := hCarry hL hα hαBand hαN hw
  rw [hLabel] at hs
  refine ⟨s, hs, ?_⟩
  rw [hVN] at hwN
  calc
    ‖s‖ ≤ C * L^(3*m) * ‖w‖ := hsN
    _ ≤ C * L^(3*m) * (L^j * (B * (K * ‖z‖))) := by
      gcongr
      exact hwN.trans (mul_le_mul_of_nonneg_left
        (hvN.trans (mul_le_mul_of_nonneg_left haN' hB.le)) (by positivity))
    _ = _ := by rw [pow_add]; ring

end QG.Scalar.Fields
