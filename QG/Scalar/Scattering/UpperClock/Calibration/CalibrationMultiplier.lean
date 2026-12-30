import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFuture
import QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetryDiagonal

/-! The calibration gate as a real diagonal multiplier on the realized Fock space. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel QG.Recognition Canonical.RadialDelay Canonical.CellRegion
open private fittedEnergy_rotate fittedLegEnergy_rotate
  from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private window_perm carrier_perm realizedSectors
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private trialSoftSymbol trialSoftSymbol_borel
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private realDiagonal_physical from QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetryDiagonal

private theorem calibrationWindowSet_perm (c : Constants) (W : Windows) {n : ℕ}
    (e : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ e ∈ windowSet c W n ↔ k ∈ windowSet c W n :=
  window_perm c W e k

namespace ParticleCalibration

theorem unitBand_measurable (j : ℕ) : MeasurableSet (unitBand j) :=
  measurableSet_Ico.preimage measurable_id.norm

theorem unitBand_invariant (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    R k ∈ unitBand j ↔ k ∈ unitBand j := by
  simp only [unitBand, mem_ofPred_eq, R.norm_map]

private theorem band_measurable (d j : ℕ) : MeasurableSet (band d j) :=
  (unitBand_measurable j).preimage (measurable_const_smul ((2:ℝ)^d))

private theorem band_rotate (d j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    R k ∈ band d j ↔ k ∈ band d j := by
  change (2:ℝ)^d • R k ∈ unitBand j ↔ (2:ℝ)^d • k ∈ unitBand j
  rw [← map_smul, unitBand_invariant]

private theorem loadLeg_measurable (c : Constants) (d : ℕ) :
    Measurable (fun k : Space3 => c.hbar * min ‖k‖ ((2:ℝ)^d)⁻¹) :=
  measurable_const.mul (measurable_id.norm.min measurable_const)

private theorem gateValue_measurable (c : Constants) (W : Windows) (start D : ℝ) (d n : ℕ) :
    Measurable (gateValue c W start D d : Shell n → ℝ) := by
  let j := W.stage (2^d)
  have hB : Measurable (qBand c d j : Shell n → ℝ) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      ((band_measurable d j).preimage (measurable_pi_apply i))
      ((loadLeg_measurable c d).comp (measurable_pi_apply i)) measurable_const
  have hG : Measurable (qGlobal c d : Shell n → ℝ) :=
    (Finset.measurable_sum _ fun i _ =>
      (loadLeg_measurable c d).comp (measurable_pi_apply i)).div_const _
  have hσ : Measurable (sigma c d j : Shell n → ℝ) :=
    Finset.measurable_sum _ fun i _ => Measurable.ite
      ((band_measurable d j).preimage (measurable_pi_apply i))
      ((measurable_const.mul (measurable_pi_apply i).norm).pow_const _) measurable_const
  have hstep : Measurable step := (step_smooth 0).continuous.measurable
  have hbeta (a : ℕ) {f : Shell n → ℝ} (hf : Measurable f) :
      Measurable (fun k => beta j a (f k)) :=
    (hstep.comp (measurable_const.mul hf)).mul (hstep.comp (measurable_const.div hf))
  apply Measurable.ite
  · exact (windowSet_borel c W n).compl.inter
      ((carrier_measurable c W start n).compl.inter (measurableSet_le hσ measurable_const))
  · exact (hB.inv.mul (hbeta 128 hB)).mul (hbeta 32 hG)
  · exact measurable_const

private theorem gateValue_perm (c : Constants) (W : Windows) (start D : ℝ) (d n : ℕ)
    (e : Equiv.Perm (Fin n)) (k : Shell n) :
    gateValue c W start D d (k ∘ e) = gateValue c W start D d k := by
  let j := W.stage (2^d)
  have hB : qBand c d j (k ∘ e) = qBand c d j k := by
    unfold qBand
    congr 1
    exact Equiv.sum_comp e (fun i =>
      if k i ∈ band d j then c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹ else 0)
  have hG : qGlobal c d (k ∘ e) = qGlobal c d k := by
    unfold qGlobal load
    congr 1
    exact Equiv.sum_comp e (fun i => c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹)
  have hσ : sigma c d j (k ∘ e) = sigma c d j k :=
    Equiv.sum_comp e (fun i => if k i ∈ band d j then (c.hbar * ‖k i‖)^2 else 0)
  simp only [gateValue, calibrationWindowSet_perm, carrier_perm,
    ← show j = W.stage (2^d) from rfl, hB, hG, hσ]

private theorem gateValue_rotate (c : Constants) (W : Windows) (start D : ℝ) (d n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    gateValue c W start D d (R ∘ k) = gateValue c W start D d k := by
  simp only [gateValue, windowSet, QG.Canonical.CellRegion.carrier, fastLegs, mem_ofPred_eq,
    fittedEnergy_rotate, Function.comp_apply, fittedLegEnergy_rotate, qBand, qGlobal, load, sigma,
    band_rotate, R.norm_map]

private def gateObservable (c : Constants) (W : Windows) (start D : ℝ) (d : ℕ) :
    Boson.ShellObservable ℝ :=
  ⟨fun _ => gateValue c W start D d, gateValue_measurable c W start D d,
    gateValue_perm c W start D d⟩

def gate {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ) : Op x.H :=
  ((gateObservable c W start D d).spectral (realizedSectors x)).bounded
    (trialSoftSymbol ((W.stage (2^d) : ℝ)^128))

theorem gate_wave {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d n : ℕ)
    (v : x.H.E) :
    x.F.wave n (gate x W start D d v) =ᵐ[volume] fun k =>
      (gateValue c W start D d k : ℂ) • x.F.wave n v k := by
  filter_upwards [(gateObservable c W start D d).spectral_bounded (realizedSectors x)
    (trialSoftSymbol_borel (by positivity : 0 ≤ (W.stage (2^d) : ℝ)^128)) n v] with k hk
  change x.F.wave n (gate x W start D d v) k = _ at hk
  rw [hk]
  have h := abs_le.mp (gateValue_bound c W start D d k)
  simp only [gateObservable, trialSoftSymbol, min_eq_left h.2, max_eq_right h.1]
  rfl

theorem gate_selfAdjoint {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ) :
    IsSelfAdjoint (gate x W start D d) := by
  change (gate x W start D d).adjoint = _
  rw [gate, boundedAdj _ (trialSoftSymbol_borel (by positivity))]
  congr 1
  funext t
  exact Complex.conj_ofReal _

theorem gate_physical {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ) :
    FittedOrderedSymmetry.Physical x (gate x W start D d) :=
  realDiagonal_physical _ (fun _ => gateValue c W start D d)
    (gate_wave x W start D d) (fun R n k => gateValue_rotate c W start D d n R k)

theorem gate_spatial {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ)
    (B : Set Space3) (hB : MeasurableSet B) :
    Commute (gate x W start D d) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  apply ContinuousLinearMap.ext
  intro v
  let A : Set Four := Prod.snd ⁻¹' B
  let P := x.F.charge.P A
  let G := gate x W start D d
  change G (P v) = P (G v)
  apply wave_extensionality x.F
  intro n
  have hA : MeasurableSet A := measurable_snd hB
  filter_upwards [gate_wave x W start D d n (P v), gate_wave x W start D d n v,
    x.F.particles A hA n v, x.F.particles A hA n (G v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂]
  split_ifs <;> simp

theorem gate_free {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ) (t : ℝ) :
    Commute (gate x W start D d) (x.F.free t : Op x.H) := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  filter_upwards [gate_wave x W start D d n (x.F.free t v), gate_wave x W start D d n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (gate x W start D d v)]
    with k h₁ h₂ h₃ h₄
  simp only [mul_apply_eq_comp]
  rw [h₁]
  change _ • x.F.wave n (x.F.energy.bounded (forward c.hbar t) v) k =
    x.F.wave n (x.F.energy.bounded (forward c.hbar t) (gate x W start D d v)) k
  rw [h₄, h₃, h₂, smul_comm]

theorem gate_exterior {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ)
    {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ) :
    Commute (gate x W start D d) (exteriorCut x hf b) := by
  apply ContinuousLinearMap.ext
  intro v
  let P := exteriorCut x hf b
  let G := gate x W start D d
  change G (P v) = P (G v)
  apply wave_extensionality x.F
  intro n
  have hP (w : x.H.E) : x.F.wave n (P w) =ᵐ[volume]
      fun k => if k ∈ exterior f b n then x.F.wave n w k else 0 :=
    shellSetProjection_wave x _ _ _ n w
  filter_upwards [gate_wave x W start D d n (P v), gate_wave x W start D d n v,
    hP v, hP (G v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂]
  split_ifs <;> simp

theorem gate_active {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ)
    (hl : Late c W d) : windowCut x d * gate x W start D d = gate x W start D d := by
  apply ContinuousLinearMap.ext
  intro v
  change windowCut x d (gate x W start D d v) = gate x W start D d v
  apply wave_extensionality x.F
  intro n
  filter_upwards [windowCut_wave x d n (gate x W start D d v), gate_wave x W start D d n v]
    with k hw hg
  by_cases hk : k ∈ window c d n
  · simpa only [ite_eq_left hk] using hw
  · have hzero : gateValue c W start D d k = 0 := by
      by_contra hne
      exact hk (hl.gate_support hne).1
    simpa only [ite_eq_right hk, hg, hzero, Complex.ofReal_zero, zero_smul] using hw

def Protected {c : Constants} (x : Realized c) (W : Windows) (start : ℝ) (v : x.H.E) : Prop :=
  finiteCount x 4 v ∨ boundedEnergy x 1 v ∨
  ∀ n, ∀ᵐ k ∂volume, k ∉ windowSet c W n → ¬carrier c W start k → x.F.wave n v k = 0

private theorem gateValue_excludes {c : Constants} {W : Windows} {start D : ℝ} {d n : ℕ} {k : Shell n}
    (h : gateValue c W start D d k ≠ 0) : k ∉ windowSet c W n ∧ ¬carrier c W start k := by
  dsimp only [gateValue] at h
  split at h
  · rename_i hk
    exact ⟨hk.1, hk.2.1⟩
  · exact (h rfl).elim

theorem gate_protected {c : Constants} (x : Realized c) (W : Windows) (start D : ℝ) (d : ℕ)
    (hl : Late c W d) {v : x.H.E} (hv : Protected x W start v) : gate x W start D d v = 0 := by
  have he (n : ℕ) : ∀ᵐ k ∂volume, gateValue c W start D d k ≠ 0 → x.F.wave n v k = 0 := by
    rcases hv with hc | he | hw
    · by_cases hn : 4 < n
      · exact ((finiteCount_iff 4 v).mp hc n hn).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ hk => (hn (hl.gate_support hk).2.1).elim
    · exact ((boundedEnergy_iff 1 v).mp he n).mono fun _ h hk => h (hl.gate_support hk).2.2.1
    · exact (hw n).mono fun _ h hk => h (gateValue_excludes hk).1 (gateValue_excludes hk).2
  apply wave_extensionality x.F
  intro n
  have hzero : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [realizedSectors, zero_smul] using (realizedSectors x).wave_smul n 0 0
  filter_upwards [gate_wave x W start D d n v, he n, hzero] with k hg hvk hz
  by_cases hk : gateValue c W start D d k = 0
  · rw [hg, hk, Complex.ofReal_zero, zero_smul, hz, Pi.zero_apply]
  · rw [hg, hvk hk, smul_zero, hz, Pi.zero_apply]

end ParticleCalibration
end QG.Scalar.Scattering
