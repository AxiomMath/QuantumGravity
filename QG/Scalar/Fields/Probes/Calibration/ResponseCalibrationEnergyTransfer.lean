import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSlice
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEndpointCut

/-! Free-energy transfer of the installed calibration on the physical Fock carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition Canonical.RadialDelay QG.Spectral
open private calibrationGated_energy from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCommutator
open private calibrationEnergy_scaledTotal from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEnergy
open private responseCalibration_endpointEnergy_add from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowEnergy
open private installedRawRow_out installedRawRow_in
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSpectatorRow
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

private theorem gated_energyProjection_raw {c : Constants} (x : Realized c) (W : Windows)
    (start cap : ℝ) (d : ℕ) {U : Set ℝ} (hU : MeasurableSet U) (v : x.H.E) (a m : ℕ) :
    ∀ᵐ p : Modes a × Modes m ∂(dm a).prod (dm m),
      responseCalibrationEndpointEnergy c ((2 : ℝ)^d) p.1 p.2 ∉ U →
      raw (x.F.wave (a+m) (gated x W start cap d (x.F.energy.P U v))) p.1 p.2 = 0 := by
  let r := (2 : ℝ)^d
  let f := ind U
  have hf : IsBoundedBorel (fun e => f (e/r)) := by
    obtain ⟨M,hM⟩ := (indBB hU).2
    exact ⟨(indBB hU).1.comp (measurable_id.div_const r), M, fun e => hM _⟩
  rw [← boundedInd x.F.energy hU, calibrationGated_energy x W start cap d (indBB hU)]
  have hw := fock_energy_bounded_wave x.F hf (a+m) (gated x W start cap d v)
  have hm := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (a+m))))
    (ν := (Measure.count : Measure (Spins (a+m))))).ae hw
  filter_upwards [(join_preserving a m).quasiMeasurePreserving.ae hm] with p hp hOut
  have hE : (freeTotal c.hbar (Removal.join p.1 p.2).1).1 / r ∉ U := by
    rw [← calibrationEnergy_scaledTotal]
    exact hOut
  change x.F.wave (a+m) (x.F.energy.bounded (fun e => f (e/r)) (gated x W start cap d v))
      (Removal.join p.1 p.2).1 =
    f ((freeTotal c.hbar (Removal.join p.1 p.2).1).1 / r) •
      x.F.wave (a+m) (gated x W start cap d v) (Removal.join p.1 p.2).1 at hp
  have hzero : f ((freeTotal c.hbar (Removal.join p.1 p.2).1).1 / r) = 0 :=
    indicator_of_notMem hE _
  rw [hzero, zero_smul] at hp
  change raw (x.F.wave (a+m) (x.F.energy.bounded (fun e => f (e/r))
    (gated x W start cap d v))) p.1 p.2 = 0
  rw [raw, hp, Pi.zero_apply, mul_zero]

private theorem endpoint_energy_transfer (c : Constants) {r : ℝ} (hr : 0 < r)
    {j p n m : ℕ} (hp : p ≤ 7) (hn : n ≤ 7)
    (u : Modes p) (v : Modes n) (z : Modes m)
    (hu : u.1 ∈ trialLegSet (unitBand j) p) (hv : v.1 ∈ trialLegSet (unitBand j) n) :
    |responseCalibrationEndpointEnergy c r u z - responseCalibrationEndpointEnergy c r v z| ≤
      7 * (c.hbar / r * width j) := by
  have hquant : 0 ≤ c.hbar / r := div_nonneg c.quantum.le hr.le
  have hwidth : 0 ≤ c.hbar / r * width j := mul_nonneg hquant (width_pos j).le
  have hs {a : ℕ} (ha : a ≤ 7) (k : Shell a) (hk : k ∈ trialLegSet (unitBand j) a) :
      (∑ i, c.hbar/r * ‖k i‖) ≤ 7 * (c.hbar/r * width j) := by
    calc
      _ ≤ ∑ _ : Fin a, (c.hbar/r * width j) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (show ‖k i‖ < width j from (hk i).2).le hquant
      _ = a * (c.hbar/r * width j) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hwidth
  rw [responseCalibration_endpointEnergy_add, responseCalibration_endpointEnergy_add,
    add_sub_add_right_eq_sub, abs_le]
  have h₁ := hs hp u.1 hu
  have h₂ := hs hn v.1 hv
  have h₃ : 0 ≤ ∑ i, c.hbar/r * ‖u.1 i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg hquant (norm_nonneg _)
  have h₄ : 0 ≤ ∑ i, c.hbar/r * ‖v.1 i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg hquant (norm_nonneg _)
  exact ⟨by linarith, by linarith⟩

private theorem einstein_kernel_slice_energy_separated {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (d : ℕ) {j : ℕ} (B : Assignment j) {L : ℝ} (hL : 0 < L)
    (e : {e // e ∈ terms c B}) (s q : ℕ) {U V : Set ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, 7 * (c.hbar / (2 : ℝ)^d * width j) < |b-a|)
    (v w : x.H.E) :
    ⟪gated x W start cap d (x.F.energy.P V w),
      (einsteinKernel c B hL e).slice x d (s,q) (gated x W start cap d (x.F.energy.P U v))⟫_ℂ = 0 := by
  let p := Fintype.card (TrialNegativeSlots e.val.1) + 2
  let n := Fintype.card (TrialPositiveSlots e.val.1) + 2
  let μ := ((dm p).prod (dm n)).prod (dm (s+q))
  let ν := ((dm p).prod (dm n)).prod
    ((dm (s+q)).restrict (installedSpectatorCount (unitBand j) s (s+q)))
  have hp : p ≤ 7 := by
    have h := Fintype.card_le_of_injective (f := Subtype.val)
      (Subtype.val_injective : Function.Injective (Subtype.val : TrialNegativeSlots e.val.1 → Fin 3))
    rw [Fintype.card_fin] at h
    change Fintype.card (TrialNegativeSlots e.val.1) ≤ 3 at h
    dsimp [p]
    omega
  have hn : n ≤ 7 := by
    have h := Fintype.card_le_of_injective (f := Subtype.val)
      (Subtype.val_injective : Function.Injective (Subtype.val : TrialPositiveSlots e.val.1 → Fin 3))
    rw [Fintype.card_fin] at h
    change Fintype.card (TrialPositiveSlots e.val.1) ≤ 3 at h
    dsimp [n]
    omega
  rw [einsteinKernel_slice_rawPosition B e hL x]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun b => ?_
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  apply ae_mono (show ν ≤ μ from Measure.prod_mono le_rfl Measure.restrict_le_self)
  filter_upwards [(installedRawRow_out p n (s+q)).ae
    (gated_energyProjection_raw x W start cap d hV w p (s+q)),
    (installedRawRow_in p n (s+q)).ae
    (gated_energyProjection_raw x W start cap d hU v n (s+q))] with z ho hi
  change installedRawRowIntegrand x.F (einsteinRawPositionKernel B (L := L) e b)
    (gated x W start cap d (x.F.energy.P U v))
    (gated x W start cap d (x.F.energy.P V w)) z = 0
  by_cases hK : einsteinRawPositionKernel B (L := L) e b z.1.1 z.1.2 = 0
  · rw [installedRawRowIntegrand, hK, zero_mul, zero_mul]
  obtain ⟨hKo, hKi⟩ := einsteinRawPositionKernel_support B e hL b z.1.1 z.1.2 hK
  by_cases hout : responseCalibrationEndpointEnergy c ((2 : ℝ)^d) z.1.1 z.2 ∈ V
  · by_cases hin : responseCalibrationEndpointEnergy c ((2 : ℝ)^d) z.1.2 z.2 ∈ U
    · exact ((not_lt_of_ge (endpoint_energy_transfer c (by positivity) hp hn
        z.1.1 z.1.2 z.2 hKo hKi)) (hsep _ hin _ hout)).elim
    · rw [installedRawRowIntegrand, hi hin, mul_zero]
  · rw [installedRawRowIntegrand, ho hout, map_zero, mul_zero, zero_mul]

/-- Matrix elements of the actual Einstein dyad vanish between spectral
sets separated by more than the seven-leg energy transfer at that dyad. -/
theorem einsteinDyad_energy_separated {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (first d : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hLate : first ≤ d → Late c W d) {U V : Set ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V,
      7 * (c.hbar / (2 : ℝ)^d * width (W.stage (2^d))) < |b-a|)
    (v w : x.H.E) :
    ⟪x.F.energy.P V w,
      dyad x W start cap first (einsteinTable c L hL) d (x.F.energy.P U v)⟫_ℂ = 0 := by
  by_cases hd : first ≤ d
  · let j := W.stage ((2 : ℝ)^d)
    let S (K : BandKernel c j) :=
      ⟪x.F.energy.P V w, K.entry x W start cap d (x.F.energy.P U v)⟫_ℂ
    have hEntry (B : Assignment j) (e : {e // e ∈ terms c B}) :
        S (einsteinKernel c B (hL j) e) = 0 := by
      have h := (einsteinKernel c B (hL j) e).entry_hasSum x W start cap d (hLate hd)
        (x.F.energy.P U v) (x.F.energy.P V w)
      have h' : HasSum (fun _ : ℕ × ℕ => (0 : ℂ)) (S (einsteinKernel c B (hL j) e)) :=
        h.congr_fun fun ⟨s,q⟩ => by
          rw [einstein_kernel_slice_energy_separated x W start cap d B (hL j) e
            s q hU hV hsep v w,
            einstein_kernel_slice_energy_separated x W start cap d B (hL j) e
              s q hV hU (fun a ha b hb => by rw [abs_sub_comm]; exact hsep b hb a ha) w v]
          simp
      simpa only [tsum_zero] using h'.tsum_eq.symm
    rw [dyad, ite_eq_left hd, atScale]
    have hList (l : List (BandKernel c j)) :
        ⟪x.F.energy.P V w, (l.map (BandKernel.entry x W start cap d)).sum
          (x.F.energy.P U v)⟫_ℂ = (l.map S).sum := by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, add_apply, inner_add_right, ih, S]
    rw [hList, einsteinTable_sum c L hL j]
    simp [hEntry]
  · simp [dyad, hd]

/-- The unit transfer bound follows from the physical dyad scale once the
starting scale pays the retained stage width. -/
theorem einsteinGenerator_energy_separated {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (first i m : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hLate : ∀ d ≥ first, Late c W d)
    (hWidth : ∀ d ≥ first, 7 * c.hbar * width (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, 1 < |b-a|) (v w : x.H.E) :
    ⟪x.F.energy.P V w, generator (dyad x W start cap first (einsteinTable c L hL)) i m
      (x.F.energy.P U v)⟫_ℂ = 0 := by
  rw [generator_apply, inner_sum]
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : first ≤ d
  · refine einsteinDyad_energy_separated x W start cap first d L hL (hLate d) hU hV ?_ v w
    intro a ha b hb
    have hr : (0 : ℝ) < 2^d := by positivity
    have hw : 7 * c.hbar * width (W.stage ((2 : ℝ)^d)) / (2 : ℝ)^d ≤ 1 :=
      (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hWidth d hd)
    have he : 7 * (c.hbar / (2 : ℝ)^d * width (W.stage ((2 : ℝ)^d))) =
        7 * c.hbar * width (W.stage ((2 : ℝ)^d)) / (2 : ℝ)^d := by ring
    rw [he]
    exact hw.trans_lt (hsep a ha b hb)
  · simp [dyad, hd]

/-- A common late start enforces unit transfer on every subsequent
calibration scale of the chosen slow schedule. -/
theorem einstein_energy_width_eventually (c : Constants) (W : Windows) :
    ∀ᶠ d : ℕ in atTop, 7 * c.hbar * width (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (7 * c.hbar) (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [late_eventually c W, eventually_ge_atTop (max 4 (2*k))]
    with d hd hlarge
  have hd₄ : 4 ≤ d := (le_max_left _ _).trans hlarge
  have hkd : 2*k ≤ d := (le_max_right _ _).trans hlarge
  have hs := Nat.sqrt_le d
  have hsBound : 2 * Nat.sqrt d ≤ d := by
    by_cases htwo : 2 ≤ Nat.sqrt d
    · exact (Nat.mul_le_mul_right _ htwo).trans hs
    · omega
  have hp : k + Nat.sqrt d ≤ d := by omega
  calc
    _ ≤ (2 : ℝ)^k * (2 : ℝ)^Nat.sqrt d :=
      mul_le_mul hk.le hd.width_le (width_pos _).le (by positivity)
    _ = (2 : ℝ)^(k+Nat.sqrt d) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

/-- Every finite prefix of the installed Einstein colour kills the whole
low free-energy subspace because each gate uses the same low exclusion. -/
theorem einsteinGenerator_low_energy_zero {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (first i m : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hLate : ∀ d ≥ first, Late c W d) (v : x.H.E) :
    generator (dyad x W start cap first (einsteinTable c L hL)) i m
      (x.F.energy.P (Iic 1) v) = 0 := by
  have hFix : boundedEnergy x 1 (x.F.energy.P (Iic 1) v) := by
    change x.F.energy.P (Iic 1) (x.F.energy.P (Iic 1) v) = _
    rw [← mul_apply_eq_comp, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  rw [generator_apply]
  exact Finset.sum_eq_zero fun d _ =>
    dyad_protected x W start cap first (einsteinTable c L hL) hLate
      (Or.inr (Or.inl hFix)) d

end QG.Scalar.Scattering.ParticleCalibration
