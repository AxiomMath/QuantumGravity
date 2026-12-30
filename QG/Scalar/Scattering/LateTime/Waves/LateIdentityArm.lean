import QG.Scalar.Scattering.LateTime.Waves.LateArm
import QG.Scalar.Scattering.LateTime.Waves.LateWaveEnd

/-! Control the actual identity arm opposite a marked correction. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical RadialRegistration
open private lateWaveEnd_energy from QG.Scalar.Scattering.LateTime.Waves.LateWaveEnd
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

private theorem lateIdentityArm_date (c : Constants) {b H : ℕ} (hH : 3*b+1 ≤ H)
    {a σ t : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hbar : c.hbar ≤ a⁻¹)
    (hσ : σ ∈ Ioc (0 : ℝ) (a^H)) (ht : |t| = (σ^H)⁻¹) :
    ((a^b)⁻¹)^3 ≤ |t/c.hbar| := by
  have hσ₁ : σ ≤ 1 := hσ.2.trans (pow_le_one₀ ha.1.le ha.2)
  have hσpow : σ^H ≤ a^(3*b+1) := calc
    _ ≤ σ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hσ.1.le hσ₁ (show 1 ≤ H by omega)
    _ ≤ _ := hσ.2.trans (pow_le_pow_of_le_one ha.1.le ha.2 hH)
  rw [abs_div, abs_of_pos c.quantum, le_div_iff₀ c.quantum, ht]
  calc
    _ ≤ ((a^b)⁻¹)^3 * a⁻¹ := mul_le_mul_of_nonneg_left hbar (by positivity [ha.1])
    _ = (a^(3*b+1))⁻¹ := by
      simp only [← inv_pow]
      rw [← pow_mul, ← pow_succ, Nat.mul_comm b 3]
    _ ≤ _ := (inv_le_inv₀ (pow_pos ha.1 _) (pow_pos hσ.1 _)).mpr hσpow

/-- The actual unmarked energy column has regular phase rows with
size and Lipschitz budgets independent of the opposite arm. -/
theorem late_identity_arm {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {f : Factors x} {w : Field x} {z : Residues p f w}
    {W : RadialDelay.Windows} {start : ℝ} (M : Ends z) (R : RadialProduct.Data p A f)
    (hp : LowerClockPrescription R.low) (h : Calibrated p A f W start)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A)
    (hstep : ∀ L, LateWaveSteps p A R.ϑ R.bands L) {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    LateArmControl M n d false := by
  let N := n+d*(d+2)
  obtain ⟨b, hTrial⟩ := (hstep N).trial R.low hp h.core h.generator hgain hprice hn d
  refine ⟨N, 3*b+1, ?_⟩
  intro H hH P F hP hF δ hδ hl
  obtain ⟨C, hC, hApprox⟩ := hTrial hP hF hδ hl
  obtain ⟨Q, hQ, hSize⟩ := smoothPackets_cartesian_norm_le hP hδ hl hF
  obtain ⟨ρ, hρ, D, hD, hInput⟩ := late_trial_wave p hP
    (fun q hq i => norm_pos_iff.mp (hδ.trans_le (hl q hq i))) hF
  have hMass : 0 < c.mass * R.M.B := R.low.shifts.small.1
  have hOne : 0 < C+1 := add_pos_of_nonneg_of_pos hC one_pos
  refine ⟨C+Q, add_nonneg hC hQ, ?_⟩
  filter_upwards [hApprox, hInput, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    Ioo_mem_nhdsGT (div_pos (lt_min one_pos hMass) hρ),
    Ioo_mem_nhdsGT (inv_pos.mpr c.quantum), Ioo_mem_nhdsGT (inv_pos.mpr hOne)]
    with a hApp hIn ha hEnergy hbar hPrice
  intro u hu j σ t hσ ht
  have ha₀ := ha.1
  have hbar' : c.hbar ≤ a⁻¹ := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (inv_pos.mpr c.quantum) ha₀).mpr hbar.2.le
  have hDate := lateIdentityArm_date c hH ha hbar' hσ ht
  have hCap := (lt_div_iff₀ hρ).mp hEnergy.2
  have hColumn : datedEnergyColumn M none t (rescalePacket a u) =
      datedLower R.low t (p.trial a u) :=
    datedFlight_free M R h hmap t _ (hCap.le.trans (min_le_left _ _))
      (hCap.trans_le (min_le_right _ _)) (lateWaveEnd_energy (hIn u hu n le_rfl))
  have hNorm : ‖p.trial a u‖ ≤ Q :=
    (inject_rescale p a ha₀ (hF.1 u hu).2.1).le.trans
      ((inject_norm_le_normSector p (hF.1 u hu).2.1).trans (hSize u hu))
  have hCinv : C ≤ a⁻¹ := by
    have hle : C+1 ≤ a⁻¹ := by
      simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hOne) ha₀).mpr hPrice.2.le
    exact (le_add_of_nonneg_right zero_le_one).trans hle
  have hJet : C/a^b ≤ (a^H)⁻¹ := by
    calc
      _ ≤ a⁻¹/a^b := div_le_div_of_nonneg_right hCinv (pow_pos ha₀ _).le
      _ = (a^(b+1))⁻¹ := by rw [pow_succ, mul_inv_rev, div_eq_mul_inv]
      _ ≤ _ := (inv_le_inv₀ (pow_pos ha₀ _) (pow_pos ha₀ _)).mpr
        (pow_le_pow_of_le_one ha₀.le ha.2 (by omega))
  obtain ⟨y, hy, hWave⟩ := hApp u hu t hDate
  change ‖datedEnergyColumn M none t (rescalePacket a u)‖ ≤ C+Q ∧
    ∃ y, ‖datedEnergyColumn M none t (rescalePacket a u)-y‖ ≤ (C+Q)*a^d ∧
      LatePhaseWave x N false t (a^H)⁻¹ (a^H)⁻¹ y
  rw [hColumn, datedLower_norm]
  exact ⟨hNorm.trans (le_add_of_nonneg_left hC), y,
    hy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ) (pow_nonneg ha₀.le _)),
    (hWave.phase (div_nonneg hC (pow_nonneg ha₀.le _)) t).mono hJet hJet⟩

end QG.Scalar.Scattering
