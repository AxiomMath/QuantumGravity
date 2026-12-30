import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFullEnergyPrinted
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularEnergyIntegral

/-! The finite calibration subsums have a homogeneous commutator price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay QG.Spectral
open private spinMassDensity spinMassDensity_nonneg spinMassDensity_measurable sectorAnnularBudget
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTableLaboratoryPrice
open private calibrationInstalled_floor_cap calibrationInstalled_radius_le_energy
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPrice

private theorem thirdRing_le_two {j : ℕ} {e : ℤ} (he : e ∈ responseCalibrationThirdRings j) :
    (2 : ℝ)^e ≤ 2 := by
  have he₁ := (Finset.mem_filter.mp he).2.le
  simpa only [zpow_one] using (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr he₁

/-- Recover the cap dependence of the printed bound by choosing the main and
error constants before introducing the gate, schedule and active list. -/
private theorem printedSum_le_freeEnergy (c : Constants) (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Windows) (start : ℝ) (A : Finset ℕ) (m : ℕ) (k : Shell m),
      (∀ d ∈ A, Late c W d) →
      (∑ d ∈ A, responseCalibrationPrintedPrice c W start cap d k) ≤
        C * (freeTotal c.hbar k).1 := by
  let T := responseCalibrationAnchorRings
  obtain ⟨C₁, hC₁, hMain⟩ := responseCalibration_mainStageEnergySum c T (K := 2)
    (D := cap / c.hbar) (by norm_num) (div_nonneg hcap c.quantum.le)
  obtain ⟨C₂, hC₂, hError⟩ := responseCalibration_activeErrorSum
  refine ⟨C₁ / c.hbar + C₂, add_nonneg (div_nonneg hC₁ c.quantum.le) hC₂, ?_⟩
  intro W start A m k hLate
  let active := A.filter fun d => gateValue c W start cap d k ≠ 0
  let stage (d : ℕ) := W.stage ((2 : ℝ)^d)
  let B (d : ℕ) := responseCalibrationRetainedRings (stage d)
  let U (d : ℕ) := responseCalibrationThirdRings (stage d)
  let x (d : ℕ) (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
  let mass (d : ℕ) := ∑ e ∈ B d, calibrationAnnulusWeight e * x d e^2
  let P (d : ℕ) := responseCalibrationPrintedPrice c W start cap d k
  have hlate (d : ℕ) (hd : d ∈ active) : Late c W d :=
    hLate d (Finset.mem_filter.mp hd).1
  have hgate (d : ℕ) (hd : d ∈ active) : gateValue c W start cap d k ≠ 0 :=
    (Finset.mem_filter.mp hd).2
  have hMassPos (d : ℕ) (hd : d ∈ active) : 0 < mass d := by
    have hFloor := (calibrationInstalled_floor_cap (hlate d hd) (hgate d hd)).1
    have hPrice := (responseCalibration_Q₀_countMass_bounds c (ScalarModel.BH.r d) (stage d) m k).2
    rw [responseCalibration_countMass_eq_rings d (stage d) m k] at hPrice
    have hj : 0 < stage d := (by decide : 0 < 3).trans_le (hlate d hd).stage
    have hInv : 0 < ((stage d : ℝ)^128)⁻¹ := inv_pos.mpr (pow_pos (by exact_mod_cast hj) _)
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 2) c.quantum)).mp
      (hInv.trans (hFloor.trans_le hPrice))
  have hSq (d : ℕ) (hd : d ∈ active) (e : ℤ) (he : e ∈ B d) :
      Real.sqrt ((2 : ℝ)^e) * x d e ≤ cap / c.hbar := by
    change e ∈ Finset.Ico (-(responseCalibrationWidth (stage d) : ℤ))
      (responseCalibrationWidth (stage d) : ℤ) at he
    obtain ⟨he₀, he₁⟩ := Finset.mem_Ico.mp he
    exact responseCalibration_cappedAnnulusAmplitude_le c d (stage d) m k hcap (by positivity)
      (responseCalibration_physicalAnnulus_subset_retained he₀ he₁)
      (calibrationInstalled_floor_cap (hlate d hd) (hgate d hd)).2
  have hE : 0 ≤ (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i))
  have h₁ := hMain active B U m k (fun d hd => responseCalibration_anchorRings_subset (hlate d hd).stage)
    (fun _ _ => Finset.filter_subset _ _) (fun _ _ _ he => thirdRing_le_two he) hSq
    (fun d hd => Real.sqrt_pos.2 (hMassPos d hd))
  have h₂ := hError active stage hE (fun d hd => calibrationInstalled_radius_le_energy (hlate d hd) (hgate d hd))
  change (∑ d ∈ A, P d) ≤ _
  have hFilter : (∑ d ∈ A, P d) = ∑ d ∈ active, P d := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hg : gateValue c W start cap d k ≠ 0
    · rw [ite_eq_left hg]
    · simp [P, responseCalibrationPrintedPrice, hg]
  rw [hFilter]
  have hP (d : ℕ) (hd : d ∈ active) : P d = ScalarModel.BH.r d *
      ((1 + (∑ e ∈ B d, (2 : ℝ)^e * calibrationAnnulusWeight e * x d e^2) /
        (Real.sqrt (mass d))^2) * (∑ e ∈ T, x d e)^2 *
        (∑ e ∈ U d, Real.sqrt ((2 : ℝ)^e) * x d e) + Real.exp (-(stage d : ℝ))) := by
    unfold P responseCalibrationPrintedPrice
    dsimp only
    rw [ite_eq_left (hgate d hd), Real.sq_sqrt (hMassPos d hd).le]
    rfl
  rw [Finset.sum_congr rfl hP]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The sum of the original annular prices is paid by the incident
square-root graph norm, uniformly over finite sets of late dyads. -/
theorem responseCalibration_annularBudget_sum_le_rootSq (c : Constants) (cap : ℝ)
    (hcap : 0 ≤ cap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Windows) (start : ℝ) (A : Finset ℕ) (_hLate : ∀ d ∈ A, Late c W d)
      (x : Realized c) (v q : x.H.E), Graph x.F.energy.root v q →
      (∑ d ∈ A, ∑' m, sectorAnnularBudget x W start cap d v m) ≤ C * ‖q‖^2 := by
  obtain ⟨C₀, hC₀, hPrinted⟩ := printedSum_le_freeEnergy c cap hcap
  let J := max 1 (2 * (c.hbar⁻¹)^2)
  have hJ : 0 ≤ J := zero_le_one.trans (le_max_left _ _)
  let C := J * C₀
  refine ⟨C, mul_nonneg hJ hC₀, fun W start A hLate x v q hq => ?_⟩
  let T := responseCalibrationAnchorRings
  let U (d : ℕ) := responseCalibrationThirdRings (W.stage ((2 : ℝ)^d))
  obtain ⟨_, _, hIntegral⟩ := responseCalibration_installedAnnularPrice_integral c W start cap hcap T
    (K := 2) (by norm_num)
  let B (d m : ℕ) (k : Shell m) := responseCalibrationInstalledAnnularPrice c W start cap T (U d) d k
  let ρ := spinMassDensity x v
  let b := fun d => sectorAnnularBudget x W start cap d v
  let E (m : ℕ) (k : Shell m) := (freeTotal c.hbar k).1
  have hMoment := responseCalibration_firstMoment_of_rootGraph x hq
  have hSector (S : Finset ℕ) (hS : ∀ d ∈ S, Late c W d) (m : ℕ) :
      Integrable (fun k => (∑ d ∈ S, B d m k) * ρ m k) volume ∧
        (∫ k, (∑ d ∈ S, B d m k) * ρ m k) ≤ C * ∫ k, E m k * ρ m k := by
    have hm := spinMassDensity_measurable x v m
    let σ (k : Shell m) := max 0 (hm.mk (ρ m) k)
    have hσ : Measurable σ := measurable_const.max hm.measurable_mk
    have hσ₀ (k : Shell m) : 0 ≤ σ k := le_max_left _ _
    have hρ : ρ m =ᵐ[volume] σ := hm.ae_eq_mk.mono fun k hk => by
      unfold σ
      rw [← hk, max_eq_right (spinMassDensity_nonneg x v m k)]
    have hE : (fun k => E m k * ρ m k) =ᵐ[volume] fun k => E m k * σ k :=
      hρ.mono fun k hk => congrArg (E m k * ·) hk
    have hB : (fun k => (∑ d ∈ S, B d m k) * ρ m k) =ᵐ[volume]
        fun k => (∑ d ∈ S, B d m k) * σ k := hρ.mono fun k hk =>
      congrArg ((∑ d ∈ S, B d m k) * ·) hk
    have h := hIntegral S U m volume σ hσ hσ₀ ((hMoment.1 m).congr hE) hS
      (fun d hd _ _ => responseCalibration_anchorRings_subset (hS d hd).stage)
      (fun _ _ _ _ => Finset.filter_subset _ _)
      (fun _ _ _ he => thirdRing_le_two he)
    have hInt := h.1.congr hB.symm
    refine ⟨hInt, ?_⟩
    rw [← integral_const_mul]
    refine integral_mono hInt ((hMoment.1 m).const_mul C) (fun k => ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (spinMassDensity_nonneg x v m k)
    calc
      (∑ d ∈ S, B d m k) ≤ ∑ d ∈ S, J * responseCalibrationPrintedPrice c W start cap d k :=
        Finset.sum_le_sum fun d hd =>
          responseCalibration_installedAnnularPrice_le_printed c W start cap T (U d) d (hS d hd) k
      _ ≤ C * E m k := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hPrinted W start S m k hS) hJ
  have h₀ (d m : ℕ) : 0 ≤ b d m := integral_nonneg fun k =>
    mul_nonneg (responseCalibration_installedAnnularPrice_nonnegative c W start cap T (U d) d k)
      (spinMassDensity_nonneg x v m k)
  have hSummable (d : ℕ) (hd : d ∈ A) : Summable (b d) := by
    refine Summable.of_nonneg_of_le (h₀ d) (fun m => ?_) (hMoment.2.summable.mul_left C)
    change (∫ k, B d m k * ρ m k) ≤ C * ∫ k, E m k * ρ m k
    simpa only [Finset.sum_singleton] using (hSector {d}
      (fun e he => Finset.mem_singleton.mp he ▸ hLate d hd) m).2
  have hI (d : ℕ) (hd : d ∈ A) (m : ℕ) : Integrable (fun k => B d m k * ρ m k) volume := by
    simpa only [Finset.sum_singleton] using (hSector {d}
      (fun e he => Finset.mem_singleton.mp he ▸ hLate d hd) m).1
  change (∑ d ∈ A, ∑' m, b d m) ≤ C * ‖q‖^2
  rw [← Summable.tsum_finsetSum hSummable]
  refine ((summable_sum (s := A) hSummable).tsum_le_tsum (fun m => ?_)
    (hMoment.2.summable.mul_left C)).trans_eq (hMoment.2.mul_left C).tsum_eq
  have hs := (hSector A hLate m).2
  simp_rw [Finset.sum_mul] at hs
  rw [integral_finsetSum A (fun d hd => hI d hd m)] at hs
  exact hs

/-- The one-colour finite subsum bound holds in fact for every finite
set of selected dyads. The start cutoff of the literal `dyad` removes
the earlier entries before it is compared with the installed table. -/
theorem einsteinTable_finiteSubsum_commutator_homogeneous (c : Constants) :
    ∃ C : ℝ → ℝ, (∀ cap, 0 ≤ cap → 0 ≤ C cap) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ j, 0 < L j),
        ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
          ∀ (cap : ℝ), 0 ≤ cap → ∀ (x : Realized c) (W : Windows) (start : ℝ)
            (first : ℕ) (A : Finset ℕ),
            (∀ d ∈ A, first ≤ d → Late c W d ∧ r₀ (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d) →
            ∀ (v z : x.H.E), Graph x.F.energy.operator v z →
            let T := ∑ d ∈ A, dyad x W start cap first (einsteinTable c L hL) d
            ‖⟪z,T v⟫_ℂ - ⟪v,T z⟫_ℂ‖ ≤ C cap * (⟪v,z⟫_ℂ).re := by
  obtain ⟨K, hK, hTable⟩ := einsteinTable_commutator_fullEnergy_laboratory_le c
  choose C hC hBudget using (fun cap =>
    responseCalibration_annularBudget_sum_le_rootSq c (max 0 cap) (le_max_left _ _))
  refine ⟨fun cap => 2 * K * C cap, fun cap _ =>
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hK)) (hC cap), fun L hL => ?_⟩
  choose r₀ hr₀ hRow using fun j => hTable j L hL
  refine ⟨r₀, hr₀, fun cap hcap x W start first A hSchedule v z hz => ?_⟩
  have hUse := hBudget cap
  rw [max_eq_right hcap] at hUse
  let A' := A.filter (first ≤ ·)
  let S (d : ℕ) := atScale x W start cap d (einsteinTable c L hL (W.stage ((2 : ℝ)^d)))
  let T := ∑ d ∈ A, dyad x W start cap first (einsteinTable c L hL) d
  intro K'
  change ‖⟪z,T v⟫_ℂ - ⟪v,T z⟫_ℂ‖ ≤ _
  have hT : T = ∑ d ∈ A', S d := by rw [Finset.sum_filter]; rfl
  have hs (d : ℕ) (hd : d ∈ A') : Late c W d ∧ r₀ (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d := by
    obtain ⟨hdA, hd₀⟩ := Finset.mem_filter.mp hd
    exact hSchedule d hdA hd₀
  have hA := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, hq⟩ := graphExists.mp (operatorToRoot hA hz.choose)
  have hEnergy : ‖q‖^2 = (⟪v,z⟫_ℂ).re := (rootMoment hA hq).trans (operatorPair hz).symm
  let b (d : ℕ) := ∑' m, sectorAnnularBudget x W start cap d v m
  have hSingle (d : ℕ) (hd : d ∈ A') : ‖⟪z,S d v⟫_ℂ - ⟪v,S d z⟫_ℂ‖ ≤ (2*K) * b d := by
    have h := hRow (W.stage ((2 : ℝ)^d)) d (hs d hd).2 x W start cap hcap (hs d hd).1 rfl
      v v z z hz hz
    exact h.trans_eq (show K * (b d + b d) = (2*K)*b d by ring)
  rw [hT]
  simp only [sum_apply, inner_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ A', ‖⟪z,S d v⟫_ℂ - ⟪v,S d z⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ A', (2*K) * b d := Finset.sum_le_sum hSingle
    _ = (2*K) * ∑ d ∈ A', b d := (Finset.mul_sum ..).symm
    _ ≤ (2*K) * (C cap * ‖q‖^2) := mul_le_mul_of_nonneg_left
      (hUse W start A' (fun d hd => (hs d hd).1) x v q hq) (by positivity)
    _ = _ := by rw [hEnergy]; ring

/-- The same estimate with the homogeneous norm of the actual free root. -/
theorem einsteinTable_finiteSubsum_commutator_rootSq (c : Constants) :
    ∃ C : ℝ → ℝ, (∀ cap, 0 ≤ cap → 0 ≤ C cap) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ j, 0 < L j),
        ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
          ∀ (cap : ℝ), 0 ≤ cap → ∀ (x : Realized c) (W : Windows) (start : ℝ)
            (first : ℕ) (A : Finset ℕ),
            (∀ d ∈ A, first ≤ d → Late c W d ∧ r₀ (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d) →
            ∀ (v z q : x.H.E), Graph x.F.energy.operator v z → Graph x.F.energy.root v q →
            let T := ∑ d ∈ A, dyad x W start cap first (einsteinTable c L hL) d
            ‖⟪z,T v⟫_ℂ - ⟪v,T z⟫_ℂ‖ ≤ C cap * ‖q‖^2 := by
  obtain ⟨C, hC, h⟩ := einsteinTable_finiteSubsum_commutator_homogeneous c
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨r₀, hr₀, hComm⟩ := h L hL
  refine ⟨r₀, hr₀, fun cap hcap x W start first A hSchedule v z q hz hq => ?_⟩
  have hEnergy := (rootMoment (freeOrbit x.F c.quantum).positive hq).trans (operatorPair hz).symm
  exact (hComm cap hcap x W start first A hSchedule v z hz).trans_eq
    (congrArg (C cap * ·) hEnergy.symm)

end QG.Scalar.Scattering.ParticleCalibration
