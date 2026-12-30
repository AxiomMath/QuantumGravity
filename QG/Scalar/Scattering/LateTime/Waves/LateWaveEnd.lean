import QG.Scalar.Scattering.LateTime.Waves.LateWavePrefix
import QG.Scalar.Scattering.LateTime.Waves.LateTrialWave
import QG.Scalar.Scattering.LateTime.Waves.LatePrefixComparison
import QG.Scalar.Scattering.LateTime.Waves.LateWaveTaylor

/-! Approximate the physical lower product on a single compact trial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical LogMass
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

private theorem lateWaveEnd_energy {c : Constants} {x : Realized c} {N : ℕ}
    {E D : ℝ} {v : x.H.E} (h : LateWave x N E 0 D v) : boundedEnergy x E v := by
  apply (boundedEnergy_iff E v).mpr
  intro j
  by_cases hj : j ≤ N
  · obtain ⟨V, hV, hJet⟩ := h.2 j hj
    filter_upwards [hV] with q hq hOver
    rw [hq]
    exact by_contra fun hn => hOver.not_ge (hJet.support q hn).2.1
  · exact ((finiteCount_iff N v).mp h.1 j (lt_of_not_ge hj)).mono fun _ hv _ => hv

/-- The unmarked physical lower product of a compact trial has a regular
wave approximation at every sufficiently late signed date. -/
theorem LateWaveSteps.trial {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A)
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (h : LateWaveSteps p A ϑ d (n+k*(k+2))) :
    ∃ b : ℕ, ∀ {P : Set (Shell n)} {F : Set (Sector n)},
      IsCompact P → SmoothPackets c F P → ∀ {δ : ℝ}, 0 < δ →
      (∀ q ∈ P, ∀ i, δ ≤ ‖q i‖) →
      ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ t : ℝ,
        ((a^b)⁻¹)^3 ≤ |t/c.hbar| →
        LateWaveApprox x (n+k*(k+2)) 1 (C*a^k) (C/a^b) (datedLower L t (p.trial a u)) := by
  let N := n+k*(k+2)
  obtain ⟨q, J, hJ, hLocal⟩ := h
  obtain ⟨W, hW, hStep⟩ := LateTable.wave_step x N q hJ
  obtain ⟨β, K, hK, hWave⟩ := LateTable.wave_taylor x N n k (2*n+1) (8+4*q) le_rfl hW
  let b := k+β+113
  refine ⟨b, ?_⟩
  intro P F hP hF δ hδ hl
  obtain ⟨ρ, hρ, D, hD, hTrial⟩ := late_trial_wave p hP
    (fun y hy i => norm_pos_iff.mp (hδ.trans_le (hl y hy i))) hF
  obtain ⟨M, hM, hNorm⟩ := smoothPackets_cartesian_norm_le hP hδ hl hF
  obtain ⟨S, hS, hShift⟩ := late_shift_escape L hp hn hP hδ hl hF
  obtain ⟨V, hV, hInsert⟩ := late_insert_taylor L hp core g hgain hprice n k
  obtain ⟨B₀, hB₀, hGate⟩ :=
    exists_lowerClockGatedOperator p A ϑ d core.ratio_eq core.mark_radius hp.rows
  obtain ⟨A₀, hA₀, l, hTable⟩ := late_table p A ϑ d core.ratio_eq core.mark_radius hp.rows N
  let price (e : ℝ) := A₀ * (1+|Real.log e|)^l
  have hPrice : ∀ᶠ e in 𝓝[>] (0 : ℝ), price e * e ≤ 1 := by
    have hlim : Tendsto (fun e : ℝ => A₀ * (e * (1+|Real.log e|)^l)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (subleading_log_price l).const_mul A₀
    filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one)] with e he
    dsimp only [price]
    rw [mul_right_comm A₀, mul_assoc]
    exact le_of_lt he
  have hData : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ T : LateTable p A ϑ d N e (price e),
      T.Small ∧ T.WaveStep (8+4*q) W := by
    filter_upwards [hTable, LateTable.eventually_small p A ϑ d N hA₀ l, hLocal, hPrice]
      with e hTab hSmall hTrim hPr
    obtain ⟨T⟩ := hTab
    exact ⟨T, hSmall T, hStep (hSmall T) (hTrim _ hPr T)⟩
  let γ := 2 * (Real.exp 1)^k * ρ
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let C₁ := V * ρ^k * M
  let C := S + C₁ + K*D
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [hTrial, hShift, eventually_nhdsGT_zero_mul_left hρ hInsert,
    eventually_nhdsGT_zero_mul_left hγ hData, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    Ioo_mem_nhdsGT (div_pos (lt_min one_pos hB₀) hγ)]
    with a hTr hSh hIns hDat ha hSmall
  rw [mul_comm ρ a] at hIns
  rw [mul_comm γ a] at hDat
  obtain ⟨T, hs, hj⟩ := hDat
  have ha₀ := ha.1
  have hGateCap := (lt_div_iff₀ hγ).mp hSmall.2
  obtain ⟨G⟩ := hGate (a*γ) ⟨mul_pos ha₀ hγ, (hGateCap.trans_le (min_le_right _ _)).le⟩
  have hGateMargin : (Real.exp 1)^k * (a*ρ) < a*γ := by
    calc
      _ < 2 * ((Real.exp 1)^k * (a*ρ)) := by linarith only [show 0 < (Real.exp 1)^k * (a*ρ) by positivity]
      _ = _ := by unfold γ; ring
  have hEgate : a*ρ < a*γ := (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (Real.one_le_exp (by norm_num)))).trans_lt hGateMargin
  have hEone : a*ρ ≤ 1 := (hEgate.trans (hGateCap.trans_le (min_le_left _ _))).le
  have hInv (j : ℕ) (hj : j ≤ b) : (a^j)⁻¹ ≤ (a^b)⁻¹ :=
    (inv_le_inv₀ (pow_pos ha₀ _) (pow_pos ha₀ _)).mpr
      (pow_le_pow_of_le_one ha₀.le ha.2 hj)
  intro u hu t ht
  let U := p.trial a u
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, zero_div, abs_zero] at ht
    exact (not_le_of_gt (by positivity : 0 < ((a^b)⁻¹)^3)) ht
  have hTayDate : ((a^(k+β))⁻¹)^3 ≤ |t/c.hbar| :=
    (pow_le_pow_left₀ (by positivity) (hInv (k+β) (by dsimp only [b]; omega)) _).trans ht
  have hShiftDate : (a^(k+113))⁻¹ ≤ |t/c.hbar| := by
    have hOne : 1 ≤ (a^b)⁻¹ :=
      (one_le_inv₀ (pow_pos ha₀ _)).mpr (pow_le_one₀ ha₀.le ha.2)
    exact (hInv (k+113) (by dsimp only [b]; omega)).trans
      ((le_self_pow₀ hOne (by decide : 3 ≠ 0)).trans ht)
  have hShiftErr : ‖datedLower L t U - lateInsert L t U‖ ≤ S*a^k := by
    refine (hSh u hu t ht₀).trans ?_
    calc
      _ ≤ S / (a^113 * (a^(k+113))⁻¹) :=
        div_le_div_of_nonneg_left hS (by positivity)
          (mul_le_mul_of_nonneg_left hShiftDate (by positivity))
      _ = _ := by
        rw [pow_add]
        field_simp
  have hInput := hTr u hu n le_rfl
  have hSize : ‖U‖ ≤ M :=
    (inject_rescale p a ha₀ (hF.1 u hu).2.1).le.trans
      ((inject_norm_le_normSector p (hF.1 u hu).2.1).trans (hNorm u hu))
  have hInsertErr : ‖lateInsert L t U - lateTaylor G n k t U‖ ≤ C₁*a^k := by
    refine (hIns hGateMargin G U (lateWaveEnd_energy hInput) hInput.1 t).trans ?_
    calc
      _ ≤ V * (a*ρ)^k * M := mul_le_mul_of_nonneg_left hSize (by positivity)
      _ = _ := by unfold C₁; rw [mul_pow]; ring
  obtain ⟨v, hv, hReg⟩ := hWave hs hj (mul_pos ha₀ hρ) hEgate ha hD
    (hTr u hu N (Nat.le_add_right _ _)) G t hTayDate
  refine ⟨v, ?_, hReg.mono hEone le_rfl ?_⟩
  · calc
      _ ≤ ‖datedLower L t U - lateInsert L t U‖ +
          (‖lateInsert L t U - lateTaylor G n k t U‖ + ‖lateTaylor G n k t U - v‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (lateInsert L t U) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (lateTaylor G n k t U) _))
      _ ≤ S*a^k + (C₁*a^k + K*D*a^k) := add_le_add hShiftErr (add_le_add hInsertErr hv)
      _ = _ := by unfold C; ring
  · exact div_le_div₀ (by positivity) (le_add_of_nonneg_left (by positivity))
      (pow_pos ha₀ _) (pow_le_pow_of_le_one ha₀.le ha.2 (by dsimp only [b]; omega))

end QG.Scalar.Scattering
