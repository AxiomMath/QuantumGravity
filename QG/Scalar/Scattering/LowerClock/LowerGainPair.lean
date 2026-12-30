import QG.Scalar.Scattering.LowerClock.LowerClockPairLiftBound
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

/-! Almost quadratic small-energy gain for the gated lower pair bands. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical ActiveBands LogMass

open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
open private norm_pairBand_le from QG.Scalar.Scattering.LowerClock.LowerClockPairBandRows
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private lowerClock_pairJoint_bound from QG.Scalar.Scattering.LowerClock.LowerClockPairLiftBound
open private shellEnergySet from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

private theorem lowerGain_pair_log_absorb {α t : ℝ} (hα : 0 < α)
    (ht : t ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
    t^α * (1 + Real.log (2/t))^n ≤
      (2 : ℝ)^α * (Real.exp α * n.factorial / α^n) := by
  have hz : 0 < t/2 := div_pos ht.1 two_pos
  have hz₁ : t/2 ≤ 1 := by linarith [ht.2]
  have h := rpow_log_mass_le (U := 1) hα hz hz₁ le_rfl n
  have he : 1 / (t/2) = 2/t := by field_simp [ht.1.ne']
  rw [he, Real.one_rpow, Real.log_one, abs_zero, add_zero, one_pow, mul_one, mul_one] at h
  have hp : (2 : ℝ)^α * (t/2)^α = t^α := by
    rw [← Real.mul_rpow (by norm_num) hz.le, show 2*(t/2) = t by ring]
  calc
    _ = (2 : ℝ)^α * ((t/2)^α * (1 + Real.log (2/t))^n) := by rw [← mul_assoc, hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num) _)

private theorem lowerGain_pairBands_fibre_rows (d : Data) (A : CollisionData) (c : Constants)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)), ∃ C ≥ (0 : ℝ),
      ∀ (k : ℕ) (P : Four), P ∈ futureCone →
        let t := c.G * invariantMass P ^ 2 / c.hbar
        t ≤ e → ∀ (a : Angle) (i j : Spins 2),
          let M := block d A c (2*k+1) 2 2
          let S := ENNReal.ofReal (C * t^(1-ρ/2) / ((k : ℝ) + 1)^2)
          (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ S ∧
          (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ S := by
  obtain ⟨C₀, hC₀, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨e, he, N, hN, hns⟩ := pairKernel_nonscalar_schur_small A c hC₀
  obtain ⟨T, hT, hsc⟩ := scalar_pairKernel_fibre_rows_small A c
  obtain ⟨F, -, hindex⟩ := lowerClock_pair_band_index d A c
  let E := min e (min 1 (A.edge / 2))
  let W := max T N
  let L : ℝ := (2 : ℝ)^(ρ/2) * (Real.exp (ρ/2) * (Nat.factorial 10 : ℝ) / (ρ/2)^10)
  let C := W * F^2 * L
  have hW : 0 ≤ W := hT.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp only [C, L]; positivity
  refine ⟨E, ⟨lt_min he.1 (lt_min one_pos (half_pos A.small.2.1)), min_le_right _ _⟩,
    C, hC, ?_⟩
  intro k P hP t ht a i j M S
  let J := 1 + Real.log (2 / t)
  have ht₀ : 0 < t := by dsimp only [t]; positivity [c.gravity, c.quantum, invariantMass_pos_of_future P hP]
  have ht' : t ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)) := ⟨ht₀, ht.trans (min_le_right _ _)⟩
  have ht₁ : t ≤ 1 := ht'.2.trans (min_le_left _ _)
  by_cases hk : (k : ℝ) + 1 ≤ F * J^2
  · let ℓ := t * J^6
    have hℓ : 0 ≤ ℓ := by dsimp only [ℓ]; positivity
    have hbase :
        (∫⁻ b, ‖pairKernel A c true (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo)
            ≤ ENNReal.ofReal (W * ℓ) ∧
        (∫⁻ b, ‖pairKernel A c true (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo)
            ≤ ENNReal.ofReal (W * ℓ) := by
      by_cases hall : allScalar i ∧ allScalar j
      · have h := hsc P hP ht' true i j hall.1 hall.2 a
        have hle : ENNReal.ofReal (T * t * J^6) ≤ ENNReal.ofReal (W * ℓ) := by
          rw [mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ)
        exact ⟨h.1.trans hle, h.2.trans hle⟩
      · have h := hns P hP (htree P hP) (ht.trans (min_le_left _ _)) true i j hall a
        have hle : ENNReal.ofReal (N * ℓ) ≤ ENNReal.ofReal (W * ℓ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right T N) hℓ)
        exact ⟨h.1.trans hle, h.2.trans hle⟩
    have hs : ENNReal.ofReal (W * ℓ) ≤ S := by
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (by positivity : 0 < ((k : ℝ) + 1)^2)).2
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) hk 2
      have hpow : t^(1-ρ/2) * t^(ρ/2) = t := by
        rw [← Real.rpow_add ht₀, sub_add_cancel, Real.rpow_one]
      calc
        W * ℓ * ((k : ℝ) + 1)^2 ≤ W * ℓ * (F * J^2)^2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hW hℓ)
        _ = W * F^2 * t^(1-ρ/2) * (t^(ρ/2) * J^10) := by
          dsimp only [ℓ]
          nth_rw 1 [← hpow]
          ring
        _ ≤ W * F^2 * t^(1-ρ/2) * L :=
          mul_le_mul_of_nonneg_left (lowerGain_pair_log_absorb (half_pos hρ) ⟨ht₀, ht₁⟩ 10)
            (by positivity)
        _ = C * t^(1-ρ/2) := by dsimp only [C]; ring
    exact ⟨((lintegral_mono fun b => norm_pairBand_le d A c k _ _ i j).trans hbase.1).trans hs,
      ((lintegral_mono fun b => norm_pairBand_le d A c k _ _ i j).trans hbase.2).trans hs⟩
  · have hz (a b : Angle) : M (boostedRestPair P a) (boostedRestPair P b) i j = 0 :=
      not_ne_iff.mp fun hn => hk (hindex k P hP a b i j ht' hn)
    simp only [hz, enorm_zero, lintegral_zero, zero_le, and_self]

private theorem lowerGain_pairBands_weightedMarginals (d : Data) (A : CollisionData)
    {c : Constants} {x : Realized c} (p : Packets x) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ D ∈ Ioc 0 E, ∀ (k : ℕ) (i j : Spins 2),
      let R := pairSchurCartesianBound c (C * D^(2-ρ) / ((k : ℝ) + 1)^2)
      ShellWeightedMarginalAt p (block d A c (2*k+1) 2 2) D i j R R := by
  obtain ⟨e, he, C, hC, hrows⟩ := lowerGain_pairBands_fibre_rows d A c hρ
  let B := Real.sqrt (c.G / c.hbar)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos c.gravity c.quantum)
  let E := Real.sqrt e / B
  have hBpow : 0 ≤ B^(2-ρ) := Real.rpow_nonneg hB.le _
  refine ⟨E, div_pos (Real.sqrt_pos.mpr he.1) hB, C * B^(2-ρ), mul_nonneg hC hBpow, ?_⟩
  intro D hD k i j
  apply pairWeightedMarginalAt_of_fibreSchur p _ i j
    (div_nonneg (mul_nonneg (mul_nonneg hC hBpow) (Real.rpow_nonneg hD.1.le _)) (sq_nonneg _))
    (measurable_lowerClock_block d A c (2*k+1) 2 2 le_rfl le_rfl i j)
  intro P hP hPD a
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
  have ht : t = (B * invariantMass P)^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.gravity.le c.quantum.le)]
    dsimp only [t]
    ring
  have hED : B * D ≤ Real.sqrt e := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).1 hD.2
  have htm : B * invariantMass P ≤ B * D :=
    mul_le_mul_of_nonneg_left ((invariantMass_le_lab_energy hP).trans hPD) hB.le
  have hte : t ≤ e := by
    rw [ht, ← Real.sq_sqrt he.1.le]
    exact pow_le_pow_left₀ (by positivity) (htm.trans hED) 2
  have hpow : t^(1-ρ/2) = (B * invariantMass P)^(2-ρ) := by
    calc
      _ = ((B * invariantMass P)^(2 : ℝ))^(1-ρ/2) := by rw [ht, Real.rpow_ofNat]
      _ = _ := by
        rw [← Real.rpow_mul (mul_nonneg hB.le hm.le), show 2 * (1-ρ/2) = 2-ρ by ring]
  have hs : C * t^(1-ρ/2) / ((k : ℝ) + 1)^2 ≤
      C * B^(2-ρ) * D^(2-ρ) / ((k : ℝ) + 1)^2 := by
    rw [hpow, mul_assoc C, ← Real.mul_rpow hB.le hD.1.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hB.le hm.le) htm (by linarith)) hC)
      (sq_nonneg _)
  have h := hrows k P hP hte a i j
  exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal hs), h.2.trans (ENNReal.ofReal_le_ofReal hs)⟩

variable {c : Constants} {x : Realized c}

/-- The exact gated lower pair lift retains any power below two of the
active energy cap, with the same summable angular-band price. -/
theorem lowerGain_pairLift_gated_bound (p : Packets x) (d : Data) (A : CollisionData) (ϑ : Cutoff)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ (k n N : ℕ) (u v : x.H.E),
      let j := 2*k+1
      let w := some (width d j)
      let K := block d A c j 2 2
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      ‖RadialForms.lifted x (RadialForms.active p ϑ w K) n U V‖ ≤
        C * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ) *
          ((gateActiveCap c B n)^(2-ρ) / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ := by
  obtain ⟨E, hE, C, hC, hrow⟩ := lowerGain_pairBands_weightedMarginals d A p hρ hρ₁
  let Q := (Fintype.card (Spins 2) : ℝ)^2 * pairSchurCartesianBound c 1 * C *
    occupationRadialBound ϑ / 2
  refine ⟨E, hE, Q, by
    dsimp only [Q]
    positivity [pairSchurCartesianBound_nonneg c zero_le_one, occupationRadialBound_nonneg ϑ], ?_⟩
  intro B hB k n N u v j w K U V
  let D := gateActiveCap c B n
  have hD : D ∈ Ioc 0 E := ⟨gateActiveCap_pos hB.1 n, (gateActiveCap_le n).trans hB.2⟩
  have hw : WidthValid w := width_bounds d j
  let R := pairSchurCartesianBound c (C * D^(2-ρ) / ((k : ℝ) + 1)^2)
  have hR : 0 ≤ R := pairSchurCartesianBound_nonneg c (by positivity [hD.1])
  have hK (i l) : ShellWeightedMarginalAt p K D i l R R := hrow D hD k i l
  have hm (i l : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i l) :=
    measurable_lowerClock_block d A c j 2 2 le_rfl le_rfl i l
  let ν := (volume : Measure (Shell n))
  let μ := p.measure 2 2
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let : SigmaFinite μ := conservation_sigmaFinite hμ
  obtain ⟨hl, hr⟩ := ae_shell_projections hμ (local_marginals hμ)
  let hnu := (MeasurePreserving.id ν).quasiMeasurePreserving
  let hl₁ := QuasiMeasurePreserving.prodMap hnu hl
  let hr₁ := QuasiMeasurePreserving.prodMap hnu hr
  let hl₂ := QuasiMeasurePreserving.prodMap hnu ((Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hl)
  let hr₂ := QuasiMeasurePreserving.prodMap hnu ((Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hr)
  have hraw (y : x.H.E) (b : Spins n) (i : Spins 2) :
      MemLp (fun z : Shell n × Shell 2 => cartesian c (spectator x y z.1 b) z.2 i) 2 (ν.prod volume) :=
    (wave_append_cartesian_memLp y (Fin.append i b)).ae_eq
      ((cartesian_spectator_eq y b).mono fun z hz => (congrFun hz i).symm)
  let L₁ := occupationRadialBound ϑ * ‖U‖
  let L₂ := occupationRadialBound ϑ * ‖V‖
  let F := (Fintype.card (Spins 2) : ℝ)^2 * (Real.sqrt R * Real.sqrt R * (‖U‖ * L₂))
  have hL₁ : 0 ≤ L₁ := mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _)
  have hcut : ∀ᵐ z : Shell n × (Shell 2 × Shell 2) ∂ν.prod μ,
      z.2 ∉ shellEnergySet 2 2 D → D < (total z.2.1).1 ∧ D < (total z.2.2).1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1] with z hz h
    have ht := congrArg Prod.fst hz.2.2
    have he : ¬ (total z.2.1).1 ≤ D := fun h' => h ⟨h', ht ▸ h'⟩
    exact ⟨lt_of_not_ge he, ht ▸ lt_of_not_ge he⟩
  have h := lowerClock_norm_lifted_of_joint_bounds p (r := 2) (s := 2) (n := n)
    (by decide) (by decide) ϑ w K U V F (fun b => by
      constructor
      · unfold F
        rw [pow_two]
        refine lowerClock_pairJoint_bound p K hR hR (norm_nonneg _) hm hK
          (fun k => spectator x U k b) (fun k => transform ϑ w (spectator x V k b))
          (hraw U b) (memLp_spectator_radial_cartesian ϑ hw 0 n V b)
          (lowerClock_rawSpectator_sqrtIntegral_le U b)
          (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw 0 n V b) ?_
        intro i l
        filter_upwards [hl₂.ae (cartesian_spectator_eq (r := 2) U b), hcut,
          hl₁.ae (cut_append_activeEnergy_support (by decide : 2 ≤ 2) B N u (Fin.append i b))] with z he hz hs hD
        exact Or.inl ((congrFun he i).trans (hs (hz hD).1))
      · have he : F = (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 2) *
            (Real.sqrt R * Real.sqrt R * (L₁ * ‖V‖)) := by dsimp only [F, L₁, L₂]; ring
        rw [he]
        refine lowerClock_pairJoint_bound p K hR hR hL₁ hm hK
          (fun k => transform ϑ w (spectator x U k b)) (fun k => spectator x V k b)
          (memLp_spectator_radial_cartesian ϑ hw 0 n U b) (hraw V b)
          (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw 0 n U b)
          (lowerClock_rawSpectator_sqrtIntegral_le V b) ?_
        intro i l
        filter_upwards [hr₂.ae (cartesian_spectator_eq (r := 2) V b), hcut,
          hr₁.ae (cut_append_activeEnergy_support (by decide : 2 ≤ 2) B N v (Fin.append l b))] with z he hz hs hD
        exact Or.inr ((congrFun he l).trans (hs (hz hD).2)))
  refine h.trans_eq ?_
  dsimp only [F, L₂, Q]
  rw [Real.mul_self_sqrt hR]
  dsimp only [R]
  rw [pairSchurCartesianBound_mul]
  ring

end QG.Scalar.Scattering
