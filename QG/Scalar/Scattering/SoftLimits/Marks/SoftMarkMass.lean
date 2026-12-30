import QG.Scalar.Scattering.LowerClock.LowerGainPair

/-! Lower pair bands with separate laboratory energy and active invariant mass caps. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical ActiveBands LogMass

open private lowerGain_pairBands_fibre_rows from QG.Scalar.Scattering.LowerClock.LowerGainPair
open private lowerClock_pairJoint_bound from QG.Scalar.Scattering.LowerClock.LowerClockPairLiftBound
open private shellEnergySet from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

variable {c : Constants} {x : Realized c}

private def softMarkMass_kernel (d : Data) (A : CollisionData) (c : Constants) (b : ℝ)
    (k : ℕ) : KernelRS 2 2 :=
  fun q l i t => if invariantMass (total q) ≤ b^8 then block d A c (2*k+1) 2 2 q l i t else 0

private theorem softMarkMass_measurable (d : Data) (A : CollisionData) (c : Constants)
    (b : ℝ) (k : ℕ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => softMarkMass_kernel d A c b k z.1 z.2 i j) := by
  have hm : Measurable (fun z : Shell 2 × Shell 2 => invariantMass (total z.1)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  exact (measurable_lowerClock_block d A c (2*k+1) 2 2 le_rfl le_rfl i j).ite
    (measurableSet_le hm measurable_const) measurable_const

private theorem softMarkMass_marginals (p : Packets x) (d : Data) (A : CollisionData) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ (k : ℕ) (i j : Spins 2),
        let R := pairSchurCartesianBound c (C*b^12/((k : ℝ)+1)^2)
        ShellWeightedMarginalAt p (softMarkMass_kernel d A c b k) (b^5) i j R R := by
  obtain ⟨e, he, C, hC, hrows⟩ :=
    lowerGain_pairBands_fibre_rows d A c (ρ := 1/2) (by norm_num)
  let B := Real.sqrt (c.G / c.hbar)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos c.gravity c.quantum)
  have hB' : 0 ≤ B^(3/2 : ℝ) := Real.rpow_nonneg hB.le _
  refine ⟨Real.sqrt e / B, div_pos (Real.sqrt_pos.mpr he.1) hB, C * B^(3/2 : ℝ),
    mul_nonneg hC hB', ?_⟩
  intro b hb hb₁ hbη k i j
  have hS : 0 ≤ (C * B^(3/2 : ℝ))*b^12/((k : ℝ)+1)^2 := by positivity
  apply pairWeightedMarginalAt_of_fibreSchur p _ i j hS (softMarkMass_measurable d A c b k i j)
  intro P hP _ a
  by_cases hM : invariantMass P ≤ b^8
  · let m := invariantMass P
    let t := c.G * m^2 / c.hbar
    have hm : 0 < m := invariantMass_pos_of_future P hP
    have ht : t = (B * m)^2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg c.gravity.le c.quantum.le)]
      dsimp only [t]
      ring
    have hb85 : b^8 ≤ b^5 := pow_le_pow_of_le_one hb.le hb₁ (by decide)
    have hbm : B * m ≤ Real.sqrt e := by
      rw [mul_comm B m]
      apply (le_div_iff₀ hB).mp
      exact (show m ≤ b^8 from hM).trans (hb85.trans hbη)
    have hte : t ≤ e := by
      rw [ht, ← Real.sq_sqrt he.1.le]
      exact pow_le_pow_left₀ (mul_nonneg hB.le hm.le) hbm _
    have hpow : t^(1-(1/2)/2 : ℝ) = (B * m)^(3/2 : ℝ) := by
      rw [ht, ← Real.rpow_ofNat, ← Real.rpow_mul (mul_nonneg hB.le hm.le)]
      congr 1
      norm_num
    have hbpow : (b^8)^(3/2 : ℝ) = b^12 := by
      rw [← Real.rpow_natCast b 8, ← Real.rpow_mul hb.le,
        show (8 : ℕ) * (3/2 : ℝ) = 12 by norm_num, Real.rpow_ofNat]
    have hprice : t^(1-(1/2)/2 : ℝ) ≤ B^(3/2 : ℝ) * b^12 := by
      rw [hpow, ← hbpow, ← Real.mul_rpow hB.le (pow_nonneg hb.le _)]
      exact Real.rpow_le_rpow (mul_nonneg hB.le hm.le)
        (mul_le_mul_of_nonneg_left hM hB.le) (by norm_num)
    have hle := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprice hC) (sq_nonneg ((k : ℝ)+1)))
    rw [← mul_assoc C] at hle
    have h := hrows k P hP hte a i j
    simpa only [softMarkMass_kernel, total_boostedRestPair P hP, ite_eq_left hM] using
      And.intro (h.1.trans hle) (h.2.trans hle)
  · simp only [softMarkMass_kernel, total_boostedRestPair P hP, ite_eq_right hM,
      enorm_zero, lintegral_zero, zero_le, and_self]

/-- On the laboratory energy cap b^5, imposing the active mass cap b^8
gives a b^12 bound with the summable price of the lower angular bands. -/
theorem softMark_mass_price (p : Packets x) (d : Data) (A : CollisionData) (ϑ : Cutoff) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ (k n : ℕ), n ≤ 1 → ∀ {u v : x.H.E}, boundedEnergy x (b^5) u →
        boundedEnergy x (b^5) v →
        let j := 2*k+1
        let K : KernelRS 2 2 := fun q l i t =>
          if invariantMass (total q) ≤ b^8 then block d A c j 2 2 q l i t else 0
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j)) K) n u v‖ ≤
          C*b^12/((k : ℝ)+1)^2 * ‖u‖ * ‖v‖ := by
  obtain ⟨η, hη, C, hC, hrow⟩ := softMarkMass_marginals p d A
  let L (n : ℕ) := RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ)
  have hL (n : ℕ) : 0 ≤ L n := by unfold L RadialForms.coefficient; positivity
  let S := max (L 0) (L 1)
  have hS : 0 ≤ S := (hL 0).trans (le_max_left _ _)
  let Q := (Fintype.card (Spins 2) : ℝ)^2 * pairSchurCartesianBound c 1 * C *
    occupationRadialBound ϑ / 2
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    positivity [pairSchurCartesianBound_nonneg c zero_le_one, occupationRadialBound_nonneg ϑ]
  refine ⟨η, hη, S * Q, mul_nonneg hS hQ, ?_⟩
  intro b hb hb₁ hbη k n hn u v hu hv j K
  let w := some (width d j)
  have hw : WidthValid w := width_bounds d j
  let R := pairSchurCartesianBound c (C * b^12 / ((k : ℝ)+1)^2)
  have hR : 0 ≤ R := pairSchurCartesianBound_nonneg c (by positivity)
  have hK (i l) : ShellWeightedMarginalAt p K (b^5) i l R R := hrow hb hb₁ hbη k i l
  have hm (i l : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i l) :=
    softMarkMass_measurable d A c b k i l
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
  have hraw (y : x.H.E) (e : Spins n) (i : Spins 2) :
      MemLp (fun z : Shell n × Shell 2 => cartesian c (spectator x y z.1 e) z.2 i) 2 (ν.prod volume) :=
    (wave_append_cartesian_memLp y (Fin.append i e)).ae_eq
      ((cartesian_spectator_eq y e).mono fun z hz => (congrFun hz i).symm)
  let L₁ := occupationRadialBound ϑ * ‖u‖
  let L₂ := occupationRadialBound ϑ * ‖v‖
  let F := (Fintype.card (Spins 2) : ℝ)^2 * (Real.sqrt R * Real.sqrt R * (‖u‖ * L₂))
  have hL₁ : 0 ≤ L₁ := mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _)
  have hcut : ∀ᵐ z : Shell n × (Shell 2 × Shell 2) ∂ν.prod μ,
      z.2 ∉ shellEnergySet 2 2 (b^5) → b^5 < (total z.2.1).1 ∧ b^5 < (total z.2.2).1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1] with z hz h
    have ht := congrArg Prod.fst hz.2.2
    have he : ¬ (total z.2.1).1 ≤ b^5 := fun h' => h ⟨h', ht ▸ h'⟩
    exact ⟨lt_of_not_ge he, ht ▸ lt_of_not_ge he⟩
  have h := lowerClock_norm_lifted_of_joint_bounds p (r := 2) (s := 2) (n := n)
    (by decide) (by decide) ϑ w K u v F (fun e => by
      constructor
      · unfold F
        rw [pow_two]
        refine lowerClock_pairJoint_bound p K hR hR (norm_nonneg _) hm hK
          (fun q => spectator x u q e) (fun q => transform ϑ w (spectator x v q e))
          (hraw u e) (memLp_spectator_radial_cartesian ϑ hw 0 n v e)
          (lowerClock_rawSpectator_sqrtIntegral_le u e)
          (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw 0 n v e) ?_
        intro i l
        filter_upwards [hl₂.ae (cartesian_spectator_eq (r := 2) u e), hcut,
          hl₁.ae (wave_append_activeEnergy_support u (Fin.append i e) hu)] with z he hz hs hD
        exact Or.inl ((congrFun he i).trans (hs (hz hD).1))
      · have he : F = (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 2) *
            (Real.sqrt R * Real.sqrt R * (L₁ * ‖v‖)) := by dsimp only [F, L₁, L₂]; ring
        rw [he]
        refine lowerClock_pairJoint_bound p K hR hR hL₁ hm hK
          (fun q => transform ϑ w (spectator x u q e)) (fun q => spectator x v q e)
          (memLp_spectator_radial_cartesian ϑ hw 0 n u e) (hraw v e)
          (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw 0 n u e)
          (lowerClock_rawSpectator_sqrtIntegral_le v e) ?_
        intro i l
        filter_upwards [hr₂.ae (cartesian_spectator_eq (r := 2) v e), hcut,
          hr₁.ae (wave_append_activeEnergy_support v (Fin.append l e) hv)] with z he hz hs hD
        exact Or.inr ((congrFun he l).trans (hs (hz hD).2)))
  have hNS : L n ≤ S := by
    interval_cases n
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    _ ≤ L n * (F / 2) := h
    _ ≤ S * (F / 2) := mul_le_mul_of_nonneg_right hNS (by dsimp only [F, L₂]; positivity [occupationRadialBound_nonneg ϑ])
    _ = _ := by
      dsimp only [F, L₂, Q]
      rw [Real.mul_self_sqrt hR]
      dsimp only [R]
      rw [pairSchurCartesianBound_mul]
      ring

end QG.Scalar.Scattering
