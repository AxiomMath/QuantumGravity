import QG.Scalar.Scattering.LowerClock.LowerClockLiftBound
import QG.Scalar.Scattering.LowerClock.LowerClockPairBandRows

/-! The actual lower pair-band lifts have a summable Cartesian Schur bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private shellEnergySet measurableSet_shellEnergySet shellLeftWeight shellRightWeight leftCartesian rightCartesian
  from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

private theorem lowerClock_pairJoint_bound (p : Packets x) {n : ℕ}
    (K : KernelRS 2 2) {D R L U V : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hmeas : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (hK : ∀ i j, ShellWeightedMarginalAt p K D i j R L)
    (F G : Shell n → Sector 2)
    (hF : ∀ i, MemLp (fun z : Shell n × Shell 2 => cartesian c (F z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hG : ∀ j, MemLp (fun z : Shell n × Shell 2 => cartesian c (G z.1) z.2 j) 2
      ((volume : Measure (Shell n)).prod volume))
    (hFU : ∀ i, Real.sqrt (∫ z : Shell n × Shell 2, ‖cartesian c (F z.1) z.2 i‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ U)
    (hGV : ∀ j, Real.sqrt (∫ z : Shell n × Shell 2, ‖cartesian c (G z.1) z.2 j‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ V)
    (hcut : ∀ i j, ∀ᵐ z : Shell n × (Shell 2 × Shell 2)
      ∂(volume : Measure (Shell n)).prod (p.measure 2 2),
        z.2 ∉ shellEnergySet 2 2 D → cartesian c (F z.1) (c.hbar⁻¹ • z.2.1) i = 0 ∨
          cartesian c (G z.1) (c.hbar⁻¹ • z.2.2) j = 0) :
    let ρ := (volume : Measure (Shell n)).prod (p.measure 2 2)
    let J (z : Shell n × (Shell 2 × Shell 2)) := contraction K (F z.1) (G z.1) z.2
    Integrable J ρ ∧ (∫ z, ‖J z‖ ∂ρ) ≤
      (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 2) * (Real.sqrt R * Real.sqrt L * (U * V)) := by
  intro ρ J
  let ν := (volume : Measure (Shell n))
  have hc := p.coarea 2 2 (by decide) (by decide)
  let : SigmaFinite (p.measure 2 2) := conservation_sigmaFinite hc
  have hμ := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := p.measure 2 2)).ae hc.1
  apply lowerClock_joint_contraction_le p K F G (Real.sqrt R * Real.sqrt L * (U * V))
  intro i j
  let m (z : Shell 2 × Shell 2) := ‖K z.1 z.2 i j‖
  let wL (z : Shell 2 × Shell 2) := Real.sqrt (m z) * |jac c z.1|
  let wR (z : Shell 2 × Shell 2) := Real.sqrt (m z) * |jac c z.2|
  have hm : Measurable m := (hmeas i j).norm
  have hJL : Measurable (fun z : Shell 2 × Shell 2 => jac c z.1) := by unfold jac; fun_prop
  have hJR : Measurable (fun z : Shell 2 × Shell 2 => jac c z.2) := by unfold jac; fun_prop
  have hp (z : Shell 2 × Shell 2) :
      m z * |jac c z.1| * |jac c z.2| = wL z * wR z := by
    dsimp only [wL, wR]
    calc
      _ = (Real.sqrt (m z) * Real.sqrt (m z)) * |jac c z.1| * |jac c z.2| := by
        rw [Real.mul_self_sqrt (norm_nonneg _)]
      _ = _ := by ring
  have hsq (z : Shell 2 × Shell 2) (q : ℝ) :
      ENNReal.ofReal ((Real.sqrt (m z) * |q|)^2) = ‖K z.1 z.2 i j‖ₑ * ‖q‖ₑ^2 := by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm, ofReal_norm]
  have hi := lowerClock_cartesian_active_entry_bound (n := n) p (by decide) (by decide)
    (fun z => K z.1 z.2 i j) (hmeas i j) (shellEnergySet 2 2 D) (measurableSet_shellEnergySet 2 2 D)
    wL wR (hm.sqrt.mul hJL.abs) (hm.sqrt.mul hJR.abs)
    (fun z => by dsimp only [wL]; positivity) (fun z => by dsimp only [wR]; positivity)
    (ae_of_all _ fun z => (hp z).le) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by
      have hl := (hK i j).1
      unfold shellLeftWeight leftCartesian at hl
      simpa only [wL, hsq] using hl)
    (by
      have hr := (hK i j).2
      unfold shellRightWeight rightCartesian at hr
      simpa only [wR, hsq] using hr)
    (fun k => cartesian c (F k)) (fun k => cartesian c (G k)) i j (hF i) (hG j)
    ((hcut i j).mono fun _ hz h => (hz h).imp id Or.inl)
  have hEq : (fun z : Shell n × (Shell 2 × Shell 2) =>
      conj (invariant c (cartesian c (G z.1)) z.2.2 j) * K z.2.1 z.2.2 i j *
        invariant c (cartesian c (F z.1)) z.2.1 i) =ᵐ[ρ]
      fun z => conj (G z.1 z.2.2 j) * K z.2.1 z.2.2 i j * F z.1 z.2.1 i := by
    filter_upwards [hμ] with z hz
    rw [invariant_cartesian_of_massShell (G z.1) hz.2.1, invariant_cartesian_of_massShell (F z.1) hz.1]
  dsimp only at hi ⊢
  refine ⟨hi.1.congr hEq, ?_⟩
  rw [← integral_congr_ae (hEq.mono fun _ hz => congrArg norm hz)]
  refine hi.2.trans ?_
  rw [ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal hL, Real.sqrt_mul hR, Real.sqrt_mul hL]
  simp only [Measure.volume_eq_prod]
  calc
    _ = (Real.sqrt R * Real.sqrt L) * _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hFU i) (hGV j) (Real.sqrt_nonneg _) hU)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem lowerClock_pairLift_gated_bound (p : Packets x) (d : Data) (A : CollisionData) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ (k n N : ℕ) (u v : x.H.E),
      let j := 2*k+1
      let w := some (width d j)
      let K := block d A c j 2 2
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      ‖RadialForms.lifted x (RadialForms.active p ϑ w K) n U V‖ ≤
        C * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ) *
          (gateActiveCap c B n / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ := by
  obtain ⟨E, hE, C, hC, hrow⟩ := lowerClock_pairBands_weightedMarginals d A p
  let Q := (Fintype.card (Spins 2) : ℝ)^2 * pairSchurCartesianBound c 1 * C *
    occupationRadialBound ϑ / 2
  refine ⟨E, hE, Q, by
    dsimp only [Q]
    positivity [pairSchurCartesianBound_nonneg c zero_le_one, occupationRadialBound_nonneg ϑ], ?_⟩
  intro B hB k n N u v j w K U V
  let D := gateActiveCap c B n
  have hD : D ∈ Ioc 0 E := ⟨gateActiveCap_pos hB.1 n, (gateActiveCap_le n).trans hB.2⟩
  have hw : WidthValid w := width_bounds d j
  let R := pairSchurCartesianBound c (C * D / ((k : ℝ) + 1)^2)
  have hR : 0 ≤ R := pairSchurCartesianBound_nonneg c (by positivity [hD.1])
  have hK (i l) : ShellWeightedMarginalAt p K D i l R R := hrow D hD k i l
  have hm (i l : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i l) := by
    have hdist : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i l) :=
      measurable_const.sub ((measurable_pairCos i l).pow_const 2)
    have hangular : Measurable (fun z : Shell 2 × Shell 2 =>
        (d.angular k (pairDistance z.1 z.2 i l) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((d.smooth k 0).continuous.measurable.comp hdist)
    simp only [K, j, block_original, originalLaw]
    exact hangular.mul (measurable_pairKernel A c true i l)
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
