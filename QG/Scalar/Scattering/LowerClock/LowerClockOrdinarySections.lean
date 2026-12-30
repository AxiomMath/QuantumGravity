import QG.Scalar.Scattering.LowerClock.LowerClockLiftBound

/-! Both canonical width-one section integrals on the physical lower gate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c}

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

open private ordinaryActiveArityFactor from QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryRows

/-- The ordinary width-one sections and the absolute norm of their lift on the finite gate. -/
theorem lowerClock_ordinarySections_bound (p : Packets x) (A : CollisionData)
    (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) (a b n N : ℕ)
    {B : ℝ} (hB : 0 < B) (u v : x.H.E) :
    let K := ActiveBands.ordinary A c (2+a) (2+b)
    let U := LowerClock.cut x B N u
    let V := LowerClock.cut x B N v
    RadialForms.Sections x (RadialForms.active p ϑ (some 1) K)
      (RadialForms.activeDomain p ϑ (some 1) K) n U V ∧
    ‖RadialForms.lifted x (RadialForms.active p ϑ (some 1) K) n U V‖ ≤
      RadialForms.coefficient (2+a) (2+b) n * (Fintype.card (Spins n) : ℝ) *
        (Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3) * (c.vertex * gateActiveCap c B n) *
          (occupationRadialBound ϑ * ‖U‖ * ‖V‖) / 2) := by
  classical
  intro K U V
  have hw : WidthValid (some 1) := ⟨zero_lt_one, le_rfl⟩
  let Λ := occupationRadialBound ϑ * ‖U‖ * ‖V‖
  let P := Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3) * (c.vertex * gateActiveCap c B n) * Λ
  have hΛ : 0 ≤ Λ :=
    mul_nonneg (mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _)) (norm_nonneg _)
  by_cases hd : 5 ≤ 2+a+(2+b)
  · let D := gateActiveCap c B n
    let M := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+a) (2+b)
    obtain ⟨Q, hQ, hQarity, hrow⟩ := hrows a b hd D (gateActiveCap_pos hB n).le
    have hK (i j) : Measurable (fun z : Shell (2+a) × Shell (2+b) => K z.1 z.2 i j) := by
      simpa only [K, ActiveBands.ordinary, ite_eq_left hd] using measurable_ordinaryBlock A c i j
    have hM (i j) : Measurable (fun z : Shell (2+a) × Shell (2+b) => M z.1 z.2 i j) := by
      have he : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
        unfold total nullVec
        exact measurableSet_le (by fun_prop) measurable_const
      exact Measurable.ite he (measurable_ordinaryBlock A c i j) measurable_const
    let ν : Measure (Shell n) := volume
    let μ := p.measure (2+a) (2+b)
    have hμ : Conservation μ := p.coarea _ _ (by omega) (by omega)
    let : SigmaFinite μ := conservation_sigmaFinite hμ
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    let νid := (MeasurePreserving.id ν).quasiMeasurePreserving
    have hc := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
    have hleft (e : Spins n) (i : Spins (2+a)) := (QuasiMeasurePreserving.prodMap νid hL).ae
      (cut_append_activeEnergy_support (by omega : 2 ≤ 2+a) B N u (Fin.append i e))
    have hright (e : Spins n) (j : Spins (2+b)) := (QuasiMeasurePreserving.prodMap νid hR).ae
      (cut_append_activeEnergy_support (by omega : 2 ≤ 2+b) B N v (Fin.append j e))
    have hnative {r : ℕ} (y : x.H.E) (e : Spins n) (i : Spins r) :
        MemLp (fun z : Shell n × Shell r => cartesian c (spectator x y z.1 e) z.2 i) 2
          (ν.prod volume) :=
      (wave_append_cartesian_memLp y (Fin.append i e)).ae_eq
        ((cartesian_spectator_eq y e).mono fun z hz => (congrFun hz i).symm)
    have hcontract (F : Shell n → Sector (2+a)) (G : Shell n → Sector (2+b))
        (hF : ∀ i, MemLp (fun z : Shell n × Shell (2+a) => cartesian c (F z.1) z.2 i) 2
          (ν.prod volume))
        (hG : ∀ j, MemLp (fun z : Shell n × Shell (2+b) => cartesian c (G z.1) z.2 j) 2
          (ν.prod volume))
        (hFG : ∀ (i : Spins (2+a)) (j : Spins (2+b)),
          Real.sqrt (∫ z : Shell n × Shell (2+a), ‖cartesian c (F z.1) z.2 i‖^2 ∂ν.prod volume) *
          Real.sqrt (∫ z : Shell n × Shell (2+b), ‖cartesian c (G z.1) z.2 j‖^2 ∂ν.prod volume) ≤ Λ)
        (hzero : ∀ i j, ∀ᵐ z : Shell n × (Shell (2+a) × Shell (2+b)) ∂ν.prod μ,
          D < (total z.2.1).1 → F z.1 z.2.1 i = 0 ∨ G z.1 z.2.2 j = 0) :
        let J (z : Shell n × (Shell (2+a) × Shell (2+b))) := contraction K (F z.1) (G z.1) z.2
        Integrable J (ν.prod μ) ∧ (∫ z, ‖J z‖ ∂ν.prod μ) ≤ P := by
      intro J
      let α (m : ℕ) := Real.sqrt (occupationRestMeasure m univ).toReal
      have hi := lowerClock_joint_contraction_le p K F G (α a * α b * Q * Λ) (fun i j => by
        have hFin (m : ℕ) : ENNReal.ofReal Q * occupationRestMeasure m univ ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
        have h := lowerClock_compensatedActiveEntry (n := n) p (by omega) (by omega)
          M i j (hM i j) (ordinaryMassBalance a b) (measurable_ordinaryMassBalance a b)
          (positive_ordinaryMassBalance a b) (hFin b) (hFin a) (hrow i j) F G (hF i) (hG j)
        dsimp only at h ⊢
        have heq : (fun z : Shell n × (Shell (2+a) × Shell (2+b)) =>
            conj (G z.1 z.2.2 j) * M z.2.1 z.2.2 i j * F z.1 z.2.1 i) =ᵐ[ν.prod μ]
            fun z => conj (G z.1 z.2.2 j) * K z.2.1 z.2.2 i j * F z.1 z.2.1 i := by
          filter_upwards [hzero i j] with z hz
          by_cases he : (total z.2.1).1 ≤ D
          · simp [M, K, activeEnergyCut, ActiveBands.ordinary, hd, he]
          · rcases hz (lt_of_not_ge he) with hl | hr
            · simp [hl]
            · simp [hr]
        refine ⟨h.1.congr heq, ?_⟩
        rw [← integral_congr_ae (heq.mono fun _ hz => congrArg norm hz)]
        refine h.2.trans ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ,
          Real.sqrt_mul (mul_nonneg hQ ENNReal.toReal_nonneg),
          Real.sqrt_mul (mul_nonneg hQ ENNReal.toReal_nonneg),
          Real.sqrt_mul hQ, Real.sqrt_mul hQ]
        calc
          _ = (α a * α b * Q) *
            (Real.sqrt (∫ z : Shell n × Shell (2+a), ‖cartesian c (F z.1) z.2 i‖^2 ∂ν.prod volume) *
             Real.sqrt (∫ z : Shell n × Shell (2+b), ‖cartesian c (G z.1) z.2 j‖^2 ∂ν.prod volume)) := by
            dsimp only [α]
            conv_rhs => rw [← Real.mul_self_sqrt hQ]
            simp only [Measure.volume_eq_prod, ν]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hFG i j) (by dsimp only [α]; positivity))
      refine ⟨hi.1, hi.2.trans ?_⟩
      calc
        _ = (ordinaryActiveArityFactor a b * Q) * Λ := by unfold ordinaryActiveArityFactor α; ring
        _ ≤ P := mul_le_mul_of_nonneg_right hQarity hΛ
    have hL' (e : Spins n) := hcontract (fun k => spectator x U k e)
      (fun k => transform ϑ (some 1) (spectator x V k e)) (hnative U e)
      (memLp_spectator_radial_cartesian ϑ hw b n V e)
      (fun i j => by
        rw [show Λ = ‖U‖ * (occupationRadialBound ϑ * ‖V‖) by dsimp only [Λ]; ring]
        exact mul_le_mul (lowerClock_rawSpectator_sqrtIntegral_le U e i)
          (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw b n V e j)
          (Real.sqrt_nonneg _) (norm_nonneg _))
      (fun i _ => by
        filter_upwards [hleft e i] with z hz he
        exact Or.inl (mul_eq_zero.mpr (Or.inr (hz he))))
    have hR' (e : Spins n) := hcontract (fun k => transform ϑ (some 1) (spectator x U k e))
      (fun k => spectator x V k e) (memLp_spectator_radial_cartesian ϑ hw a n U e)
      (hnative V e)
      (fun i j => mul_le_mul (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw a n U e i)
        (lowerClock_rawSpectator_sqrtIntegral_le V e j) (Real.sqrt_nonneg _)
        (mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _)))
      (fun _ j => by
        filter_upwards [hc, hright e j] with z ht hz he
        have he' : D < (total z.2.2).1 := by rwa [← ht.2.2]
        exact Or.inr (mul_eq_zero.mpr (Or.inr (hz he'))))
    exact ⟨activeRadialSections_of_finiteIntegral p ϑ hw a b n K hK U V
      (fun e => (hL' e).1.hasFiniteIntegral) (fun e => (hR' e).1.hasFiniteIntegral),
      lowerClock_norm_lifted_of_joint_bounds p (by omega) (by omega) ϑ (some 1) K
        n U V P (fun e => ⟨hL' e, hR' e⟩)⟩
  · have hK : K = 0 := by funext p₁ p₂ i j; exact ite_eq_right hd
    rw [hK]
    constructor
    · apply activeRadialSections_of_finiteIntegral p ϑ hw a b n _ (fun _ _ => measurable_const)
      · intro e
        simp [contraction]
      · intro e
        simp [contraction]
    · simp only [RadialForms.lifted, RadialForms.active, RadialForms.entry, contraction,
        Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, integral_zero, sub_self,
        zero_div, norm_zero]
      have hD := (gateActiveCap_pos (c := c) hB n).le
      unfold RadialForms.coefficient
      positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]

theorem lowerClock_ordinarySections (p : Packets x) (A : CollisionData)
    (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) (a b n N : ℕ)
    {B : ℝ} (hB : 0 < B) (u v : x.H.E) :
    let K := ActiveBands.ordinary A c (2+a) (2+b)
    let U := LowerClock.cut x B N u
    let V := LowerClock.cut x B N v
    RadialForms.Sections x (RadialForms.active p ϑ (some 1) K)
      (RadialForms.activeDomain p ϑ (some 1) K) n U V :=
  (lowerClock_ordinarySections_bound p A hrows ϑ a b n N hB u v).1

end QG.Scalar.Scattering
