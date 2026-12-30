import QG.Scalar.Scattering.LowerClock.LowerClockOrdinarySections

/-! A quadratic active-energy price for ordinary marginals and their physical lifts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical LogMass

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private ordinaryActiveArityFactor from QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryRows

/-- Ordinary active marginals on a common conserving total with a quadratic lab-energy price. -/
def LowerGainOrdinaryRows {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData) : Prop :=
  ∀ a b : ℕ, let d := 2+a+(2+b)
  5 ≤ d → ∀ D : ℝ, 0 ≤ D →
    ∃ Q : ℝ, 0 ≤ Q ∧
      ordinaryActiveArityFactor a b * Q ≤ Real.exp (-(d : ℝ)^3) * (c.vertex * D)^2 ∧
      ∀ (i : Spins (2+a)) (j : Spins (2+b)),
        let K := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+a) (2+b)
        ActiveWeightedMarginals p K i j (ordinaryMassBalance a b)
          (ENNReal.ofReal Q * occupationRestMeasure b univ)
          (ENNReal.ofReal Q * occupationRestMeasure a univ)

/-- One ceiling per degree supplies the quadratic ordinary marginal bound at every lab cutoff. -/
theorem exists_lowerGainOrdinaryRows_ceiling (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x), LowerGainOrdinaryRows p A := by
  have hraw (a b : ℕ) := exists_norm_ordinaryBlock_bound (2+a) (2+b) (by omega) (by omega)
  choose K hK hbound using hraw
  let coeff (a b : ℕ) := max 1 (ordinaryActiveArityFactor a b) * K a b
  let C (d : ℕ) := ∑ a ∈ Finset.range (d+1), coeff a (d-4-a)
  let L (d : ℕ) := (d-2)*d
  have hcoeff (a b) : 0 ≤ coeff a b :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (hK a b)
  obtain ⟨R, hanti, hpos, hcapR, hsmall⟩ :=
    exists_ordinary_mass_ceilings C (fun d => min (cap d) 1) L
      (fun d => lt_min (hcap d) zero_lt_one)
  refine ⟨R, hanti, hpos, fun d => (hcapR d).trans (min_le_left _ _), ?_⟩
  intro A hA c x p a b d hd D hD
  let G := max 1 (ordinaryActiveArityFactor a b)
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  let Q := Real.exp (-(d : ℝ)^3) / G * (c.vertex * D)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [vertex_pos c]
  refine ⟨Q, hQ, ?_, ?_⟩
  · calc
      _ ≤ G * Q := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ
      _ = _ := by dsimp only [Q]; field_simp
  intro i j W
  refine activeWeightedMarginals_of_balanced_pointwise p a b W i j ?_ hQ ?_
  · have he : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
      unfold total nullVec
      exact measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite he (measurable_ordinaryBlock A c i j) measurable_const
  intro u v huv
  by_cases hE : (total u).1 ≤ D
  · by_cases hW : ordinaryWindow A c u v = 0
    · simpa [W, activeEnergyCut, hE, ordinaryBlock, hW] using hQ
    let m := invariantMass (total u)
    let z := c.vertex * m
    let ell := 1 + Real.log (1/z)
    have hm : 0 < m := ordinaryWindow_mass_pos A c (by omega) (by omega) u v hW
    have hz : 0 < z := mul_pos (vertex_pos c) hm
    have hzR : z < R d := (ordinaryWindow_mass_scale_lt A c u v hW).trans_le (hA d)
    have hz₁ : z ≤ 1 := hzR.le.trans ((hcapR d).trans (min_le_right _ _))
    have hzD : z ≤ c.vertex * D := mul_le_mul_of_nonneg_left
      ((mass_le_lab_energy _ (ordinary_total_future_of_mass_pos u hm)).trans hE) (vertex_pos c).le
    have hlog : 0 ≤ Real.log (1/z) := Real.log_nonneg ((le_div_iff₀ hz).2 (by simpa using hz₁))
    have hell : 0 ≤ ell := by dsimp [ell]; linarith
    have hC : coeff a b ≤ C d := by
      have ha : a ∈ Finset.range (d+1) := Finset.mem_range.mpr (by dsimp [d]; omega)
      have he : d-4-a = b := by dsimp [d]; omega
      simpa only [he] using Finset.single_le_sum (f := fun a => coeff a (d-4-a))
        (fun k _ => hcoeff k _) ha
    have hsmall' : coeff a b * z^(1/4 : ℝ) * ell ^ L d ≤ Real.exp (-(d : ℝ)^3) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hz.le _)) (pow_nonneg hell _)).trans
        (hsmall d z hz hzR)
    have hKsmall : K a b * z^(1/4 : ℝ) * ell ^ L d ≤ Real.exp (-(d : ℝ)^3) / G := by
      apply (le_div_iff₀ hG).2
      dsimp only [coeff, G] at *
      convert hsmall' using 1; ring
    have hpow : z^(d-2) ≤ z^(1/4 : ℝ) * z^2 := by
      have hd' : 5 ≤ ((d-2 : ℕ) : ℝ) + 2 := by exact_mod_cast (show 5 ≤ d-2+2 by omega)
      calc
        _ = z^((d-2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ z^((1/4 : ℝ)+2) := Real.rpow_le_rpow_of_exponent_ge hz hz₁ (by linarith)
        _ = _ := by rw [Real.rpow_add hz, Real.rpow_two]
    have henv := hbound a b A c u v i j huv
    have hmax : max 1 (1 + Real.log (1 / (c.vertex * m))) = ell := by
      exact max_eq_right (by dsimp [ell, z] at *; linarith)
    simp only [W, activeEnergyCut, ite_eq_left hE]
    calc
      _ ≤ (K a b * c.vertex^(d-2) * m^2 * ell^L d) * m^(a+b) := by
        change ‖ordinaryBlock A c u v i j‖ ≤ K a b * c.vertex^(d-2) * m^2 *
          (max 1 (1 + Real.log (1 / (c.vertex * m))))^L d at henv
        rw [hmax] at henv
        exact mul_le_mul_of_nonneg_right henv (pow_nonneg hm.le _)
      _ = K a b * z^(d-2) * ell^L d := by
        rw [show z^(d-2) = c.vertex^(d-2)*m^(d-2) from mul_pow _ _ _,
          show m^(d-2) = m^2 * m^(a+b) by
            rw [← pow_add]; congr 1; dsimp [d]; omega]
        ring
      _ ≤ (K a b * z^(1/4 : ℝ) * ell^L d) * z^2 := by
        calc
          _ ≤ K a b * (z^(1/4 : ℝ) * z^2) * ell^L d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hK a b)) (pow_nonneg hell _)
          _ = _ := by ring
      _ ≤ Q := mul_le_mul hKsmall (pow_le_pow_left₀ hz.le hzD 2)
        (by positivity [hK a b, hz.le]) (div_nonneg (Real.exp_nonneg _) hG.le)
  · simpa [W, activeEnergyCut, hE] using hQ

variable {c : Constants} {x : Realized c}

/-- Both ordinary width-one sections and the quadratic bound for their lift on the finite gate. -/
theorem lowerGain_ordinarySections_bound (p : Packets x) (A : CollisionData)
    (hrows : LowerGainOrdinaryRows p A) (ϑ : Cutoff) (a b n N : ℕ)
    {B : ℝ} (hB : 0 < B) (u v : x.H.E) :
    let K := ActiveBands.ordinary A c (2+a) (2+b)
    let U := LowerClock.cut x B N u
    let V := LowerClock.cut x B N v
    RadialForms.Sections x (RadialForms.active p ϑ (some 1) K)
      (RadialForms.activeDomain p ϑ (some 1) K) n U V ∧
    ‖RadialForms.lifted x (RadialForms.active p ϑ (some 1) K) n U V‖ ≤
      RadialForms.coefficient (2+a) (2+b) n * (Fintype.card (Spins n) : ℝ) *
        (Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3) * (c.vertex * gateActiveCap c B n)^2 *
          (occupationRadialBound ϑ * ‖U‖ * ‖V‖) / 2) := by
  classical
  intro K U V
  have hw : WidthValid (some 1) := ⟨zero_lt_one, le_rfl⟩
  let Λ := occupationRadialBound ϑ * ‖U‖ * ‖V‖
  let P := Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3) * (c.vertex * gateActiveCap c B n)^2 * Λ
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

end QG.Scalar.Scattering
