import QG.Scalar.Scattering.PhaseSpace.CollisionRadii
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

/-! Mass-normalized and angle-weighted data for the physical deflection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private trialMixedRestAngularKernel_locally_bounded measurable_trialMixedRestAngularKernel
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private bound_nonnegative from QG.Scalar.Scattering.Collision.Angular.AngularOperator

/-- The angular difference weight on the actual pair of incident and
outgoing directions, independent of both finite polarization labels. -/
def physicalMixedDeflectionWeight (z : AngularIndex × AngularIndex) : ℂ :=
  ((1 - ⟪z.1.1.val, z.2.1.val⟫_ℝ : ℝ) : ℂ)

private theorem measurable_physicalMixedDeflectionWeight : Measurable physicalMixedDeflectionWeight := by
  unfold physicalMixedDeflectionWeight
  fun_prop

private theorem norm_physicalMixedDeflectionWeight_le (z : AngularIndex × AngularIndex) :
    ‖physicalMixedDeflectionWeight z‖ ≤ 2 := by
  have h := angularWeight_bounds z.1.1 z.2.1
  rw [physicalMixedDeflectionWeight, Complex.norm_real, Real.norm_of_nonneg h.1]
  exact h.2

private def weightedAngularColumn (K : BoundedFibreKernel AngularIndex) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  (deflectionWeighted_memLp K).toLp (Function.uncurry (deflectionWeighted K).value)

/-- The fixed reference squared deflection is exactly the squared norm of
the scaled weighted kernel, with both spin sums and the canonical phase. -/
theorem deflection_ordered_eq_norm_normalized (A : CollisionData) (c : Constants)
    (t : ℝ) (ht : 0 < t) :
    deflection (orderedExponential c A t) t =
      ‖t⁻¹ • weightedAngularColumn (orderedExponentialFibre c A t ht)‖^2 := by
  rw [orderedExponential_deflection_eq_norm_sq c A t ht, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, inv_pow]
  rfl

private def trialMixedExponentialFibre (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) : BoundedFibreKernel AngularIndex := by
  let H := trialMixedRestAngularKernel_locally_bounded A c β hβ P
  let cb := H.choose
  have hb := H.choose_spec.2.self_of_nhds
  exact AngularKernel.boundedFibre (angularSeries (trialMixedRestAngularKernel A c β P))
    (cb * Real.exp (9 * phaseTwo.real univ * cb))
    (mul_nonneg (bound_nonnegative hb) (Real.exp_nonneg _))
    (measurable_angularSeries (measurable_trialMixedRestAngularKernel A c β hβ P))
    (norm_angularSeries_le hb)

/-- The normalized isolated trial contribution on the exact product angular measure. -/
def fixedTotalIsolatedMixedDeflection (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  (c.G * invariantMass P ^ 2 / c.hbar)⁻¹ •
    weightedAngularColumn (trialMixedExponentialFibre A c β hβ P)

/-- The normalized full-middle two-crossing contribution with both signed
angle dressings, in the same weighted space as the isolated trial. -/
def fixedTotalMixedDeflectionCorrection (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  (c.G * invariantMass P ^ 2 / c.hbar)⁻¹ • fixedTotalPhysicalMixedDuhamel A c β hβ P G
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (ae_of_all _ norm_physicalMixedDeflectionWeight_le)

/-- The two pieces of the fixed-total deflection, with the interference
term kept inside the squared norm. -/
def fixedTotalMixedDeflection (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) : ℝ :=
  ‖fixedTotalIsolatedMixedDeflection A c β hβ P +
    fixedTotalMixedDeflectionCorrection A c β hβ P G‖ ^ 2

/-- The normalized physical correction has the quadratic small-mass
parameter cost, with the logarithm of the actual vertex scale. -/
theorem exists_norm_fixedTotalMixedDeflectionCorrection_le (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ c : Constants, ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 → ∀ P : futureCone,
          let z := c.vertex * invariantMass P
          let t := c.G * invariantMass P ^ 2 / c.hbar
          z < 1 → ∀ (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
            (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)),
            ‖fixedTotalMixedDeflectionCorrection A c β hβ P G‖ ≤
              C * t^2 * (1 + Real.log (1/z))^b := by
  obtain ⟨R, hR, hp, hc, hh⟩ := exists_fixedTotalPhysicalMixedColumnLp cap hcap
  refine ⟨R, hR, hp, hc, fun c => ?_⟩
  obtain ⟨C, hC, b, hcol⟩ := hh c
  let a := c.vertex ^ 6 * (c.hbar / c.G)^3
  let V := mixedDuhamelMeasure.real univ
  have ha : 0 ≤ a := mul_nonneg (pow_nonneg (vertex_pos c).le _)
    (pow_nonneg (div_nonneg c.quantum.le c.gravity.le) _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2 * C^2 * a * V, by positivity, 2*b, ?_⟩
  intro A hA hRs P z t hz β hβ G
  let m := invariantMass P
  let L := 1 + Real.log (1/z)
  have hm : 0 < m := invariantMass_pos_of_future P P.property
  have ht : 0 < t := div_pos (mul_pos c.gravity (sq_pos_of_pos hm)) c.quantum
  have he : t⁻¹ * z^6 = a * t^2 := by
    dsimp only [a, t, z]
    field_simp [ne_of_gt c.gravity, ne_of_gt c.quantum, hm.ne']
  have hB := (hcol A hA hRs P hz).2.2
  rw [fixedTotalMixedDeflectionCorrection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have hD := norm_fixedTotalPhysicalMixedDuhamel_le A c β hβ P G
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (ae_of_all _ norm_physicalMixedDeflectionWeight_le)
  calc
    _ ≤ t⁻¹ * (2 * ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 * V) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹ * (2 * (C * z^3 * L^b)^2 * V) := by gcongr
    _ = (2 * C^2 * a * V) * t^2 * L^(2*b) := by
      calc
        _ = (2 * C^2 * V * (L^b)^2) * (t⁻¹ * z^6) := by ring
        _ = (2 * C^2 * V * L^(2*b)) * (t⁻¹ * z^6) := by rw [← pow_mul, Nat.mul_comm b 2]
        _ = _ := by rw [he]; ring

/-- The physical correction is Lipschitz in the profile and in the full
occupation evolution. The middle bound can be supplied by
`trialOccupationGroup_sub_le_of_bounded_profiles`. -/
theorem exists_norm_fixedTotalMixedDeflectionCorrection_sub_le_uniform (base : CollisionData) (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ widths : CollisionData,
      let A := withExitRadii base widths
      ∀ (β γ : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
      (hγ : ContinuousOn γ (Ioi 0)) (P : futureCone)
      (G G' : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
      {ε : ℝ}, 0 ≤ ε → (∀ s v, ‖G.U s v - G'.U s v‖ ≤ |s| * ε * ‖v‖) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      ‖fixedTotalMixedDeflectionCorrection A c β hβ P G - fixedTotalMixedDeflectionCorrection A c γ hγ P G'‖ ≤
        2 * t⁻¹ * (ε + C * (t * |β t - γ t|)) * ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 *
          mixedDuhamelMeasure.real univ := by
  obtain ⟨C, hC, hK⟩ := exists_norm_trialMixedRestColumnOperator_sub_le base c
  refine ⟨2 * C, by positivity, ?_⟩
  intro widths A β γ hβ hγ P G G' ε hε hmiddle t
  have ht : 0 < t := div_pos (mul_pos c.gravity
    (sq_pos_of_pos (invariantMass_pos_of_future P P.property))) c.quantum
  have hG (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) :
      ‖fixedTotalCrossingMiddle P P.property G s - fixedTotalCrossingMiddle P P.property G' s‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro v
    let e := fixedTotalOccupationSumUnitary P P.property
    change ‖e.symm (G.U (s.2-s.1) (e v)) - e.symm (G'.U (s.2-s.1) (e v))‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    refine (hmiddle _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have htime : |s.2-s.1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.1, hs.2.2]⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htime hε
  have h := norm_fixedTotalPhysicalMixedDuhamel_sub_le A c β γ hβ hγ P G G'
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    hε (ae_of_all _ norm_physicalMixedDeflectionWeight_le) hG
  simp only at h
  unfold fixedTotalMixedDeflectionCorrection
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans ?_
  calc
    _ ≤ t⁻¹ * (2 * (ε + 2 * C * (t * |β t - γ t|)) *
        ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 * mixedDuhamelMeasure.real univ) := by
      have hL := hK β γ hβ hγ P
      simp only at hL
      rw [mul_assoc 2 C]
      gcongr
      exact hL
    _ = _ := by ring

theorem exists_norm_fixedTotalMixedDeflectionCorrection_sub_le (A : CollisionData) (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (β γ : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
      (hγ : ContinuousOn γ (Ioi 0)) (P : futureCone)
      (G G' : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
      {ε : ℝ}, 0 ≤ ε → (∀ s v, ‖G.U s v - G'.U s v‖ ≤ |s| * ε * ‖v‖) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      ‖fixedTotalMixedDeflectionCorrection A c β hβ P G - fixedTotalMixedDeflectionCorrection A c γ hγ P G'‖ ≤
        2 * t⁻¹ * (ε + C * (t * |β t - γ t|)) * ‖fixedTotalPhysicalMixedColumnLp A c P‖^2 *
          mixedDuhamelMeasure.real univ := by
  obtain ⟨C,hC,h⟩ := exists_norm_fixedTotalMixedDeflectionCorrection_sub_le_uniform A c
  exact ⟨C,hC,h A⟩

/-- The canonical centre for a positive invariant mass parameter. -/
def fixedTotalMixedRestCentre (c : Constants) (t : ℝ) (ht : 0 < t) : futureCone :=
  ⟨(c.mass * Real.sqrt t, 0), by
    change ‖(0 : Space3)‖ < c.mass * Real.sqrt t
    rw [norm_zero]
    exact mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)⟩

/-- The mass parameter of the actual centre is the input of the reference
charge, with no conversion between the two definitions. -/
theorem fixedTotalMixedRestCentre_massParameter (c : Constants) (t : ℝ) (ht : 0 < t) :
    c.G * invariantMass (fixedTotalMixedRestCentre c t ht) ^ 2 / c.hbar = t := by
  have hm := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  change c.G * invariantMass (c.mass * Real.sqrt t, 0) ^ 2 / c.hbar = t
  rw [invariantMass_rest _ hm.le, mul_pow, Real.sq_sqrt ht.le,
    Constants.mass, Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le)]
  field_simp [c.gravity.ne', c.quantum.ne']

private theorem weightedAngularColumn_congr (K L : BoundedFibreKernel AngularIndex)
    (h : K.value = L.value) : weightedAngularColumn K = weightedAngularColumn L := by
  apply Lp.ext
  filter_upwards [(deflectionWeighted_memLp K).coeFn_toLp, (deflectionWeighted_memLp L).coeFn_toLp]
    with z hK hL
  unfold weightedAngularColumn
  rw [hK, hL]
  change physicalMixedDeflectionWeight z * K.value z.1 z.2 =
    physicalMixedDeflectionWeight z * L.value z.1 z.2
  rw [h]

/-- At zero trial adjustment the isolated normalized squared reading is
exactly the original charge datum at every positive rest mass. -/
theorem fixedTotalIsolatedMixedDeflection_zero (A : CollisionData) (c : Constants)
    (t : ℝ) (ht : 0 < t) :
    ‖fixedTotalIsolatedMixedDeflection A c 0 (by fun_prop) (fixedTotalMixedRestCentre c t ht)‖^2 =
      deflection (orderedExponential c A t) t := by
  have hm := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  have hK : trialMixedRestAngularKernel A c 0 (fixedTotalMixedRestCentre c t ht) = orderedSG c A t := by
    funext a b j i
    change 2 * trialPrescribedBlock A c 0 2 2 (boostedRestPair (c.mass * Real.sqrt t,0) b)
      (boostedRestPair (c.mass * Real.sqrt t,0) a) ![sc, Sum.inl i] ![sc, Sum.inl j] = _
    rw [boostedRestPair_at_rest hm b, boostedRestPair_at_rest hm a]
    simp [trialPrescribedBlock, trialPairCorrection, orderedSG]
  rw [deflection_ordered_eq_norm_normalized A c t ht, fixedTotalIsolatedMixedDeflection,
    fixedTotalMixedRestCentre_massParameter]
  refine congrArg (fun v : Lp ℂ 2 (angularPhase.prod angularPhase) => ‖t⁻¹ • v‖ ^ 2)
    (weightedAngularColumn_congr _ _ ?_)
  funext a b
  change angularSeries (trialMixedRestAngularKernel A c 0 (fixedTotalMixedRestCentre c t ht)) a.1 b.1 a.2 b.2 =
    angularSeries (orderedSG c A t) a.1 b.1 a.2 b.2
  rw [hK]

/-- At each positive total, the normalized weighted correction is continuous
whenever the common rest evolution is strongly continuous there. -/
theorem continuousAt_fixedTotalMixedDeflectionCorrection (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (Q : futureCone)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (hG : ∀ (s : ℝ) (u : (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future).E),
      ContinuousAt (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s u) Q)
    (hColumn : ContinuousAt (fixedTotalPhysicalMixedColumnLp A c) Q) :
    ContinuousAt (fun P => fixedTotalMixedDeflectionCorrection A c β hβ P (G P)) Q := by
  have ht : Continuous (fun P : futureCone => c.G * invariantMass P ^ 2 / c.hbar) := by
    unfold invariantMass minkowski
    fun_prop
  have hpos : 0 < c.G * invariantMass Q ^ 2 / c.hbar :=
    div_pos (mul_pos c.gravity (sq_pos_of_pos (invariantMass_pos_of_future Q Q.property))) c.quantum
  exact (ht.continuousAt.inv₀ hpos.ne').smul
    (continuousAt_fixedTotalPhysicalMixedDuhamel A c β hβ Q G hG hColumn
      measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
        (ae_of_all _ norm_physicalMixedDeflectionWeight_le))

end QG.Scalar.Scattering
