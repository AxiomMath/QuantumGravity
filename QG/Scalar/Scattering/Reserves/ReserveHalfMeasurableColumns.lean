import QG.Scalar.Scattering.Reserves.ReserveAxialMeasurableFrame
import QG.Scalar.Scattering.Reserves.ReserveHalfMultiplicity

/-! Joint Borel rest columns, normalized by the physical rest-band mass. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reserveAxialFactor reserveAxialScalar reserveAxialTT reserveAxialTensor
  from QG.Scalar.Scattering.Reserves.ReserveAxialSpin
open private reserveIsLargest isOpen_reserveIsLargest reserveAxialUnitSpin
  from QG.Scalar.Scattering.Reserves.ReserveAxialColumns
open private reserveAxialBandVector reserveAxialBandVector_ae
  reserveAxialBandVector_norm_sq reserveAxialBandVector_inner_zero reserveAxialMeasure_apply
  from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private theorem measurable_reserveAxialSpin_joint {n : ℕ} (odd : Bool) (i : Fin n) :
    Measurable (fun z : Space3 × Shell n =>
      (WithLp.toLp 2 (reserveAxialSpinColumn z.1 z.2 odd i) : ReserveSpinSpace n)) := by
  apply (WithLp.measurable_toLp _ _).comp
  apply Measurable.of_eval
  intro a
  change Measurable (fun z : Space3 × Shell n => ∏ k, reserveAxialFactor z.1 z.2 odd i k (a k))
  apply Finset.measurable_prod
  intro k _
  by_cases h : odd = true ∧ k = i
  · simpa only [reserveAxialFactor, ite_eq_left h] using measurable_const
  · simp only [reserveAxialFactor, ite_eq_right h]
    rcases a k with ⟨r,s⟩ | u
    · apply Complex.continuous_ofReal.measurable.comp
      simp only [reserveAxialTensor, TTproject, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Project, Matrix.of_apply,
        smul_eq_mul]
      fun_prop
    · exact measurable_const

private theorem measurable_reserveAxialPhase_joint {X : Type*} [MeasurableSpace X]
    {e f k : X → Space3} (he : Measurable e) (hf : Measurable f) (hk : Measurable k) (s : ℤ) :
    Measurable (fun z => reserveAxialPhase (e z) (f z) s (k z)) := by
  have hi : Measurable (fun z => ⟪e z,k z⟫_ℝ) := he.inner hk
  have hj : Measurable (fun z => ⟪f z,k z⟫_ℝ) := hf.inner hk
  have h : Measurable (fun z => reserveAxialCoordinate (e z) (f z) (k z)) :=
    (Complex.continuous_ofReal.measurable.comp hi).add
      ((Complex.continuous_ofReal.measurable.comp hj).mul_const Complex.I)
  have hphase : Measurable (fun z => reserveAxialCoordinate (e z) (f z) (k z) /
      (‖reserveAxialCoordinate (e z) (f z) (k z)‖ : ℂ)) :=
    h.div (Complex.continuous_ofReal.measurable.comp h.norm)
  unfold reserveAxialPhase
  cases s with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hphase.pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hphase.pow_const (n+1)).inv

private theorem measurable_reserveAxialUnitSpin_joint {n : ℕ} (s : ℤ) (odd : Bool) (i : Fin n) :
    Measurable (fun z : Space3 × Shell n => reserveAxialUnitSpin z.1
      (reservePlaneE z.1) (reservePlaneF z.1) s odd z.2 i) := by
  have h := measurable_reserveAxialSpin_joint odd i
  have hk : Measurable (fun z : Space3 × Shell n => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hphase := measurable_reserveAxialPhase_joint (measurable_reservePlaneE.comp measurable_fst)
    (measurable_reservePlaneF.comp measurable_fst) hk s
  exact (hphase.mul (Complex.continuous_ofReal.measurable.comp h.norm).inv).smul h

private def reserveJointBandMass (C : Blocks M) (D : Set ℝ) (P : Space3) : ℝ :=
  (reserveAxialMeasure m).real (reserveAxialBand (c := c) C ϑ j m P D)

private theorem measurable_reserveJointBandMass (C : Blocks M) {D : Set ℝ} (hD : IsOpen D) :
    Measurable (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D) := by
  let G := {z : Space3 × Shell (m+4) | z.2 ∈ reserveAxialBand (c := c) C ϑ j m z.1 D}
  have hG : MeasurableSet G := (isOpen_reserveAxialBand_joint C hD).measurableSet
  have hm : Measurable (fun P : Space3 => ∫⁻ q, G.indicator 1 (P,q) ∂reserveAxialMeasure m) :=
    ((measurable_one.indicator hG).lintegral_prod_right' (ν := reserveAxialMeasure m))
  have he (P : Space3) : (∫⁻ q, G.indicator 1 (P,q) ∂reserveAxialMeasure m) =
      reserveAxialMeasure m (reserveAxialBand (c := c) C ϑ j m P D) := by
    change (∫⁻ q, (reserveAxialBand (c := c) C ϑ j m P D).indicator 1 q ∂reserveAxialMeasure m) = _
    exact lintegral_indicator_one (isOpen_reserveAxialBand C P hD).measurableSet
  change Measurable (fun P => (reserveAxialMeasure m (reserveAxialBand (c := c) C ϑ j m P D)).toReal)
  simpa only [he] using hm.ennreal_toReal

/-- The left lane uses even bands and the right lane uses odd bands. -/
def reserveHalfBandIndex (right : Bool) (l : ℕ) := 2*l + if right then 1 else 0

/-- The rest-column normalization at fixed momentum divides by the square
root of the band measure in the physical rest coordinates. -/
def reserveHalfAxialColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool)
    (s : ℤ) (odd : Bool) (l : ℕ) (P : Space3) (q : Shell (m+4)) : ReserveSpinSpace (m+4) :=
  let D := reserveAxialInterval (reserveHalfBandIndex right l)
  (Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P))⁻¹ •
    reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P D) P (reservePlaneE P) (reservePlaneF P) s odd q

/-- The full representatives in each half are jointly Borel in physical
spatial momentum and rest momenta, including the normalization. -/
theorem measurable_reserveHalfAxialColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool)
    (s : ℤ) (odd : Bool) (l : ℕ) :
    Measurable (fun z : Space3 × Shell (m+4) => reserveHalfAxialColumn (c := c) C ϑ j m right s odd l z.1 z.2) := by
  let D := reserveAxialInterval (reserveHalfBandIndex right l)
  have hD : IsOpen D := isOpen_Ioo
  have hband : MeasurableSet {z : Space3 × Shell (m+4) | z.2 ∈ unitShapes (m+4) ∩
      reserveAxialBand (c := c) C ϑ j m z.1 D} :=
    ((measurable_reserveUnitShapes _).preimage measurable_snd).inter
      (isOpen_reserveAxialBand_joint C hD).measurableSet
  have hraw : Measurable (fun z : Space3 × Shell (m+4) =>
      reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m z.1 D) z.1
        (reservePlaneE z.1) (reservePlaneF z.1) s odd z.2) := by
    unfold reserveAxialColumn
    exact (Finset.measurable_sum _ fun i _ => (measurable_reserveAxialUnitSpin_joint s odd i).ite
      ((isOpen_reserveIsLargest i).measurableSet.preimage measurable_snd) measurable_const).ite
      hband measurable_const
  have hm := (measurable_reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C hD).comp
    (measurable_fst : Measurable (Prod.fst : Space3 × Shell (m+4) → Space3))
  exact ((Real.continuous_sqrt.measurable.comp hm).inv).smul hraw

/-- Each jointly chosen axial sequence is orthonormal in the physical rest
measure at every eligible momentum. -/
theorem reserveHalfAxialColumn_orthonormal (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool)
    (P : Space3) (hP : eligible c M j P) :
    ∃ v : ℕ → ReserveAxialHilbert m, Orthonormal ℂ v ∧
      ∀ l, v l =ᵐ[reserveAxialMeasure m] reserveHalfAxialColumn (c := c) C ϑ j m right s odd l P := by
  let e := reservePlaneE P
  let f := reservePlaneF P
  have hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ := (reservePlaneFrame_spec hP.1).2.2.2
  let b := reserveHalfBandIndex right
  let D (l : ℕ) := reserveAxialInterval (b l)
  let w := reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd
  have hseq := reserveAxialBand_sequence (ϑ := ϑ) (m := m) C hP hfloor
  have hμ (l : ℕ) : 0 < reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C (D l) P := by
    simp only [reserveJointBandMass, measureReal_def]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [reserveAxialMeasure_apply (hseq.1 (b l)).1.measurableSet]
    exact (hseq.1 (b l)).2.ne'
  have hb : Function.Injective b := by
    intro u v h
    change 2*u + (if right then 1 else 0) = 2*v + (if right then 1 else 0) at h
    omega
  let t (l : ℕ) := (Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C (D l) P))⁻¹
  let v (l : ℕ) := t l • w (b l)
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro l
    have he : Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C (D l) P) =
        ‖w (b l)‖ := by
      change Real.sqrt ((reserveAxialMeasure m).real
        (reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval (b l)))) = ‖w (b l)‖
      rw [← reserveAxialBandVector_norm_sq (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd (b l),
        Real.sqrt_sq (norm_nonneg _)]
    have hp := Real.sqrt_pos.mpr (hμ l)
    dsimp only [v,t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), he,
      inv_mul_cancel₀ (he ▸ hp).ne']
  · intro l k hlk
    have he : ⟪w (b l),w (b k)⟫_ℂ = 0 := reserveAxialBandVector_inner_zero (c := c) (ϑ := ϑ)
      (j := j) (m := m) C P e f hplane s odd (hseq.2.1 (fun h => hlk (hb h)))
    change ⟪t l • w (b l), t k • w (b k)⟫_ℂ = 0
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right, he, mul_zero]
  · intro l
    exact (Lp.coeFn_smul (t l) (w (b l))).trans
      ((reserveAxialBandVector_ae C P e f hplane s odd (b l)).const_smul (t l))

/-- The jointly measurable representatives obey the same rest support,
scalar sign, Bose symmetry and physical axial transport as the bands. -/
theorem reserveHalfAxialColumn_properties (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool) (s : ℤ) (odd : Bool) (l : ℕ)
    (P : Space3) (hP : eligible c M j P) :
    let w := reserveHalfAxialColumn (c := c) C ϑ j m right s odd l P
    (∀ q ∉ reserveHalfShapes (c := c) C ϑ j m right P, w q = 0) ∧
    (∀ q, SpinScreened q (w q).ofLp) ∧
    (∀ q i (σ : Equiv.Perm (Fin (m+4))), (w (q ∘ σ)).ofLp (i ∘ σ) = (w q).ofLp i) ∧
    (∀ q i, reserveScalarSign i * (w q).ofLp i = (if odd then -1 else 1) * (w q).ofLp i) ∧
    ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz),
      (∀ x : Four, A.L x = (x.1, R x.2)) → R P = P →
      ∀ a b : ℝ, a^2 + b^2 = 1 →
        R (reservePlaneE P) = a • reservePlaneE P + b • reservePlaneF P →
        R (reservePlaneF P) = -b • reservePlaneE P + a • reservePlaneF P →
        ∀ q, (w (R ∘ q)).ofLp =
          (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) • transport A.L q (w q).ofLp := by
  let e := reservePlaneE P
  let f := reservePlaneF P
  let D := reserveAxialInterval (reserveHalfBandIndex right l)
  let α := (Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P))⁻¹
  let u := reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P D) P e f s odd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hn : q ∉ unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P D :=
      fun hs => hq (reserveHalfShapes_contains (c := c) (ϑ := ϑ) (m := m) C hP hfloor right l hs)
    change α • u q = 0
    rw [show u q = 0 from reserveAxialColumn_zero hn P e f s odd, smul_zero]
  · intro q
    exact spinScreened_const_mul (α : ℂ) (reserveAxialColumn_screen C P e f D s odd q)
  · intro q i σ
    change (α : ℂ) * (u (q ∘ σ)).ofLp (i ∘ σ) = (α : ℂ) * (u q).ofLp i
    exact congrArg ((α : ℂ) * ·) (reserveAxialColumn_perm (c := c) (ϑ := ϑ) (j := j) C P e f D s odd q i σ)
  · intro q i
    have h := reserveAxialColumn_parity (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f D s odd q i
    change reserveScalarSign i * ((α : ℂ) * (u q).ofLp i) =
      (if odd then -1 else 1) * ((α : ℂ) * (u q).ofLp i)
    rw [← mul_left_comm, h, mul_left_comm]
  · intro R A hA hRP a b hab ha hb q
    have hr := reserveAxialColumn_rotate (c := c) (ϑ := ϑ) (j := j) (m := m)
      C R A hA hRP e f a b hab ha hb D s odd q
    funext i
    change (α : ℂ) * (u (R ∘ q)).ofLp i =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) *
        transport A.L q (fun i => (α : ℂ) * (u q).ofLp i) i
    rw [transport_const_mul]
    have hi := congrFun hr i
    change (u (R ∘ q)).ofLp i =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) * transport A.L q (u q).ofLp i at hi
    rw [hi]
    ring

end QG.Scalar.Scattering
