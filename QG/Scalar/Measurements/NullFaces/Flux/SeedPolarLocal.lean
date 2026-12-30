import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocalTip
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarRead

/-! The local momentum is the normalized primitive on the same marked cut. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular movePoints)
open QG.Canonical.Null (Diamond Bondi polarGauge polarB polarJ rawEven)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatPolar_eq_of_deriv_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarRead

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedTraceRadiusMean_agrees {m : ℕ} {f g : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (he : EqOn f g (Ioc 0 r)) :
    seedTraceRadiusMean m f r = seedTraceRadiusMean m g r := by
  unfold seedTraceRadiusMean flatFaceRayMean
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have htr : t*r ∈ Ioc 0 r := ⟨mul_pos ht.1 hr,
    (mul_le_mul_of_nonneg_right ht.2 hr.le).trans_eq (one_mul r)⟩
  change t^m • f (t*r) = t^m • g (t*r)
  rw [he htr]

/-- Changing the continuation away from the positive physical ray has no
effect on the normalized primitive. -/
theorem seedPolarMomentum_eqOn (D : Diamond e b z) (a : ℝ) {Y Z : ℝ → Duo}
    (he : ∀ r ∈ Ioc 0 D.rim, deriv Y r = deriv Z r) :
    EqOn (seedPolarMomentum D a Y) (seedPolarMomentum D a Z) (Icc 0 D.rim) := by
  have hFirst : EqOn (seedPolarFirstCore D a Y) (seedPolarFirstCore D a Z) (Ioc 0 D.rim) := by
    intro r hr
    apply seedTraceRadiusMean_agrees hr.1
    intro s hs
    unfold seedPolarFirstForce
    rw [he s ⟨hs.1,hs.2.trans hr.2⟩]
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h0 | hpos
  · subst r
    ext i
    fin_cases i <;> simp [seedPolarMomentum]
  have hs := hFirst (show r ∈ Ioc 0 D.rim from ⟨hpos,hr.2⟩)
  ext i
  fin_cases i
  · change r^2*seedPolarFirstCore D a Y r = r^2*seedPolarFirstCore D a Z r
    rw [hs]
  · change r*seedTraceRadiusMean 0 (seedPolarSecondForce D a Y) r =
      r*seedTraceRadiusMean 0 (seedPolarSecondForce D a Z) r
    congr 1
    apply seedTraceRadiusMean_agrees hpos
    intro s hs
    have hsr : s ∈ Ioc 0 D.rim := ⟨hs.1,hs.2.trans hr.2⟩
    unfold seedPolarSecondForce
    rw [he s hsr,hFirst hsr]

private theorem seedPolarMomentum_unique {D : Diamond e b z} {a : ℝ} {Y N M : ℝ → Duo}
    (h0 : N 0 = M 0) (hN : ContinuousWithinAt N (Ici 0) 0) (hM : ContinuousWithinAt M (Ici 0) 0)
    (hNd : ∀ r ∈ Ioc 0 D.rim, HasDerivAt N
      ((2 : ℝ) • (polarB D a r).transpose.mulVec (deriv Y r) -
        (polarJ D r).transpose.mulVec (N r)) r)
    (hMd : ∀ r ∈ Ioc 0 D.rim, HasDerivAt M
      ((2 : ℝ) • (polarB D a r).transpose.mulVec (deriv Y r) -
        (polarJ D r).transpose.mulVec (M r)) r) : EqOn N M (Ioc 0 D.rim) := by
  have hN₀ := (continuousWithinAt_pi.mp hN) 0
  have hM₀ := (continuousWithinAt_pi.mp hM) 0
  have hN₁ := (continuousWithinAt_pi.mp hN) 1
  have hM₁ := (continuousWithinAt_pi.mp hM) 1
  have hN' r hr i := hasDerivAt_pi.mp (hNd r hr) i
  have hM' r hr i := hasDerivAt_pi.mp (hMd r hr) i
  have hFirst : EqOn (fun r => N r 0) (fun r => M r 0) (Ioc 0 D.rim) := by
    refine flatPolar_eq_of_deriv_eq (congrFun h0 0) hN₀ hM₀
      (w := fun r => (2 : ℝ) * ((polarB D a r).transpose.mulVec (deriv Y r)) 0) ?_ ?_
    · intro r hr
      simpa [polarJ] using hN' r hr 0
    · intro r hr
      simpa [polarJ] using hM' r hr 0
  have hSecond : EqOn (fun r => N r 1) (fun r => M r 1) (Ioc 0 D.rim) := by
    refine flatPolar_eq_of_deriv_eq (congrFun h0 1) hN₁ hM₁
      (w := fun r => (2 : ℝ) * ((polarB D a r).transpose.mulVec (deriv Y r)) 1 -
        D.k (0,r)/r^2*N r 0) ?_ ?_
    · intro r hr
      simpa [polarJ] using hN' r hr 1
    · intro r hr
      simpa [polarJ,← hFirst hr] using hM' r hr 1
  intro r hr
  ext i
  fin_cases i
  · exact hFirst hr
  · exact hSecond hr

/-- The finite-jet expression agrees on the closed marked interval with
the normalized primitive of the literal raw even data. A signed smooth
representative of the latter is supplied by the affine trace construction. -/
theorem SeedDiamondRawInputs.signedGreen_projectedMomentum_eq_primitive
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
        ∀ {Y : ℝ → Duo}, (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v j) →
        EqOn (seedProjectedMomentum D H j v)
          (seedPolarMomentum D (angular j) (rawEven D H v j)) (Icc 0 D.rim) := by
  intro D J R A hR hA ξ v hGauge hBondi H j ha Y hY hGerm
  let N := seedProjectedMomentum D H j v
  let M := seedPolarMomentum D (angular j) Y
  obtain ⟨hN0,hN⟩ := P.projectedMomentum_vertex hχ hz hGauge H j
    (hY 0 ⟨le_rfl,P.rim_pos.le⟩ 0).continuousAt (fun r hr => (hGerm r hr).eq_of_nhds)
  obtain ⟨_,_,hM0,hM,hMd⟩ := P.physicalPolarMomentum hχ hz (angular j) Y hY
  have hEq : EqOn N M (Ioc 0 D.rim) := by
    refine seedPolarMomentum_unique (Y := rawEven D H v j) (hN0.trans hM0.symm) hN hM
      (fun r hr => P.signedGreen_projectedMomentum hχ hz hR hA hGauge hBondi H j ha hr) ?_
    intro r hr
    rw [← (hGerm r hr).deriv_eq]
    exact hMd r hr
  have hExt := seedPolarMomentum_eqOn D (angular j) (fun r hr => (hGerm r hr).deriv_eq)
  intro r hr
  refine Eq.trans ?_ (hExt hr)
  rcases eq_or_lt_of_le hr.1 with he | hpos
  · subst r
    exact hN0.trans hM0.symm
  · exact hEq ⟨hpos,hr.2⟩

/-- Use the actual common Bondi displacement and its existing normalized
Cartesian tensor coefficient. This gives the local formula and its
normalization on the same cut and with the same raw data as the affine read. -/
theorem SeedDiamondRawInputs.signedGreen_localPolarMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ ξ : Four → Four, let v := movePoints D.g D.field (A-R) ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
          let N := seedProjectedMomentum D H j v
          N 0 = 0 ∧ ContinuousWithinAt N (Ici 0) 0 ∧
          EqOn N (seedPolarMomentum D (angular j) (rawEven D H v j)) (Icc 0 D.rim) ∧
          ∀ r ∈ Ioc 0 D.rim, HasDerivAt N
            ((2 : ℝ) • (polarB D (angular j) r).transpose.mulVec (deriv (rawEven D H v j) r) -
              (polarJ D r).transpose.mulVec (N r)) r := by
  intro D J R A hR hA
  obtain ⟨ξ,K,hGauge,hBondi,hK,hMetric⟩ := P.signedGreen_bondiMove hχ hz hR hA
  obtain ⟨E,hE,hScalar⟩ := P.traceScalarExtension hχ hz hR hA hGauge
  refine ⟨ξ,hGauge,hBondi,?_⟩
  intro H j ha N
  let Y := seedTraceRawEven P K E H j
  have hY (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m Y r :=
    P.traceRawEven_smoothAt hK hE H j hr m
  have hG (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :=
    P.traceRawEven_agrees hχ hz _ K E hMetric hScalar H j hr
  obtain ⟨hN0,hN⟩ := P.projectedMomentum_vertex hχ hz hGauge H j
    (hY 0 ⟨le_rfl,P.rim_pos.le⟩ 0).continuousAt (fun r hr => (hG r hr).eq_of_nhds)
  exact ⟨hN0,hN,
    P.signedGreen_projectedMomentum_eq_primitive hχ hz hR hA hGauge hBondi H j ha hY hG,
    fun r hr => P.signedGreen_projectedMomentum hχ hz hR hA hGauge hBondi H j ha hr⟩

end QG.Scalar.Laboratory
