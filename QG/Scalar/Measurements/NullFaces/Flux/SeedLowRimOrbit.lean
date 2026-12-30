import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimShiftJets
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal

/-! The scalar and momentum of the low residual orbit on the original rim. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Duo Harmonics ModeIndex angular
  movePoints radialMap readScalar)
open QG.Canonical.Null (Bondi completeIn polarGauge polarB polarC polarG polarM rawEven φr φu)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatRicci_readScalar_linear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows
open private seedPolarLie_quotientLinear seedPolarLie_sectionDeriv from
  QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimRaw
open private SeedDiamondRawInputs.rimBackgroundJets from
  QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum
open private lowRim_polarA_zero from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem SeedDiamondRawInputs.signedGreen_lowRimRaw
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := ScalarModel.Null.movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      let X := P.polarLieCoordinate ξ
      let a : QuotientPoint := (0,D.rim)
      rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec
        ![seedPolarLieY H j X a,seedPolarLieAlpha H j X a] := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj X a
  let r := D.rim
  have hCollar := (P.signedGreen_rimLie hχ hz hJ hR hA ξ).self_of_nhds
  have ha : a ∈ D.patch := hCollar.1
  have hBg := (P.signedGreen_lowRimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j).self_of_nhds
  have hξ (n : Angle) := hGauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1 (fun n => hξ n) n
  have hφ := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt_one
  have hφr : fderiv ℝ D.φ a (0,1) = φr D r := (seedPolarLie_sectionDeriv hφ).2
  have hφu : fderiv ℝ D.φ a (1,0) = φu D r := (seedPolarLie_sectionDeriv hφ).1
  have hPoint (n : Angle) : v.2 (radialMap D.q a n.val) =
      φu D r*(X (a,n.val)).1.1 + φr D r*(X (a,n.val)).1.2 := by
    rw [show v.2 (radialMap D.q a n.val) = _ from (hCollar.2 n).2,
      P.polarLieScalar_variation hχ hz (p := (a,n.val)) ha (mem_sphere_zero_iff_norm.mp n.property) ξ]
    change fderiv ℝ D.φ a (X (a,n.val)).1 = _
    rw [seedPolarLie_quotientLinear,hφr,hφu]
    ring
  have hα (n : Angle) : ContinuousAt (fun y => (X (a,y)).1.1) n.val :=
    ((hX n).fst.fst.continuousAt.comp (f := fun y : Space3 => (a,y))
      (continuous_const.prodMk continuous_id).continuousAt)
  have hβ (n : Angle) : ContinuousAt (fun y => (X (a,y)).1.2) n.val :=
    ((hX n).fst.snd.continuousAt.comp (f := fun y : Space3 => (a,y))
      (continuous_const.prodMk continuous_id).continuousAt)
  have hRead := flatRicci_readScalar_linear H j hα hβ (φu D r) (φr D r)
  have hScalar : readScalar H j (fun n => v.2 (radialMap D.q a n)) =
      φu D r*seedPolarLieAlpha H j X a + φr D r*seedPolarLieBeta H j X a := by
    refine Eq.trans ?_ hRead
    unfold readScalar
    exact integral_congr_ae (.of_forall fun n => congrArg (· * H.atMode j n.val) (hPoint n))
  apply funext
  rw [Fin.forall_fin_two]
  constructor
  · have hA := lowRim_polarA_zero (c := c) j hj
    simp [rawEven,hA,a,X,polarB,polarC,polarG,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change r * readScalar H j (fun n => v.2 (radialMap D.q a n)) = _
    rw [hScalar]
    have hBeta : seedPolarLieBeta H j X a = angular j*r*seedPolarLieY H j X a/2 := hBg.2.2.2
    rw [hBeta]
    simp [polarB,polarC,polarG,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring

/-- The signed zero germ forces both raw even data and local momentum to
lie in the residual orbit of the very same Bondi displacement. -/
theorem SeedDiamondRawInputs.signedGreen_lowRimOrbit_explicit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      let X := P.polarLieCoordinate ξ
      let p : QuotientPoint := (0,D.rim)
      let q : Duo := ![seedPolarLieY H j X p,seedPolarLieAlpha H j X p]
      rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec q ∧
        seedProjectedMomentum D H j v D.rim = (polarM D (angular j) D.rim).mulVec q := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj
  dsimp only
  let r := D.rim
  let p : QuotientPoint := (0,r)
  let X := P.polarLieCoordinate ξ
  let α := seedPolarLieAlpha H j X
  let β := seedPolarLieBeta H j X
  let y := seedPolarLieY H j X
  let a := angular j
  let k := P.fields.k p
  let V := P.fields.V p
  let d := V/r
  let m := k/r^2
  let ku := fderiv ℝ P.fields.k p (1,0)
  let kr := c.gamma/4*r*k*(φr D r)^2
  let g := r*φu D r
  let Vu := ku/k*V+c.gamma/2*g*(g-V*φr D r)
  let αu := fderiv ℝ α p (1,0)
  let yu := fderiv ℝ y p (1,0)
  let β₀ := a*r*y p/2
  let βr := a/2*(y p+r*m*α p)
  let βu := a*r*yu/2
  have hr : 0 < r := P.rim_pos
  have hp : p ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc ⟨hr.le,le_rfl⟩⟩
  have hk : D.k p ≠ 0 := (P.fields.k_pos p hp).ne'
  have hRaw := P.signedGreen_lowRimRaw hχ hz hJ hR hA hGauge hBondi H j hj
  refine ⟨hRaw,?_⟩
  have hβ : β p = β₀ :=
    (P.signedGreen_lowRimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j).self_of_nhds.2.2.2
  obtain ⟨hkr,hmr,hmu,hdr,hdu⟩ := SeedDiamondRawInputs.rimBackgroundJets P hχ hz
  obtain ⟨hβr,hβu,hShift⟩ :
      (fderiv ℝ β p (0,1) = βr) ∧ (fderiv ℝ β p (1,0) = βu) ∧
      (a ≠ 0 → HasDerivAt (seedProjectedShift D H j v.1)
        (-(fderiv ℝ (fun q : QuotientPoint => P.fields.k q/q.2^2) p (1,0)*α p+m*αu) +
          fderiv ℝ (fun q : QuotientPoint => P.fields.k q/q.2^2) p (0,1)*(d*α p+β p) +
          m*(fderiv ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p (0,1)*α p+βr)) r) := by
    by_cases ha : a = 0
    · have hEq : β =ᶠ[𝓝 p] 0 :=
        (P.signedGreen_lowRimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j).mono
          fun q hq => by
            have h : β q = a*q.2*y q/2 := hq.2.2.2
            simpa [ha] using h
      have hZero : fderiv ℝ β p = 0 := by rw [hEq.fderiv_eq]; simp
      refine ⟨?_,?_,fun h => (h ha).elim⟩
      · simp [hZero,βr,ha]
      · simp [hZero,βu,ha]
    · obtain ⟨hR,hU,hDeriv⟩ := P.signedGreen_lowRimShiftJets hχ hz hJ hR hA hGauge hBondi H j ha
      exact ⟨hR,hU,fun _ => hDeriv⟩
  obtain ⟨hL,hClock⟩ := P.signedGreen_rimLapseClock hχ hz hJ hR hA hGauge hBondi H j
  change fderiv ℝ β p (0,1) = βr at hβr
  change fderiv ℝ β p (1,0) = βu at hβu
  change seedProjectedLapse D H j v.1 r =
    αu+fderiv ℝ β p (0,1)+(ku*α p+fderiv ℝ P.fields.k p (0,1)*β p)/k at hL
  change seedProjectedClock D H j v.1 r = r *
    (fderiv ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p (1,0)*α p +
      fderiv ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p (0,1)*β p +
      d*αu+2*fderiv ℝ β p (1,0)-d*fderiv ℝ β p (0,1)) at hClock
  rw [hβr,hkr,hβ] at hL
  rw [hβr,hβu,hdu,hdr,hβ] at hClock
  have hFormula := seedPolarLie_momentum D (a := a) (r := r) hr hk (y p) (α p) yu αu ku
  dsimp only [seedProjectedMomentum]
  rw [hRaw,hL,hClock,mul_assoc (2 : ℝ) D.rim (φu D D.rim)]
  by_cases ha : a = 0
  · have ha' : angular j = 0 := ha
    have h₀ : β₀ = 0 := by simp [β₀,ha]
    have hr₀ : βr = 0 := by simp [βr,ha]
    have hu₀ : βu = 0 := by simp [βu,ha]
    rw [h₀,hr₀,hu₀]
    simp only [ha,ha',zero_div,zero_mul,mul_zero,sub_zero,add_zero,zero_add] at hFormula ⊢
    exact hFormula
  have hU : seedProjectedShift D H j v.1 r = -yu+m*(d*α p+β₀) := by
    have h := (P.signedGreen_lowRimShift hχ hz hJ hR hA hGauge H j ha).self_of_nhds
    change _ = -yu+m*(d*α p+β p) at h
    rwa [hβ] at h
  have hU' := (hShift ha).deriv
  rw [hmu,hmr,hdr,hβ] at hU'
  rw [hU,hU']
  exact hFormula

/-- The signed zero germ forces both raw even data and local momentum to
lie in the residual orbit of the very same Bondi displacement. -/
theorem SeedDiamondRawInputs.signedGreen_lowRimOrbit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      ∃ q : Duo, rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec q ∧
        seedProjectedMomentum D H j v D.rim = (polarM D (angular j) D.rim).mulVec q := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj
  exact ⟨_,P.signedGreen_lowRimOrbit_explicit hχ hz hJ hR hA hGauge hBondi H j hj⟩

end QG.Scalar.Laboratory
