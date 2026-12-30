import QG.Scalar.Measurements.NullFaces.Flux.SeedTraceRadial
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarPrimitive

/-! The literal odd, low and high reads on the same original affine clock. -/

noncomputable section

open Set Filter Matrix QG.ScalarModel
open QG.ScalarModel.Null (Completion Param Seed Duo ModeIndex Harmonics Profile angular
  radialMap movePoints Dlow)
open QG.Canonical.Null (Diamond φu c₁ lowW Bondi polarGauge NullData evenData
  polarB polarM polarProfile rawEven oddProfile)
open scoped Topology ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The original affine radial read, with zero extension off the
half-open marked interval. The odd read uses the unmoved data. -/
def seedPhysicalAffineRead (D : Diamond e b z) (H : Harmonics) (h v : Source)
    (Y : ModeIndex → ℝ → Duo) : Profile := by
  classical
  exact fun j t =>
    if t ∈ Ioc 0 D.B then
      let r := Function.invFunOn D.affine (Icc 0 D.rim) t
      if j.type = .odd then oddProfile D H h.1 j r
      else if 2 ≤ j.degree then
        (Y j r - (polarB D (angular j) r).mulVec
          (((polarM D (angular j) r)⁻¹).mulVec (seedPolarMomentum D (angular j) (Y j) r)))
          (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar
      else
        let y := fun s => rawEven D H v j s 1 / Real.sqrt c.hbar
        if j.degree = 0 then Dlow (fun s => s * φu D s) y r
        else Dlow (fun s => -lowW D s / c₁ D s) (Dlow (c₁ D) y) r
    else 0

private theorem seedPhysicalAffineRead_eval (D : Diamond e b z) (H : Harmonics) (h v : Source)
    (Y : ModeIndex → ℝ → Duo) (j : ModeIndex) {r : ℝ} (hr : r ∈ Ioc 0 D.rim) :
    seedPhysicalAffineRead D H h v Y j (D.affine r) =
      if j.type = .odd then oddProfile D H h.1 j r
      else if 2 ≤ j.degree then
        (Y j r - (polarB D (angular j) r).mulVec
          (((polarM D (angular j) r)⁻¹).mulVec (seedPolarMomentum D (angular j) (Y j) r)))
          (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar
      else
        let y := fun s => rawEven D H v j s 1 / Real.sqrt c.hbar
        if j.degree = 0 then Dlow (fun s => s * φu D s) y r
        else Dlow (fun s => -lowW D s / c₁ D s) (Dlow (c₁ D) y) r := by
  have h₀ : 0 ∈ Icc 0 D.rim := ⟨le_rfl,hr.1.le.trans hr.2⟩
  have hR : D.rim ∈ Icc 0 D.rim := ⟨hr.1.le.trans hr.2,le_rfl⟩
  have hR' := Ioc_subset_Icc_self hr
  have hMono := D.affineClock.2.1
  have hPos := hMono h₀ hR' hr.1
  have hUpper := hMono.monotoneOn hR' hR hr.2
  rw [D.ends.1] at hPos
  rw [D.ends.2.1] at hUpper
  have hAff : D.affine r ∈ Ioc 0 D.B := ⟨hPos,hUpper⟩
  simp only [seedPhysicalAffineRead,ite_eq_left hAff,hMono.injOn.leftInvOn_invFunOn hR']

theorem seedPhysicalAffineRead_zero_off (D : Diamond e b z) (H : Harmonics) (h v : Source)
    (Y : ModeIndex → ℝ → Duo) (j : ModeIndex) {t : ℝ} (ht : t ∉ Ioc 0 D.B) :
    seedPhysicalAffineRead D H h v Y j t = 0 := by
  simp only [seedPhysicalAffineRead,ite_eq_right ht]

/-- The affine formula uses the supplied displacement, with the high polar
primitive built from the same normalized even read. -/
theorem SeedDiamondRawInputs.physicalAffineRead_of_bondiMove
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {h : Source} {ξ : Four → Four} {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ},
      let v := movePoints D.g D.field h ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) →
      (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) →
      ∀ H : Harmonics,
        let Y := fun j => seedTraceRawEven P K E H j
        let F := seedPhysicalAffineRead D H h v Y
        NullData D H true h F ∧
        (∀ j t, t ∉ Ioc 0 D.B → F j t = 0) ∧
        ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
          ContDiffAt ℝ m (Y j) r ∧
          ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
          ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D h ξ K E v hGauge hBondi hK hMetric hE hScalar H Y F
  have hY (j : ModeIndex) (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
      ContDiffAt ℝ m (Y j) r := P.traceRawEven_smoothAt hK hE H j hr m
  have hN (j : ModeIndex) := P.physicalPolarMomentum hχ hz (angular j) (Y j) (hY j)
  refine ⟨⟨?_,ξ,hGauge,hBondi,?_⟩,?_,?_⟩
  · intro j hj r hr
    rw [show F j (D.affine r) = seedPhysicalAffineRead D H h v Y j (D.affine r) from rfl,
      seedPhysicalAffineRead_eval D H h v Y j hr, ite_eq_left hj]
  · intro j hj
    by_cases hdeg : 2 ≤ j.degree
    · simp only [ite_eq_left hdeg]
      obtain ⟨_,_,hZero,hCont,hODE⟩ := hN j
      let N := seedPolarMomentum D (angular j) (Y j)
      refine ⟨N,hZero,hCont,?_⟩
      intro r hr
      have hLoc : Y j =ᶠ[𝓝 r] rawEven D H v j :=
        P.traceRawEven_agrees hχ hz v K E hMetric hScalar H j hr
      refine ⟨?_,?_⟩
      · rw [← hLoc.deriv_eq]
        exact hODE r hr
      · rw [show F j (D.affine r) = seedPhysicalAffineRead D H h v Y j (D.affine r) from rfl,
          seedPhysicalAffineRead_eval D H h v Y j hr,ite_eq_right hj,ite_eq_left hdeg,hLoc.eq_of_nhds]
    · simp only [ite_eq_right hdeg]
      intro r hr
      rw [show F j (D.affine r) = seedPhysicalAffineRead D H h v Y j (D.affine r) from rfl,
        seedPhysicalAffineRead_eval D H h v Y j hr,ite_eq_right hj,ite_eq_right hdeg]
      split <;> rfl
  · exact fun j t ht => seedPhysicalAffineRead_zero_off D H h v Y j ht
  · exact fun j r hr m => ⟨hY j r hr m,(hN j).1 r hr m,(hN j).2.1 r hr m⟩

/-- For the same signed Green pair and the same Bondi displacement and
tensor coefficient, every harmonic system has the explicit affine read.
The statement retains the normalized raw data and momentum germs. -/
theorem SeedDiamondRawInputs.signedGreen_physicalAffineRead
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ),
        let h := A-R
        let v := movePoints D.g D.field h ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) ∧
        (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) ∧
        ∀ H : Harmonics,
          let Y := fun j => seedTraceRawEven P K E H j
          let F := seedPhysicalAffineRead D H h v Y
          NullData D H true h F ∧
          (∀ j t, t ∉ Ioc 0 D.B → F j t = 0) ∧
          ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
            ContDiffAt ℝ m (Y j) r ∧
            ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
            ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D J R A hR hA
  obtain ⟨ξ,K,hGauge,hBondi,hK,hMetric⟩ := P.signedGreen_bondiMove hχ hz hR hA
  obtain ⟨E,hE,hScalar⟩ := P.traceScalarExtension hχ hz hR hA hGauge
  exact ⟨ξ,K,E,hGauge,hBondi,hK,hMetric,hE,hScalar,
    P.physicalAffineRead_of_bondiMove hχ hz hGauge hBondi hK hMetric hE hScalar⟩

end QG.Scalar.Laboratory
