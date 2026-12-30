import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal
import QG.Scalar.Measurements.NullFaces.Flux.VacuumRead

/-! Vacuum endpoint and cone comparison for the original signed affine read. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Duo Harmonics ModeIndex angular Dlow radialMap movePoints)
open QG.Canonical.Null (Diamond Bondi completeIn polarGauge polarProfile rawEven oddProfile NullData φr φu c₁)
open QG.Scalar.Measurements.Stations (vacuumRead vacuumRead_even vacuumRead_zero_collar)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
open private seedPolarMomentum_unique from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

private theorem vacuumEnergy_scalar_derivs (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ r ∈ Ioc 0 D.rim, φr D r = 0 ∧ φu D r = 0 := by
  intro D r hr
  obtain ⟨δ,hδ,_,hVac,_⟩ := P.vacuum_incoming
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hS := P.arc (Ioc_subset_Icc_self hr)
  have hRad : (fun s => D.φ (0,s)) =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [(P.open_s.inter isOpen_Ioi).mem_nhds ⟨hS,hr.1⟩] with s hs
    exact (hVac 0 h0 s hs.1 hs.2.le).2.2.2
  have hDate : (fun u => D.φ (u,r)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with u hu
    exact (hVac u hu r hS hr.1.le).2.2.2
  exact ⟨hRad.deriv_eq.trans (deriv_const r 0),hDate.deriv_eq.trans (deriv_const 0 0)⟩

private theorem vacuumEnergy_low_read (P : SeedDiamondRawInputs e 0 τ b)
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ (H : Harmonics) (h v : Source) (Y : ModeIndex → ℝ → Duo)
      (j : ModeIndex), j.type ≠ .odd → j.degree < 2 → ∀ r ∈ Ioc 0 D.rim,
        seedPhysicalAffineRead D H h v Y j (D.affine r) = rawEven D H v j r 1 / Real.sqrt c.hbar := by
  intro D H h v Y j ho hj r hr
  obtain ⟨hRad,hDate⟩ := vacuumEnergy_scalar_derivs P hχ hz r hr
  change φr D r = 0 at hRad
  change φu D r = 0 at hDate
  have hC : c₁ D r = 0 := by simp [c₁,hRad]
  rw [seedPhysicalAffineRead_eval D H h v Y j hr,ite_eq_right ho,ite_eq_right (not_le.mpr hj)]
  split
  · simp [Dlow,hDate]
  · simp [Dlow,hC]

private theorem vacuumEnergy_polarProfile_eq {D : Diamond e b 0} {H : Harmonics}
    {v : Source} {j : ModeIndex} {f g : ℝ → ℝ} (hf : polarProfile D H v j f)
    (hg : polarProfile D H v j g) :
    ∀ r ∈ Ioc 0 D.rim, f (D.affine r) = g (D.affine r) := by
  obtain ⟨N,hN₀,hN,hF⟩ := hf
  obtain ⟨M,hM₀,hM,hG⟩ := hg
  have hNM := seedPolarMomentum_unique (hN₀.trans hM₀.symm) hN hM
    (fun r hr => (hF r hr).1) (fun r hr => (hG r hr).1)
  intro r hr
  rw [(hF r hr).2,(hG r hr).2,hNM hr]

/-- The vacuum uses the same signed Green pair, displacement, radial primitive and affine
read as the certified construction. Its restriction agrees with the vacuum Volterra read. -/
theorem SeedDiamondRawInputs.signedGreen_vacuum_physicalAffineRead_zero_off_open_of_move
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        let Y := seedTraceRawEven P V.K V.E H
        let F := V.read H
        NullData D H false (A-R) F ∧
        (∀ j t, t ∉ Ioo 0 D.B → F j t = 0) ∧
        (∀ j r, r ∈ Ioc 0 D.rim → F j (D.affine r) =
          vacuumRead D H (A-R) (movePoints D.g D.field (A-R) V.ξ) j (D.affine r)) ∧
        ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
          ContDiffAt ℝ m (Y j) r ∧
          ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
          ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D hD J R A hJ hR hA V H Y F
  have hRead := P.signedGreen_physicalAffineRead_rim_of_move hχ hz hD hJ hR hA V
  obtain ⟨hData,hOff,hRimHigh,hSmooth⟩ := hRead H
  let v := movePoints D.g D.field (A-R) V.ξ
  have hVac := P.vacuum_face hχ hz
  have hEven := vacuumRead_even P hχ hz hR hA V.gauge H
  have hAffine (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : D.affine r = r :=
    (hVac.incoming r (hVac.rim ▸ Ioc_subset_Icc_self hr)).2.2.2.2
  have hHigh (j : ModeIndex) (ho : j.type ≠ .odd) (hj : 2 ≤ j.degree) :
      polarProfile D H v j (F j) := by
    obtain ⟨_,_,hZero,hCont,hODE⟩ :=
      P.physicalPolarMomentum hχ hz (angular j) (Y j) (fun r hr m => (hSmooth j r hr m).1)
    refine ⟨seedPolarMomentum D (angular j) (Y j),hZero,hCont,?_⟩
    intro r hr
    have hAgree : Y j =ᶠ[𝓝 r] rawEven D H v j :=
      P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j hr
    refine ⟨?_,?_⟩
    · rw [← hAgree.deriv_eq]
      exact hODE r hr
    · change seedPhysicalAffineRead D H (A-R) v Y j (D.affine r) = _
      rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr,ite_eq_right ho,ite_eq_left hj,
        hAgree.eq_of_nhds]
  have hCompare (j : ModeIndex) (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :
      F j (D.affine r) = vacuumRead D H (A-R) v j (D.affine r) := by
    by_cases ho : j.type = .odd
    · have hOdd : F j (D.affine r) = oddProfile D H (A-R).1 j r := hData.1 j ho r hr
      rw [hOdd]
      simp only [vacuumRead,ite_eq_left ho,hAffine r hr]
    by_cases hj : 2 ≤ j.degree
    · have hTarget := hEven j ho
      rw [ite_eq_left hj] at hTarget
      exact vacuumEnergy_polarProfile_eq (hHigh j ho hj) hTarget r hr
    have hp : j.type ≠ .polar := fun hp => hj (j.high (by rw [hp]; decide))
    have hLow : F j (D.affine r) = rawEven D H v j r 1 / Real.sqrt c.hbar :=
      vacuumEnergy_low_read P hχ hz H (A-R) v Y j ho (Nat.lt_of_not_ge hj) r hr
    simpa only [vacuumRead,ite_eq_right ho,ite_eq_right hp,hAffine r hr] using hLow
  refine ⟨⟨hData.1,V.ξ,V.gauge,V.bondi,?_⟩,?_,hCompare,hSmooth⟩
  · intro j ho
    by_cases hj : 2 ≤ j.degree
    · simpa only [ite_eq_left hj] using hHigh j ho hj
    · simp only [ite_eq_right hj]
      exact vacuumEnergy_low_read P hχ hz H (A-R) v Y j ho (Nat.lt_of_not_ge hj)
  · intro j t ht
    by_cases hB : t = D.B
    · subst t
      by_cases hp : j.type = .polar
      · exact hRimHigh j (by rw [hp]; decide) (j.high (by rw [hp]; decide))
      · have hRim : D.rim ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
        have hEq := hCompare j D.rim hRim
        rw [D.ends.2.1] at hEq
        exact hEq.trans ((vacuumRead_zero_collar P hχ hz hJ hR hA).self_of_nhds V.ξ H j hp)
    · exact hOff j t fun ht' => ht ⟨ht'.1,lt_of_le_of_ne ht'.2 hB⟩

/-- The vacuum uses the same signed Green pair, displacement, radial primitive and affine
read as the certified construction. Its restriction agrees with the vacuum Volterra read. -/
theorem SeedDiamondRawInputs.signedGreen_vacuum_physicalAffineRead_zero_off_open
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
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
          NullData D H false h F ∧
          (∀ j t, t ∉ Ioo 0 D.B → F j t = 0) ∧
          (∀ j r, r ∈ Ioc 0 D.rim → F j (D.affine r) = vacuumRead D H h v j (D.affine r)) ∧
          ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
            ContDiffAt ℝ m (Y j) r ∧
            ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
            ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D hD J R A hJ hR hA
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  exact ⟨V.ξ,V.K,V.E,V.gauge,V.bondi,V.metricSmooth,V.metric,V.onCut,V.scalar,
    P.signedGreen_vacuum_physicalAffineRead_zero_off_open_of_move hχ hz hD hJ hR hA V⟩

end QG.Scalar.Laboratory
