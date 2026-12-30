import QG.Scalar.Dynamics.Radiation.ThinShells.SharpMounted
import QG.Scalar.Measurements.Laboratory.MotionFactor

/-! Sharp returns with the laboratory exchange as placement on the marked table. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open Canonical.RadialDelay (UpperMesh)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Measurements.Laboratory
open private sharpReturns_of_late_guards from QG.Scalar.Dynamics.Radiation.ThinShells.SharpMounted

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V I : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table W N)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

/-- Recover the calibrated product from the projections returned by
the signed upper-frame construction. This equality transports both
the plan and the operating record along with the field. -/
theorem laboratory_factors (F : FactorFamily (elementaryBoundary c))
    (hp : F.particle = cal.particle)
    (hr : F.radial = RadialRegistration.factor S.core rad)
    (hz : F.regular = Z.regular Q)
    (hb : F.binding = QG.Scalar.Binding.PrivateBinding.bind T)
    (hc : F.clockRotation.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (ho : F.occupied.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (he : F.emission.map = LinearIsometryEquiv.refl ℂ completedHilbert.E) :
    F = (calibratedPrincipal S cal rad (Z.regular Q) F.placement).extend
      (QG.Scalar.Binding.PrivateBinding.bind T) F.clockRotation F.clockRotation F.clockRotation := by
  have same {X Y : FactorMap (elementaryBoundary c)} (h : X.map = Y.map) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  change F = ⟨cal.particle, RadialRegistration.factor S.core rad, Z.regular Q, F.placement,
    QG.Scalar.Binding.PrivateBinding.bind T, F.clockRotation, F.clockRotation, F.clockRotation⟩
  rw [← hp, ← hr, ← hz, ← hb]
  exact congrArg₂ (fun X Y => { F with occupied := X, emission := Y })
    (same (ho.trans hc.symm)) (same (he.trans hc.symm))

/-- The exact inverse order of the swap admits every positive loss used at sharp return and at the two response insertions. -/
theorem laboratory_reverse {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    {mesh : UpperMesh} (bins : ∀ j, lab.start ≤ j → Bins mesh j)
    (hV : V.map = (lab.factor bins).map) :
    ∀ t η, 0 < t → 0 < η →
      PowerOrderOn (base c).F.energy V.map.symm univ (t+η) t := by
  intro t η ht hη
  rw [hV]
  obtain ⟨C, hC, hOrder⟩ := ((lab.motion_swap bins).powers t ht.le).2
  refine ⟨C, hC, ?_⟩
  intro v hv w hw
  obtain ⟨z, hz, hzw⟩ := powerMono (p := t) (elementaryBoundary c).free.positive
    (le_add_of_nonneg_right hη.le) hw
  obtain ⟨u, hu, huz⟩ := hOrder v hv z hz
  exact ⟨u, hu, huz.trans (mul_le_mul_of_nonneg_left hzw hC)⟩

/-- The marked binding has sharp returns with the measured exchange as placement
and identity clock rotation, occupation and emission. -/
theorem sharp_returns_laboratory
    (hI : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    {edge K : ℝ} (bands : RegisteredSplitting.OuterBands c edge K Q.map)
    (regular : RegisteredHead.OnStrips (base c) N (Z.regular Q).map)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂) {mesh : UpperMesh}
    (bins : ∀ j, lab.start ≤ j → Bins mesh j)
    (hV : V.map = (lab.factor bins).map) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    Canonical.SharpReturns (D.field F p o) (D.background F p o) := by
  have hId (v : completedHilbert.E) : I.map v = v := congrArg (fun U => U v) hI
  have hInv (v : completedHilbert.E) : I.map.symm v = v := congrArg (fun U => U.symm v) hI
  have strips : RegisteredHead.OnStrips (base c) N V.map := by
    rw [hV]
    exact lab.motion_strips bins N
  have reverse := laboratory_reverse V lab bins hV
  refine sharpReturns_of_late_guards S cal rad Z Q V m k ps G D
    (T := T) I I I bands reverse ?_
  intro P F p o x f R
  have hFixed (v : completedHilbert.E) :
      F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.emission.map (T.fixed.fixed v) = T.fixed.fixed v :=
    ⟨hId _, hId _, hId _⟩
  obtain ⟨_, _, _, K₁, _, bind, _⟩ :=
    Marked.restrictedBinding T F p o R rfl hFixed strips regular D.positive D.chart
  let M := QG.Scalar.Binding.FixedCompression.assignment _ K₁
  refine ⟨_, _, M, ?_⟩
  intro δ hδ
  obtain ⟨N₀, hTable⟩ := sharpReturn_annularTable_annihilation M (e := 1) hδ
  refine ⟨max N₀ 7, ?_⟩
  intro v hv
  have hCount : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n := by
    intro n
    filter_upwards [hv n] with k hk σ hσ
    have hSeven : (7 : ℝ) ≤ n := (le_max_right _ _).trans (hk σ hσ).1
    have hSevenNat : 7 ≤ n := by exact_mod_cast hSeven
    exact hSevenNat
  have hP : ∀ side, M.P side v = 0 := by
    apply hTable
    intro n
    filter_upwards [hv n] with k hk σ hσ
    obtain ⟨hLarge, ⟨i, hi⟩, hUpper, _⟩ := hk σ hσ
    exact ⟨(le_max_left _ _).trans hLarge, ⟨i, hi, hUpper i⟩⟩
  have hVacancy {J : Set ℝ} {Y : Vacancy x J} {u : x.H.E} (hu : Y.reads u) :
      ⟪v,u⟫_ℂ = 0 :=
    inner_eq_zero_of_vacancy_count hCount hu
  exact ⟨(binding_fixed_of_table_vacancy bind hP hVacancy).1, hId v, hInv v, hId v⟩

end QG.Scalar.Integration.Marked
