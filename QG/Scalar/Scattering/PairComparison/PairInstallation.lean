import QG.Scalar.Scattering.PairComparison.PairFamily
import QG.Scalar.Scattering.PairComparison.PairClockSelection

/-! Independent fit of the pair prescription. Choose both splitting
colours after the window schedule. Use the same rotation for every
registered single-particle test, and the fitted continuation frame
for all the signed lists. -/

noncomputable section
open Filter Set
open scoped NNReal

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical Canonical.RadialDelay QG.Approximation
open AnnularFrame Fields ParticleCalibration QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} {τ : ℝ} (D : SmoothMixedCollision c A τ)
local notation "A₀" => adjusted A D.adjustment
local notation "pBase" => packets (base c)
local notation "σ₀" => pairComparisonData pBase A₀ D.ratio_eq
local notation "p₀" => pairComparisonPackets pBase A₀ D.ratio_eq

/-- The physical stocks may be enlarged by arbitrary precompact
families. Both signs, the particle changes, the whole Weyl tests,
the dilations and the lower waits already belong to the stocks. -/
theorem PairSelection.install
    (S : PairSelection (x := before c σ₀) p₀ A)
    (hstage : ∀ r ≥ (2:ℝ)^S.blocks.trialPower, (S.design.windows.stage r : ℝ) ≤ 1 + Real.log (1+r))
    {σ : ℝ} {T : Table c}
    (K : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    (q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (B : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces N length : ℕ → ℕ) (hExtra : ∀ i, PrecompactUnitaryFamily (extra i))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor)
    (first : ℕ) (hfirst : 0 < first) (hStart : (2 : ℝ)^(first+1) ≤ S.design.windows.high) :
    ∃ n : ℕ, ∃ C : WickVertexCubeFamily n, ∃ j₀ : ℕ,
      ∃ Z : Choice c C q ε j₀ S.design.windows, ∃ U : S.upper, ∃ he : U.fit = S.fit,
      U.frame.massFloor = massFloor ∧ U.frame.high = S.design.windows.high ∧
      U.frame.injection.profile.firstLayer = first ∧
      ∀ {Q V B' R O E : FactorMap (elementaryBoundary c)}, FieldTail Q V B' R O E →
      ∀ (m k : ℕ → ℕ) (o s : OperatingData completedHilbert),
      let F := family K.particle (PairSelection.factor (σ := σ₀) (q := p₀) S U he)
        (Z.regular Q) V B' R O E
      let plans := QG.Scalar.Integration.registeredPlans F m k
      QG.Scalar.Integration.RegisteredPair F plans.1 plans.2
        (pairOperating pBase A₀ D.ratio_eq o) (pairOperating pBase A₀ D.ratio_eq s) ∧
        BookPair c A₀ := by
  obtain ⟨n,C,j,_,hChoice⟩ := exists_pairSplitting c q hε
  let W := S.design.windows
  let j₀ := max j (W.stage (2^S.blocks.trialPower) + 1)
  have h₀ : W.stage (2^S.blocks.trialPower) < j₀ := lt_of_lt_of_le
    (Nat.lt_succ_self _) (le_max_right _ _)
  obtain ⟨Z,hZ⟩ := hChoice j₀ (le_max_left _ _) W (stageBound_of_trial hstage h₀)
  obtain ⟨U,he,hf,hh,hl,_⟩ := PairSelection.exists_physical_frame (σ := σ₀) (p := p₀)
    S σ T B extra pieces N length hExtra hm first hfirst hStart
  refine ⟨n,C,j₀,Z,U,he,hf,hh,hl,?_⟩
  intro Q V B' R O E h m k o s
  exact PairSelection.register D pBase S K Z hZ U he h m k o s

end QG.Scalar.Scattering.RadialRegistration
