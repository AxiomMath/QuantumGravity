import QG.Scalar.Integration.Propagation.RegisteredContinuationLists
import QG.Scalar.Scattering.Radial.RadialSelection
import QG.Scalar.Fields.Operators.Extension

/-! The two signed comparisons on the same physical continuation lists. All cuts here are
fixed by the lower clock, the fitted comparison and the budgets, before the choice of the
upper frame or either registration. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Fields Scattering Scattering.AnnularFrame Scattering.ParticleCalibration
open Canonical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)

local notation "X" => S.core.fullSignedRealization
local notation "Y" => S.fit.map.trans S.low.apply

/-- The raw list uses the original shear at the chosen signed comparison. -/
def field : Field X := fieldAt X (lateShear c) completedSectors whiteBasis rfl

variable (σ : ℝ) (T : Table c) (B : ℕ → ℝ≥0)
    (extra : ℕ → Set (Unitary completedHilbert completedHilbert)) (pieces : ℕ → ℕ)

/-- The extra family permits the remaining bounded field continuations
at each layer. The energy cut is outside a whole product. -/
def factors (i : ℕ) : Set (Unitary completedHilbert completedHilbert) :=
  continuationWholeFactors
    (extra i ∪ particles S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T ∪
      weyls (field S) (B i) ∪ (X).F.scaling '' scales i ∪
      continuationReferenceWait (x := X) Y '' Icc (-(B i : ℝ)) (B i))
    (pieces i)

theorem factors_precompact (h : ∀ i, PrecompactUnitaryFamily (extra i)) (i : ℕ) :
    PrecompactUnitaryFamily (factors S σ T B extra pieces i) :=
  (((((h i).union (particles_precompact S.design.windows S.fit.region.carrierStart σ
    S.blocks.trialPower T)).union (weyls_precompact (field S) (B i))).union
    (dilations_precompact X i)).union
    (continuationReferenceWait_precompact (x := X) Y (B i))).wholeFactors (pieces i)

/-- Both signs can use every original preparation. -/
def stock (N : ℕ → ℕ) (i : ℕ) (_ : Bool) : Set completedHilbert.E :=
  inputs S.core.fullSignedPackets (field S) (N i) (B i) (factors S σ T B extra pieces i)

theorem stock_totallyBounded (N : ℕ → ℕ)
    (h : ∀ i, PrecompactUnitaryFamily (extra i)) (i : ℕ) (b : Bool) :
    TotallyBounded (stock S σ T B extra pieces N i b) :=
  inputs_totallyBounded S.core.fullSignedPackets (field S) (N i) (B i)
    (factors_precompact S σ T B extra pieces h i)

variable (N length : ℕ → ℕ)

local notation "Ops" => factors S σ T B extra pieces
local notation "K" => stock S σ T B extra pieces N
local notation "V" => physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve

/-- Choose the annuli and the fibre projection together. The boost
estimate runs on every prefix, including the empty and final prefixes.
The source estimate includes the fitted images of the adjacent layers. -/
theorem exists_factor
    (hExtra : ∀ i, PrecompactUnitaryFamily (extra i))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    (first : ℕ) (hfirst : 0 < first) (hStart : (2 : ℝ)^(first+1) ≤ S.design.windows.high) :
    ∃ U : UpperClock.Data S.design V, ∃ _ : PhysicalRadialBounds S.low U,
      let high := S.design.windows.high
      let G := U.frame
      let W := G.injection.profile
      U.fit = S.fit ∧ G.massFloor = massFloor ∧ G.high = high ∧ W.firstLayer = first ∧
      (∀ i k : ℕ, ContDiff ℝ k (W.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection S.fit massFloor high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G (trialPhysicalLogCutoff c)).map * G.Qa ∧
      (∀ j u, u ∈ fittedContinuationList S.fit j length (letter Ops) K →
        ‖fittedSourceCut S.fit massFloor high j u - RadialDelay.cellProjection X S.mesh j (G.Qa u)‖ <
          Real.exp (-((2 : ℝ)^fittedCellLayer S.mesh j))) ∧
      (∀ i (E : ℝ), E ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
        ∀ u, W.atEnergy E u ≠ 0 → ∀ (k : ℕ), k ≤ length i →
        ∀ (a : Words Ops) (b : Bool) (v : completedHilbert.E), v ∈ K i b →
          let z := compressedContinuationPrefix X i (letter Ops i) b a k v
          ‖(((Y).trans ((X).F.boost (rotationlessBoost u))).trans (Y).symm).symm z - z‖ <
            Real.exp (-((2 : ℝ)^i))) := by
  have hOps := factors_precompact S σ T B extra pieces hExtra
  obtain ⟨U, b, hFit, hm', hh', hW, hsm, hQ, hJ, hSource, hBoost, _⟩ :=
    S.exists_factor hm hh first hfirst hStart length (letter Ops) K
      (stock_totallyBounded S σ T B extra pieces N hExtra)
      (fun i k _ s a => letter_bound Ops i s a k)
      (fun i k _ v => letter_precompact hOps i k v)
  refine ⟨U, b, hFit, hm', hh', hW, hsm, hQ, hJ, hSource, ?_⟩
  intro i E hE u hu k hk a s v hv z
  have h := hBoost i E hE u hu z (prefix_mem X (K i) hk a s hv)
  rw [hFit] at h
  exact h

end QG.Scalar.Integration.RegisteredContinuation
