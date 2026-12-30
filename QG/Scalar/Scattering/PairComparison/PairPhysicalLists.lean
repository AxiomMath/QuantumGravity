import QG.Scalar.Scattering.PairComparison.PairSelection
import QG.Scalar.Integration.Propagation.RegisteredContinuationLists
import QG.Scalar.Fields.Operators.Extension

/-! Signed physical continuation lists on a chosen pair realization. -/

noncomputable section
open Set
open scoped NNReal

namespace QG.Scalar.Scattering.RadialRegistration.PairSelection
open ScalarModel Boson Fields Canonical AnnularFrame ParticleCalibration QG.Scalar.Integration.RegisteredContinuation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The original shear on the pair realization with the chosen comparison. -/
def physicalField (c : Constants) (σ : Comparison completedHilbert) : Field (before c σ) :=
  fieldAt (before c σ) (lateShear c) completedSectors whiteBasis rfl

variable {c : Constants} {σ : Comparison completedHilbert} {p : Packets (before c σ)}
    {A : CollisionData} (S : PairSelection p A)

local notation "X" => before c σ
local notation "Y" =>
  S.fit.map.trans (LinearIsometryEquiv.trans (S.low.shift.run 1) (S.low.insert.run 1))

variable (σcal : ℝ) (T : Table c) (B : ℕ → ℝ≥0)
    (extra : ℕ → Set (Unitary completedHilbert completedHilbert)) (pieces : ℕ → ℕ)

/-- Whole continuation products on the pair fit, before the energy cut. -/
def physicalFactors (i : ℕ) : Set (Unitary completedHilbert completedHilbert) :=
  continuationWholeFactors
    (extra i ∪ particles S.design.windows S.fit.region.carrierStart σcal S.blocks.trialPower T ∪
      weyls (physicalField c σ) (B i) ∪ (X).F.scaling '' scales i ∪
      continuationReferenceWait (x := X) Y '' Icc (-(B i : ℝ)) (B i))
    (pieces i)

private theorem physicalFactors_precompact
    (h : ∀ i, PrecompactUnitaryFamily (extra i)) (i : ℕ) :
    PrecompactUnitaryFamily (physicalFactors S σcal T B extra pieces i) :=
  (((((h i).union (particles_precompact S.design.windows S.fit.region.carrierStart σcal
    S.blocks.trialPower T)).union (weyls_precompact (physicalField c σ) (B i))).union
    (dilations_precompact X i)).union
    (continuationReferenceWait_precompact (x := X) Y (B i))).wholeFactors (pieces i)

/-- Both signs use the original preparations on the chosen realization. -/
def physicalStock (N : ℕ → ℕ) (i : ℕ) (_ : Bool) : Set completedHilbert.E :=
  inputs p (physicalField c σ) (N i) (B i) (physicalFactors S σcal T B extra pieces i)

private theorem physicalStock_totallyBounded (N : ℕ → ℕ)
    (h : ∀ i, PrecompactUnitaryFamily (extra i)) (i : ℕ) (b : Bool) :
    TotallyBounded (physicalStock S σcal T B extra pieces N i b) :=
  inputs_totallyBounded p (physicalField c σ) (N i) (B i)
    (physicalFactors_precompact S σcal T B extra pieces h i)

variable (N length : ℕ → ℕ)

local notation "Ops" => physicalFactors S σcal T B extra pieces
local notation "K" => physicalStock S σcal T B extra pieces N

/-- One upper frame supplies the source projection and the boost estimate
on all prefixes of both signs, including the empty and final prefixes. -/
theorem exists_physical_frame
    (hExtra : ∀ i, PrecompactUnitaryFamily (extra i))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor)
    (first : ℕ) (hfirst : 0 < first) (hStart : (2 : ℝ)^(first+1) ≤ S.design.windows.high) :
    ∃ U : S.upper,
      let high := S.design.windows.high
      let G := U.frame
      let W := G.injection.profile
      U.fit = S.fit ∧ G.massFloor = massFloor ∧ G.high = high ∧ W.firstLayer = first ∧
      (∀ i k : ℕ, ContDiff ℝ k (W.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection S.fit massFloor high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G (trialPhysicalLogCutoff c)).map * G.Qa ∧
      RadialGroup.trivialEnds X G.swap ∧
      (∀ j u, u ∈ fittedContinuationList S.fit j length (letter Ops) K →
        ‖fittedSourceCut S.fit massFloor high j u - RadialDelay.cellProjection X S.mesh j (G.Qa u)‖ <
          Real.exp (-((2 : ℝ)^fittedCellLayer S.mesh j))) ∧
      (∀ i (E : ℝ), E ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
        ∀ u, W.atEnergy E u ≠ 0 → ∀ (k : ℕ), k ≤ length i →
        ∀ (a : Words Ops) (b : Bool) (v : completedHilbert.E), v ∈ K i b →
          let z := compressedContinuationPrefix X i (letter Ops i) b a k v
          ‖(((Y).trans ((X).F.boost (rotationlessBoost u))).trans (Y).symm).symm z - z‖ <
            Real.exp (-((2 : ℝ)^i))) := by
  have hOps := physicalFactors_precompact S σcal T B extra pieces hExtra
  obtain ⟨U, hFit, hm', hh', hW, hsm, hQ, hJ, hEnds, hSource, hBoost⟩ :=
    exists_pairUpperContinuationData S.generator S.ratio_eq S.fit S.low hm S.above S.reserve
      first hfirst hStart length (letter Ops) K
      (physicalStock_totallyBounded S σcal T B extra pieces N hExtra)
      (fun i k _ s a => letter_bound Ops i s a k)
      (fun i k _ v => letter_precompact hOps i k v)
  refine ⟨U, hFit, hm', hh', hW, hsm, hQ, hJ, hEnds, hSource, ?_⟩
  intro i E hE u hu k hk a b v hv z
  have h := hBoost i E hE u hu z (prefix_mem X (K i) hk a b hv)
  rw [hFit] at h
  exact h

end QG.Scalar.Scattering.RadialRegistration.PairSelection
