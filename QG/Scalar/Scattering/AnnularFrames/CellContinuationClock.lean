import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedFrameAssembly
import QG.Scalar.Scattering.AnnularFrames.CellContinuationAnnuli
import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrameEnds

/-! The upper clock with the physical annular exchange on a single choice
of fitted cells, continuation lists and boost annuli. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
  {p : Packets x} {A : CollisionData} (h : FullCollisionCoreBounds p A)
  {d : Design c M} {V : CellReserve.Data h.fullSignedRealization M ϑ}
  (F : UpperClock.Fit d V)

local notation "X" => h.fullSignedRealization

set_option maxHeartbeats 1200000 in
/-- The reference comparison is the fitted map followed by the low
factor. Both approximations use the same signed prefixes, even for
the last compression. The new clock retains the exact source identity
required by the measured inverse. -/
theorem exists_upperContinuationData {massFloor high : ℝ}
    (hm : M.B < massFloor) (hh : M.B < high) (hC : 1 ≤ V.blocks.Eres)
    (first : ℕ) (hfirst : 0 < first) (hStart : (2 : ℝ)^(first+1) ≤ high)
    (low : Unitary (X).H (X).H) {ι : Type*} (N : ℕ → ℕ)
    (T : ℕ → Bool → ι → ℕ → Op (X).H) (K : ℕ → Bool → Set (X).H.E)
    (hK : ∀ i b, TotallyBounded (K i b))
    (hN : ∀ i k, k < N i → ∀ b a, ‖T i b a k‖ ≤ 1)
    (hT : ∀ i k, k < N i → ∀ v,
      TotallyBounded (range (fun q : Bool × ι => T i q.1 q.2 k v))) :
    ∃ U : UpperClock.Data d V,
      let G := U.frame
      let Y := U.fit.map.trans low
      let W := G.injection.profile
      U.fit = F ∧ G.massFloor = massFloor ∧ G.high = high ∧ W.firstLayer = first ∧
      (∀ i k : ℕ, ContDiff ℝ k (W.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection F massFloor high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G ϑ).map * G.Qa ∧
      RadialGroup.trivialEnds X G.swap ∧
      (∀ j u, u ∈ fittedContinuationList F j N T K →
        ‖fittedSourceCut F massFloor high j u - cellProjection X M j (G.Qa u)‖ <
          Real.exp (-((2 : ℝ)^fittedCellLayer M j))) ∧
      ∀ i (E : ℝ), E ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
        ∀ u, W.atEnergy E u ≠ 0 → ∀ v ∈ signedContinuationList (x := X) i (N i) (T i) (K i),
          ‖((Y.trans ((X).F.boost (rotationlessBoost u))).trans Y.symm).symm v - v‖ <
            Real.exp (-((2 : ℝ)^i)) := by
  obtain ⟨ε,hε,hBoost⟩ := exists_signedContinuationProfile (x := X)
    (F.map.trans low) first hfirst N T K hK hN hT
  obtain ⟨D,_,hTest,_,_⟩ := exists_fittedContinuationProjection F hh.le massFloor N T K hK hN hT
  let W := profile first hfirst ε hε
  let G := fittedPhysicalFrame F hm hh W hStart D
  let U := UpperClock.upperFullData_of_reserveStart h F G hC
  exact ⟨U,rfl,rfl,rfl,rfl,profile_wave_smooth first hfirst ε hε,⟨D,rfl⟩,
    fittedPhysicalFrame_sourceMatch F hm hh W hStart D,U.swap_trivialEnds,hTest,hBoost⟩

end QG.Scalar.Scattering.AnnularFrame
