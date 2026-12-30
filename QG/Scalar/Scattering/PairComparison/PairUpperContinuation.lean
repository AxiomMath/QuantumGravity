import QG.Scalar.Scattering.PairComparison.PairUpperInstallation
import QG.Scalar.Scattering.PairComparison.PairLowerData
import QG.Scalar.Scattering.AnnularFrames.CellContinuationClock

/-! The fitted upper continuation on the original pair realization. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
  {p : Packets x} {A : CollisionData} {d : Design c M} {V : CellReserve.Data x M ϑ}

set_option maxHeartbeats 1200000 in
/-- A single fitted frame and annular profile satisfy both signed continuation
tests for the comparison using the pair lower clock. -/
theorem exists_pairUpperContinuationData (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (F : UpperClock.Fit d V) (Y : PairLowerData p A ϑ (c.mass*M.B)) {massFloor high : ℝ}
    (hm : M.B < massFloor) (hh : M.B < high) (hC : 1 ≤ V.blocks.Eres)
    (first : ℕ) (hfirst : 0 < first) (hStart : (2 : ℝ)^(first+1) ≤ high)
    {ι : Type*} (N : ℕ → ℕ)
    (T : ℕ → Bool → ι → ℕ → Op x.H) (K : ℕ → Bool → Set x.H.E)
    (hK : ∀ i b, TotallyBounded (K i b))
    (hN : ∀ i k, k < N i → ∀ b a, ‖T i b a k‖ ≤ 1)
    (hT : ∀ i k, k < N i → ∀ v,
      TotallyBounded (range (fun q : Bool × ι => T i q.1 q.2 k v))) :
    ∃ U : UpperClock.Data d V,
      let G := U.frame
      let low := (Y.shift.run 1).trans (Y.insert.run 1)
      let Z := U.fit.map.trans low
      let W := G.injection.profile
      U.fit = F ∧ G.massFloor = massFloor ∧ G.high = high ∧ W.firstLayer = first ∧
      (∀ i k : ℕ, ContDiff ℝ k (W.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection F massFloor high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G ϑ).map * G.Qa ∧
      RadialGroup.trivialEnds x G.swap ∧
      (∀ j u, u ∈ fittedContinuationList F j N T K →
        ‖fittedSourceCut F massFloor high j u - cellProjection x M j (G.Qa u)‖ <
          Real.exp (-((2 : ℝ)^fittedCellLayer M j))) ∧
      ∀ i (E : ℝ), E ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
        ∀ u, W.atEnergy E u ≠ 0 → ∀ v ∈ signedContinuationList (x := x) i (N i) (T i) (K i),
          ‖((Z.trans (x.F.boost (rotationlessBoost u))).trans Z.symm).symm v - v‖ <
            Real.exp (-((2 : ℝ)^i)) := by
  let low := (Y.shift.run 1).trans (Y.insert.run 1)
  obtain ⟨ε,hε,hBoost⟩ := exists_signedContinuationProfile (x := x)
    (F.map.trans low) first hfirst N T K hK hN hT
  obtain ⟨D,_,hTest,_,_⟩ := exists_fittedContinuationProjection F hh.le massFloor N T K hK hN hT
  let W := profile first hfirst ε hε
  let G := fittedPhysicalFrame F hm hh W hStart D
  let U := pairUpperData g hA F G hC
  exact ⟨U,rfl,rfl,rfl,rfl,profile_wave_smooth first hfirst ε hε,⟨D,rfl⟩,
    fittedPhysicalFrame_sourceMatch F hm hh W hStart D,U.swap_trivialEnds,hTest,hBoost⟩

end QG.Scalar.Scattering.AnnularFrame
