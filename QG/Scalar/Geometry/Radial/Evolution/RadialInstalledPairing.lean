import QG.Scalar.Geometry.Radial.Evolution.RadialPriorColumns
import QG.Scalar.Geometry.Normalization.CalibrationEntranceTangent

/-! The exact installed inverse path already has the pairing required
by the prior-column estimate, as soon as the physical equation is
supplied for that path. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Canonical QG.Canonical.BH.RegularFlow QG.Boson
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The literal inverse tangent at any pair of dates pairs against
the installed forward tangent, in ordinary Lebesgue amplitudes. -/
theorem radial_installed_inverse_pairing (A : Canonical.BH.Continuation g J)
    (a d : ℝ) {f b : Amp} (hf : Amplitude f) (hb : Amplitude b) :
    (pairAmp ((A.tangent a d).inverse f) b).im =
      (pairAmp f ((A.tangent a d).direct b)).im := by
  let S := A.tangent a d
  obtain ⟨_, hInv⟩ := S.continuous.2
  exact (S.symplectic _ _ (hInv f hf).1 hb).symm.trans
    (congrArg Complex.im (realFrame_pair_congr (S.onto f hf).1 EventuallyEq.rfl))

/-- For the literal inverse path the entrance, endpoint and pairing
conditions in the inverse-column consumer follow from the installed
tangent and its annular jets. Only the physical signed evolution and
its regularity are additional premises. The bound covers both
quadratures at the given prior stage and all dates in the compact set. -/
theorem compact_inverse_prior_orderSix_of_installed_radial_equation
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ}
    {T m M L : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hCover : ∀ a ∈ K, |a-p.date| ≤ T)
    (hEvolution : ∀ a ∈ K, ∀ j : Fin (p.count n),
      ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
        Nonempty (RadialVariationOn A p.date T m M L
          (fun s => (A.tangent (p.date+s) p.date).inverse f)) ∧
        SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse f))) :
    ∃ E ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E := by
  apply compact_inverse_prior_orderSix_of_radial_equation A p n hT hm hM hL hCover
    (fun a b => (A.tangent a p.date).direct b)
  · intro a _ b hb
    obtain ⟨_, hDirect⟩ := (A.tangent a p.date).continuous.1
    obtain ⟨_, hJets⟩ := A.moves.jetsAt a p.date
    exact ⟨(hDirect b hb.1).1, hJets.readingFirst b hb.1 (annular_toEnergy_smooth hb)⟩
  · intro a ha j f hf
    have hAmp : Amplitude f := by
      rcases mem_insert_iff.mp hf with h | h
      · rw [h]
        exact (p.modes.2 j).1
      · rw [mem_singleton_iff.mp h]
        exact amplitude_smul _ (p.modes.2 j).1
    obtain ⟨hVar, hSmooth⟩ := hEvolution a ha j f hf
    let w (s : ℝ) := (A.tangent (p.date+s) p.date).inverse f
    have hStart : w 0 =ᵐ[volume] f := by
      simpa only [w, add_zero] using (continuation_tangent_entrance A p.date hAmp).2
    have hEnd : w (a-p.date) = (A.tangent a p.date).inverse f := by
      change (A.tangent (p.date+(a-p.date)) p.date).inverse f = _
      rw [show p.date + (a-p.date) = a by ring]
    obtain ⟨_, hInv⟩ := (A.tangent a p.date).continuous.2
    refine ⟨w, hVar, hStart, ?_, ?_, fun b hb => ?_⟩
    · rw [hEnd]; exact (hInv f hAmp).1
    · rw [hEnd]; exact hSmooth
    · rw [hEnd]
      exact radial_installed_inverse_pairing A a p.date hAmp hb.1

end QG.Scalar.Geometry.Dirichlet
