import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetCompression

/-! Compatibility of the physical ordinary jet operators under count cuts. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "P[" N "]" => fixedTotalWeightCut (P := (1,0)) (hP := unitOccupationTotal_future) 0 le_rfl N

/-- All finite ordinary jets stabilize in matrix entries once the cut
contains both occupation supports. -/
theorem fixedTotalRestOrdinaryFiniteLogJet_eq_of_support
    (A : CollisionData) (c : Constants) (S : Set ℕ)
    (hR : ∀ d, A.R d ≤ Real.exp (-2)) {N L : ℕ} (hNL : N ≤ L)
    (u v : RestSum) (hu : ∀ m > N, u m = 0) (hv : ∀ m > N, v m = 0)
    (order : ℕ) (x : ℝ) :
    fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x =
      fixedTotalRestOrdinaryFiniteLogJet A c S L order u v x := by
  induction order generalizing x with
  | zero =>
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    have hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    rw [fixedTotalRestOrdinaryFiniteLogJet_zero_eq A c S N u v x hR,
      fixedTotalRestOrdinaryFiniteLogJet_zero_eq A c S L u v x hR]
    refine fixedTotalLiftElement_finiteOccupations_stable _ (fixedTotalOccupationSumUnitary P hP u)
      (fixedTotalOccupationSumUnitary P hP v) hNL ?_ ?_
    · intro m hm
      rw [fixedTotalOccupationSumUnitary_apply,hu m hm]
      exact (fixedTotalOccupationUnitary m P hP).map_zero
    · intro m hm
      rw [fixedTotalOccupationSumUnitary_apply,hv m hm]
      exact (fixedTotalOccupationUnitary m P hP).map_zero
  | succ j ih =>
    have hN := hasDerivAt_fixedTotalRestOrdinaryFiniteLogJet A c S N j u v x hR
    have hL := hasDerivAt_fixedTotalRestOrdinaryFiniteLogJet A c S L j u v x hR
    rw [funext ih] at hN
    exact hN.unique hL

/-- Projecting the two test vectors onto the prescribed finite count
cut does not alter the count-cut physical Wick jet. -/
theorem fixedTotalRestOrdinaryFiniteLogJet_weightCut_zero
    (A : CollisionData) (c : Constants) (S : Set ℕ)
    (N order : ℕ) (u v : RestSum) (x : ℝ) :
    fixedTotalRestOrdinaryFiniteLogJet A c S N order (P[N] u) (P[N] v) x =
      fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x := by
  unfold fixedTotalRestOrdinaryFiniteLogJet
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun b hb => ?_
  have hn' := Finset.mem_range.mp hn
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  have haN : a+n ≤ N := by omega
  have hbN : b+n ≤ N := by omega
  simp only [fixedTotalRestOrdinaryLiftLogJet,fixedTotalWeightCut_apply,ite_eq_left haN,ite_eq_left hbN,
    zero_mul,Real.exp_zero,Complex.ofReal_one,one_smul]

/-- The Riesz operators of the exact finite ordinary jets are their
literal two-sided count compressions on the common rest space. -/
theorem fixedTotalRestOrdinaryFiniteLogJet_operator_cut
    (A : CollisionData) (c : Constants) (S : Set ℕ)
    (hR : ∀ d, A.R d ≤ Real.exp (-2)) {N L : ℕ} (hNL : N ≤ L)
    (order : ℕ) (x : ℝ) (Tₙ Tₗ : RestSum →L[ℂ] RestSum)
    (hN : ∀ u v : RestSum, ⟪v,Tₙ u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S N order u v x)
    (hL : ∀ u v : RestSum, ⟪v,Tₗ u⟫_ℂ = fixedTotalRestOrdinaryFiniteLogJet A c S L order u v x) :
    Tₙ = P[N].comp (Tₗ.comp P[N]) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change ⟪v,Tₙ u⟫_ℂ = ⟪v,P[N] (Tₗ (P[N] u))⟫_ℂ
  rw [inner_fixedTotalWeightCut_swap 0 le_rfl N,hL,hN]
  rw [← fixedTotalRestOrdinaryFiniteLogJet_eq_of_support A c S hR hNL (P[N] u) (P[N] v)
    (fun m hm => by rw [fixedTotalWeightCut_apply,ite_eq_right (not_le.mpr hm)])
    (fun m hm => by rw [fixedTotalWeightCut_apply,ite_eq_right (not_le.mpr hm)]) order x]
  exact (fixedTotalRestOrdinaryFiniteLogJet_weightCut_zero A c S N order u v x).symm

end QG.Scalar.Scattering
