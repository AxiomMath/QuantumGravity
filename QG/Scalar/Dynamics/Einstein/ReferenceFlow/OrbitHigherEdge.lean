import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeJets
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrementPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturatedKernel
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Uniform higher derivative estimates for the three physical edge readings. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Canonical.CellRegion Geometry.Dirichlet
open QG.Scalar.Laboratory
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- On one common ball, the three edge readings have globally representable
derivatives and uniform jets at every fixed order. The reserve retains the
factor `b⁻¹` in all three jet prices. -/
theorem orbit_higher_edge (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ k : ℕ, ∃ D > (0 : ℝ),
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b ℓ S t : ℝ}
        (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18) (hℓ : 1 ≤ ℓ),
        0 < t → t ≤ r → K*t^7 ≤ S → S ≤ 1 →
        k+2 ≤ j → trialOrderedStageBeta a j ≤ t → b⁻¹ ≤ t →
        ∀ p : ℝ[X], p.eval 0 = 0 →
        (∀ n ≤ j, ∀ y ∈ Set.Icc (-S) S,
          |iteratedDeriv n p.eval y - iteratedDeriv n id y| ≤ Real.exp (-8*(j : ℝ)^4)*S) →
        ∀ {q : ℝ}, 1 ≤ q → ∀ x : ↥freeSpace, ‖x‖ ≤ t →
          let w z := newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ) z q
          let f := fun z => p.eval (w z).1
          let g := fun z => (w z).2.1
          let h := fun z => (w z).2.2
          |(w x).1| ≤ S ∧
            (NewtonKernelPair f ∧ NewtonKernelJets k x f D D D) ∧
            (NewtonKernelPair g ∧ NewtonKernelJets k x g D D D) ∧
            (NewtonKernelPair h ∧ NewtonKernelJets k x h (D/b) (D/b) (D/b)) := by
  obtain ⟨rM, K, hrM, hK, massJets⟩ := newton_edge_mass_jets c
  obtain ⟨rP, _, hrP, _, massPrice⟩ := newton_edge_mass_price c
  obtain ⟨_, _, gramJets⟩ := newton_edge_gram_jets
  obtain ⟨_, _, gramPrice⟩ := newton_edge_weighted_price
  obtain ⟨_, _, satJets⟩ := newton_saturated_kernel hK
  refine ⟨min (min rM rP) (1/12), K, lt_min (lt_min hrM hrP) (by norm_num), hK,
    fun k => ?_⟩
  obtain ⟨DM, hDM, mass⟩ := massJets k
  obtain ⟨DG, hDG, gram⟩ := gramJets k
  obtain ⟨DS, hDS, sat⟩ := satJets k hDM
  let D := max DS DG
  have hSatCost : DS ≤ D := le_max_left _ _
  have hGramCost : DG ≤ D := le_max_right _ _
  refine ⟨D, hDS.trans_le hSatCost, ?_⟩
  intro a j hj b ℓ S t hb hbj hℓ ht htr hKS hS hkj hβt _ p hp₀ hp q hq x hx
  have htMP := htr.trans (min_le_left (min rM rP) (1/12))
  have htG := htr.trans (min_le_right (min rM rP) (1/12))
  have htM := htMP.trans (min_le_left rM rP)
  have htP := htMP.trans (min_le_right rM rP)
  have ht₁ := htG.trans (by norm_num : (1 : ℝ)/12 ≤ 1)
  have hℓ₀ := zero_lt_one.trans_le hℓ
  let β := trialOrderedStageBeta a j
  have hβ : 0 ≤ β := by dsimp [β, trialOrderedStageBeta]; positivity
  let T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ₀
  let m := trialEinsteinCenterMass T c (j^4-2) β
  have hMass := mass trialProfiles j hj hq ℓ hℓ₀ hℓ (j^4-2) hβ hβt htM x hx
  have hRaw : |m x| ≤ S :=
    (Real.norm_eq_abs (m x)).symm.trans_le (hMass.1.value.value.trans hKS)
  have hMassPair : NewtonKernelPair m := by
    intro z
    refine newton_increment_pair (newton_mass_increments c trialProfiles j hj hq ℓ hℓ₀ hℓ β)
      hrP (fun n y hy => ?_) (j^4-2) z
    obtain ⟨v, hv, _⟩ :=
      (massPrice trialProfiles j hj hq ℓ hℓ₀ hℓ n hβ (hβt.trans htP) le_rfl y hy).2.1
    exact ⟨v, hv⟩
  have hSatPair : NewtonKernelPair (p.eval ∘ m) :=
    hMassPair.comp (fun _ => p.differentiableAt)
  have hSat := (sat ((mul_pos hK (pow_pos ht 7)).trans_le hKS) hS ht ht₁ hKS
    p hp₀ hkj hp hMass.1 hMass.2).2
  have hGramPair {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ y, |w y| ≤ M) :
      NewtonKernelPair (newtonCenterGram T hw hW) := by
    apply NewtonKernelPair.of_exists
    intro z
    obtain ⟨v, hv, _⟩ :=
      (gramPrice c trialProfiles j hj hq ℓ hℓ₀ hℓ hw hW z (le_refl ‖z‖)).2.1
    exact ⟨v, hv⟩
  let unitWeight : Space3 → ℝ := fun _ => 1
  let unitMeas : Measurable unitWeight := measurable_const
  let unitBound : ∀ z, |unitWeight z| ≤ (1 : ℝ) := fun _ => abs_one.le
  let reserveWeight : Space3 → ℝ := fun z => trialReserveWeight j b (omega c 1 z)
  let reserveMeas : Measurable reserveWeight :=
    (trialReserveWeight_measurable j b).comp (trialOmega_continuous (c := c)).measurable
  let reserveBound : ∀ z, |reserveWeight z| ≤ b⁻¹ := fun z =>
    (abs_of_nonneg (trialReserveWeight_bound hj hb hbj (omega c 1 z)).1).trans_le
      (trialReserveWeight_bound hj hb hbj (omega c 1 z)).2
  have hUnit := (gram c trialProfiles j hj hq ℓ hℓ₀ hℓ unitMeas unitBound htG x hx).2
  have hReserve := (gram c trialProfiles j hj hq ℓ hℓ₀ hℓ reserveMeas reserveBound htG x hx).2
  have hUnitCost : DG * 1 ≤ D := by simpa only [mul_one] using hGramCost
  have hReserveCost : DG * b⁻¹ ≤ D/b :=
    (mul_le_mul_of_nonneg_right hGramCost (inv_nonneg.mpr hb.le)).trans_eq
      (div_eq_mul_inv D b).symm
  simp only [newtonPhysicalEdge, dite_eq_left hq]
  exact ⟨hRaw, ⟨hSatPair, hSat.mono hSatCost hSatCost hSatCost⟩,
    ⟨hGramPair unitMeas unitBound, hUnit.mono hUnitCost hUnitCost hUnitCost⟩,
    ⟨hGramPair reserveMeas reserveBound, hReserve.mono hReserveCost hReserveCost hReserveCost⟩⟩

end QG.Scalar.Dynamics.Einstein
