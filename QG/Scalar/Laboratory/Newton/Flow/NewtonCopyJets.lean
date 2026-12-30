import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturatedKernel
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelLinear

/-! Strong and weak jet bounds for one physical copy. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Laboratory

open ScalarModel Fields Scattering Canonical.CellRegion Geometry.Dirichlet
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The saturation, guarded unit Gram and reserve Gram give the same
three small-radius prices for every physical copy. -/
theorem newton_copy_jets (c : Constants) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧ ∀ k : ℕ, ∃ D > (0 : ℝ),
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b ℓ S t : ℝ}
        (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 1 ≤ ℓ),
        0 < t → t ≤ r → M*t^7 ≤ S → S ≤ 1 →
        k+2 ≤ j → trialOrderedStageBeta a j ≤ t → b⁻¹ ≤ t →
        ∀ p : ℝ[X], p.eval 0 = 0 →
        (∀ n ≤ j, ∀ y ∈ Set.Icc (-S) S,
          |iteratedDeriv n p.eval y - iteratedDeriv n id y| ≤ Real.exp (-8*(j:ℝ)^4)*S) →
        ∀ {q : ℝ}, 1 ≤ q → ∀ x : ↥freeSpace, ‖x‖ ≤ t →
          let f := fun z => newtonPlateauCopy c a j p
            (newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ) z q)
          NewtonKernelJets 0 x f (K*t^7) (K*t^6) (K*t^5) ∧
            NewtonKernelJets k x f D D D := by
  obtain ⟨rM, KM, hrM, hKM, massJets⟩ := newton_edge_mass_jets c
  obtain ⟨KG, hKG, gramJets⟩ := newton_edge_gram_jets
  obtain ⟨KS, hKS, satJets⟩ := newton_saturated_kernel hKM
  let σ := c.mass⁻¹ ^ 2
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < |σ| := abs_pos.mpr (pow_ne_zero _ (inv_ne_zero hm.ne'))
  let K := |σ| * (KS + KG + KG)
  refine ⟨min rM (1/12), K, KM, lt_min hrM (by norm_num), by dsimp only [K]; positivity,
    hKM, fun k => ?_⟩
  obtain ⟨DM, hDM, mass⟩ := massJets k
  obtain ⟨DG, hDG, gram⟩ := gramJets k
  obtain ⟨DS, hDS, sat⟩ := satJets k hDM
  let D := |σ| * (DS + DG + DG)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro a j hj b ℓ S t hb hbj hℓ ht htr hMS hS hkj hβt hbt p hp₀ hp q hq x hx
  have htM := htr.trans (min_le_left rM (1/12))
  have htG := htr.trans (min_le_right rM (1/12))
  have ht₁ := htG.trans (by norm_num : (1:ℝ)/12 ≤ 1)
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hβ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  let L := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ₀
  let f := trialEinsteinCenterMass L c (j^4-2) (trialOrderedStageBeta a j)
  have hf := mass trialProfiles j hj hq ℓ hℓ₀ hℓ (j^4-2) hβ hβt htM x hx
  have hsSat := sat ((mul_pos hKM (pow_pos ht 7)).trans_le hMS)
    hS ht ht₁ hMS p hp₀ hkj hp hf.1 hf.2
  let unitWeight : Space3 → ℝ := fun _ => 1
  let unitBound : ∀ z, |unitWeight z| ≤ (1 : ℝ) := fun _ => abs_one.le
  let g := newtonCenterGram L (measurable_const : Measurable unitWeight) unitBound
  let reserveWeight : Space3 → ℝ := fun z => trialReserveWeight j b (omega c 1 z)
  let reserveMeas : Measurable reserveWeight :=
    (trialReserveWeight_measurable j b).comp (trialOmega_continuous (c := c)).measurable
  let reserveBound : ∀ z, |reserveWeight z| ≤ b⁻¹ := fun z =>
    (abs_of_nonneg (trialReserveWeight_bound hj hb hbj (omega c 1 z)).1).trans_le
      (trialReserveWeight_bound hj hb hbj (omega c 1 z)).2
  let h := newtonCenterGram L reserveMeas reserveBound
  have hUnit := gram c trialProfiles j hj hq ℓ hℓ₀ hℓ
    (measurable_const : Measurable unitWeight) unitBound htG x hx
  have hRes := gram c trialProfiles j hj hq ℓ hℓ₀ hℓ reserveMeas reserveBound htG x hx
  have hGuard : |trialOrderedGuard a j| ≤ t := by
    change |trialOrderedStageBeta a j| ≤ t
    rwa [abs_of_nonneg hβ]
  have hGuardLow (n : ℕ) : |trialOrderedGuard a j| * (KG * t^n) ≤ KG * t^(n+1) := calc
    _ ≤ t * (KG * t^n) := mul_le_mul_of_nonneg_right hGuard (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hResLow (n : ℕ) : KG * b⁻¹ * t^n ≤ KG * t^(n+1) := calc
    _ ≤ KG * t * t^n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbt hKG.le) (pow_nonneg ht.le _)
    _ = _ := by rw [pow_succ]; ring
  have hUnit0 : NewtonKernelJets 0 x g (KG*t^6) (KG*t^5) (KG*t^4) := by
    simpa only [mul_one] using hUnit.1
  have hUnitK : NewtonKernelJets k x g DG DG DG := by
    simpa only [mul_one] using hUnit.2
  have hGuard0 := (hUnit0.const_mul (trialOrderedGuard a j)).mono
    (hGuardLow 6) (hGuardLow 5) (hGuardLow 4)
  have hGuardKBound : |trialOrderedGuard a j| * DG ≤ DG :=
    mul_le_of_le_one_left hDG.le (hGuard.trans ht₁)
  have hGuardK := (hUnitK.const_mul (trialOrderedGuard a j)).mono
    hGuardKBound hGuardKBound hGuardKBound
  have hRes0 := hRes.1.mono (hResLow 6) (hResLow 5) (hResLow 4)
  have hResKBound : DG * b⁻¹ ≤ DG := mul_le_of_le_one_right hDG.le (hbt.trans ht₁)
  have hResK := hRes.2.mono hResKBound hResKBound hResKBound
  have hCost (n : ℕ) : |σ| * (KS*t^n + KG*t^n + KG*t^n) = K*t^n := by
    dsimp only [K]
    ring
  have hCopy :
      (fun z => newtonPlateauCopy c a j p (newtonPhysicalEdge c a hj hb hbj hℓ₀ z q)) =
        fun z => σ * ((p.eval ∘ f) z - trialOrderedGuard a j * g z - h z) := by
    funext z
    rw [newtonPhysicalEdge, dite_eq_left hq]
    rfl
  change NewtonKernelJets 0 x _ _ _ _ ∧ NewtonKernelJets k x _ _ _ _
  rw [hCopy]
  refine ⟨?_, ((hsSat.2.sub hGuardK).sub hResK).const_mul σ⟩
  simpa only [hCost] using ((hsSat.1.sub hGuard0).sub hRes0).const_mul σ

end QG.Scalar.Laboratory
