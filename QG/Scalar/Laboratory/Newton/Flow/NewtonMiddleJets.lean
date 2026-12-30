import QG.Scalar.Laboratory.Newton.Flow.NewtonCopyJets

/-! The signed combination of the two physical copies. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Geometry.Dirichlet (freeSpace)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- At every fixed strong derivative order the signed middle has a uniform
jet bound. At order zero the value, physical gradient and weak Hessian
keep the powers seven, six and five on the small ball. -/
theorem newton_middle_jets (c : Constants) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧ ∀ k : ℕ, ∃ D > (0 : ℝ),
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → M*t^7 ≤ P.b₀*a^3 → P.b₀*a^3 ≤ 1 →
        ∀ (j : {j : ℕ // P.first ≤ j}), k+2 ≤ j.val → 1 ≤ ℓ j →
          trialOrderedStageBeta a j ≤ t → (b j : ℝ)⁻¹ ≤ t →
          ∀ y : ↥freeSpace, ‖y‖ ≤ t →
            NewtonKernelJets 0 y (newtonPhysicalMiddle d P j) (K*t^7) (K*t^6) (K*t^5) ∧
              NewtonKernelJets k y (newtonPhysicalMiddle d P j) D D D := by
  obtain ⟨r, R, M, hr, hR, hM, copies⟩ := newton_copy_jets c
  let K := R + |(1/7:ℝ)| * (R+R)
  refine ⟨r, K, M, hr, by dsimp only [K]; positivity, hM, fun k => ?_⟩
  obtain ⟨B, hB, copy⟩ := copies k
  let D := B + |(1/7:ℝ)| * (B+B)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro x U a C₀ m b ℓ d A P t ht htr hMS hS j hkj hℓ hβt hbt y hy
  have hSat (n : ℕ) (hn : n ≤ j.val) (u : ℝ)
      (hu : u ∈ Set.Icc (-(P.b₀*a^3)) (P.b₀*a^3)) :
      |iteratedDeriv n (P.words j).saturation.eval u - iteratedDeriv n id u| ≤
        Real.exp (-8*(j.val:ℝ)^4)*(P.b₀*a^3) := by
    simpa only [mul_assoc] using (P.words j).saturation_jets n hn u hu
  have hOne := copy (P.start.trans j.property) (P.lower j j.property) (P.upper j j.property)
    hℓ ht htr hMS hS hkj hβt hbt (P.words j).saturation (P.words j).saturation_zero
    hSat (q := 1) le_rfl y hy
  have hTwo := copy (P.start.trans j.property) (P.lower j j.property) (P.upper j j.property)
    hℓ ht htr hMS hS hkj hβt hbt (P.words j).saturation (P.words j).saturation_zero
    hSat (q := 2) (by norm_num) y hy
  have hCost (n : ℕ) : R*t^n + |(1/7:ℝ)| * (R*t^n+R*t^n) = K*t^n := by
    dsimp only [K]
    ring
  unfold newtonPhysicalMiddle newtonPlateauMiddle
  refine ⟨?_, hOne.2.add ((hOne.2.sub hTwo.2).const_mul (1/7))⟩
  simpa only [hCost] using hOne.1.add ((hOne.1.sub hTwo.1).const_mul (1/7))

end QG.Scalar.Laboratory
