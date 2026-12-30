import QG.Scalar.Laboratory.Newton.Flow.NewtonCopyLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddleJets

/-! Low-frequency control of the two-copy signed middle evaluated
at a single phase point and a single test. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The Taylor saturation interval is chosen before the input and
the test direction. Both physical edges use the selected polynomial. -/
theorem newton_middle_low (c : Constants) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → M*t^7 ≤ P.b₀*a^3 → P.b₀*a^3 ≤ 1 →
      ∀ (j : {j : ℕ // P.first ≤ j}), 1 ≤ ℓ j →
        trialOrderedStageBeta a j ≤ t → (b j : ℝ)⁻¹ ≤ t →
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖newtonPoint y‖ ≤ t →
        |newtonPhysicalMiddle d P j (newtonPoint y)| ≤ K ∧
        NewtonLowSlope (newtonPoint y) (newtonPoint v) (newtonPhysicalMiddle d P j)
          (K * newtonLowPrice u y v) := by
  obtain ⟨r₁,T,V,hr₁,hT,hV,copy⟩ := newton_copy_low c
  obtain ⟨r₂,W,U,hr₂,hW,_,jets⟩ := newton_middle_jets c
  obtain ⟨_,_,jet⟩ := jets 0
  let K := max W (T + |(1/7:ℝ)| * (T+T))
  refine ⟨min r₁ (min r₂ 1),K,max V U,lt_min hr₁ (lt_min hr₂ zero_lt_one),
    hW.trans_le (le_max_left _ _),hV.trans_le (le_max_left _ _),?_⟩
  intro x U' a C₀ m b ℓ d A P t ht htr hMS hS j hℓ hβ hb u hu y v hy hw hv hs hY
  have hj := P.start.trans j.property
  have hVS := (mul_le_mul_of_nonneg_right (le_max_left V U) (pow_nonneg ht.le 7)).trans hMS
  have hUS := (mul_le_mul_of_nonneg_right (le_max_right V U) (pow_nonneg ht.le 7)).trans hMS
  obtain ⟨ht₁,hrest⟩ := le_min_iff.mp htr
  obtain ⟨ht₂,ht₃⟩ := le_min_iff.mp hrest
  constructor
  · have h := (jet d P ht ht₂ hUS hS j (by omega) hℓ hβ hb _ hY).1
    rw [← Real.norm_eq_abs]
    exact h.value.value.trans ((mul_le_of_le_one_right hW.le
      (pow_le_one₀ ht.le ht₃)).trans (le_max_left _ _))
  have hSat (n : ℕ) (hn : n ≤ j.val) (z : ℝ)
      (hz : z ∈ Icc (-(P.b₀*a^3)) (P.b₀*a^3)) :
      |iteratedDeriv n (P.words j).saturation.eval z - iteratedDeriv n id z| ≤
        Real.exp (-8*(j.val:ℝ)^4)*(P.b₀*a^3) := by
    simpa only [mul_assoc] using (P.words j).saturation_jets n hn z hz
  have atEdge {q : ℝ} (hq : 1 ≤ q) :=
    copy hj (P.lower j j.property) (P.upper j j.property) hℓ ht₁ hVS hS hβ hb
      (P.words j).saturation hSat hq hu hy hw hv hs hY
  have one := atEdge (q := 1) le_rfl
  have two := atEdge (q := 2) (by norm_num)
  unfold newtonPhysicalMiddle newtonPlateauMiddle
  refine (one.add ((one.sub two).const_mul (1/7))).mono ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (newton_low_price_nonneg u y v))
  exact le_of_eq (by ring)

end QG.Scalar.Laboratory
