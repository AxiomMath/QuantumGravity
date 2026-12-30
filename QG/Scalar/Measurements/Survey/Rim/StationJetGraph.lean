import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.JetUniform
import QG.Scalar.Geometry.Flow.ReadingJetWords

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

theorem stationJet_graph {c : Constants} (F : EinsteinFlow c) (m n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∃ K ≥ (1:ℝ), ∀ {y : Amp}, inBall r y →
    SmoothEnergy y → xNorm (m+3) y ≤ M →
    ∀ {u : Fin n → Amp}, (∀ i, SmoothEnergy (u i)) → ∀ e : Fin n,
    (∀ i, i ≠ e → xNorm (m+2) (u i) ≤ M) →
    SmoothEnergy (F.gradient.jet y u) ∧
      xNorm m (F.gradient.jet y u) ≤ K * xNorm m (u e) := by
  classical
  let G := F.gradient
  obtain ⟨r, hr, hrG, hUniform⟩ := G.jet_uniform
  obtain ⟨C, hC, hUniform⟩ := hUniform (n + m)
  choose J hJ hWord using fun l => G.jet_word_weak_bound (N := n + m) hM hC.le l
  let W := ∑ l ∈ Finset.range (m + 1), J l
  refine ⟨r, hr, hrG, max 1 ((4 : ℝ) ^ m * W), le_max_left _ _, ?_⟩
  intro y hy hys hyM u hu e he
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le hrG⟩
  have hSmooth := G.jet_smoothEnergy hyG hys hu
  have hWords (l : ℕ) (hl : l ≤ m) (a : Fin l → Axis) :
      X 0 (spatialWord a (G.jet y u)) ∧ normAmp (spatialWord a (G.jet y u)) ≤ W * xNorm m (u e) := by
    have hyM' : xNorm (l + 3) y ≤ M :=
      (lower_X (Nat.add_le_add_right hl 3) (hys (m + 3))).2.trans hyM
    have he' (i : Fin n) (hi : i ≠ e) : xNorm (l + 2) (u i) ≤ M :=
      (lower_X (Nat.add_le_add_right hl 2) (hu i (m + 2))).2.trans (he i hi)
    have hJW : J l ≤ W :=
      Finset.single_le_sum (fun j _ => hJ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    refine ⟨smooth_spatialWord hSmooth a 0, ?_⟩
    exact (hWord l (Nat.add_le_add_left hl n) hyG hys hyM' (hUniform y hy) hu e he' a).trans
      (mul_le_mul hJW (lower_X hl (hu e m)).2 (xNorm_nonneg _ _)
        (le_trans (hJ l) hJW))
  refine ⟨hSmooth, ?_⟩
  calc
    _ ≤ (4 : ℝ) ^ m * (W * xNorm m (u e)) := (xNorm_bound_of_spatialWord m hWords).2
    _ = (4 : ℝ) ^ m * W * xNorm m (u e) := (mul_assoc ..).symm
    _ ≤ max 1 ((4 : ℝ) ^ m * W) * xNorm m (u e) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (xNorm_nonneg _ _)

end QG.Scalar.Measurements.Stations
