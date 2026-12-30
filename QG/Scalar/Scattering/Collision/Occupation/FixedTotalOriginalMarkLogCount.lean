import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogBound
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightNearBand
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution

/-! Exact original-mark jet cut matrices and their strict occupation-weight bound. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral BoundedInteraction

open private Occupied cut cut_apply cut_inner compression compression_apply
  fixedTotalOccupationAction from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private dense_fixedTotalCoreRange from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore

set_option maxHeartbeats 600000 in
theorem exists_fixedTotalOriginalMarkLog_cut_weighted_with_core (A : CollisionData) (c : Constants)
    (order : ℕ) (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ b : ℕ,
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ δ →
      let H := fixedTotalOccupationSumHilbert P hP
      ∃ F : FiniteCount.Action H,
        (∀ N (u : H.E), u ∈ F.core N ↔ ∀ n > N, u n = 0) ∧
        (∀ N (u v : H.E), ⟪v, F.compression N u⟫_ℂ =
          fixedTotalOccupationCoreElement (originalMarkRelativeLogBlock A c order) (cut N u) (cut N v)) ∧
        ∀ {α β : ℝ} (hβ : 0 ≤ β) (hgap : β < α) (N L : ℕ),
          ‖(fixedTotalWeightCut β hβ L).comp
              ((F.compression N).comp (fixedTotalWeightDecode α (hβ.trans hgap.le)))‖ ≤
            3 * (C * P.1^3 * (1 + |Real.log P.1|)^b) *
              Real.exp β * (2 + (α-β)⁻¹) := by
  obtain ⟨δ, hδ, K, hK, b, h⟩ := exists_fixedTotalOriginalMarkLog_small_bound A c order hA
  let C := 2*K+1
  refine ⟨δ, hδ, C, by unfold C; positivity, b, ?_⟩
  intro P hP hPδ H
  let D := fixedTotalFiniteOccupations P hP
  let M := originalMarkRelativeLogBlock A c order
  let w := P.1^3 * (1 + |Real.log P.1|)^b
  have hP₀ : 0 < P.1 := (norm_nonneg _).trans_lt hP
  let J := C * w
  have hJ : 0 < J := by unfold J C w; positivity
  have hM := originalMarkRelativeLogBlock_support A c order
  have hs := symmetric_originalMarkRelativeLogBlock A c order
  have hPband : P.1 ∈ Ioc (0 : ℝ) δ := ⟨hP₀, hPδ⟩
  have hw₀ : 0 ≤ w := by unfold w; positivity
  have hdata (n : ℕ) (u v : H.E) := h P.1 hPband hP le_rfl n u v
  have hI : ∀ N, FixedTotalCompressionIntegrable M P hP N :=
    fixedTotalMarked_compressionIntegrable M hM
      (fun n u v => (hdata n u v).1) (fun n u v => (hdata n u v).2.1)
  have hcol₀ := fixedTotalMarkedCore_column_bound M hM (mul_nonneg hK hw₀)
    (fun n u v => by simpa only [w, mul_assoc] using (hdata n u v).2.2.1)
    (fun n u v => by simpa only [w, mul_assoc] using (hdata n u v).2.2.2)
  have hcol (n : ℕ) (u v : D) (hu : ∀ m > n, u.val m = 0) :
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ J * ((n : ℝ)+1) * ‖u‖ * ‖v‖ := by
    refine (hcol₀ n u v hu).trans ?_
    have hJ' : 2 * (K*w) ≤ J := by unfold J C; nlinarith only [hw₀]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJ' (by positivity)) (norm_nonneg _)) (norm_nonneg _)
  have hB (u : D) : ∃ K' : ℝ, ∀ v : D, ‖fixedTotalOccupationCoreElement M u v‖ ≤ K' * ‖v‖ :=
    ⟨J * ((u.property.choose : ℝ)+1) * ‖u‖,
      fun v => hcol u.property.choose u v u.property.choose_spec⟩
  let T := fixedTotalOccupationCoreOperator M hs hI hB
  have hnorm (N : ℕ) (u : T.domain) (hu : u.val ∈ Occupied N) :
      ‖T u‖ ≤ J * ((N : ℝ)+1) * ‖u‖ :=
    rieszCoreOperator_norm_le dense_fixedTotalCoreRange
      (fixedTotalOccupationCoreForm M hs hI) hB u (J * ((N : ℝ)+1) * ‖u‖)
      (by positivity) (fun v => hcol N u v hu)
  let hprop (n : ℕ) (u : T.domain) (hu : u.val ∈ Occupied n) : T u ∈ Occupied (n+1) :=
    fixedTotalOccupationCoreOperator_upper_step M hs hI hB
      (fixedTotalMarked_upper_step M hM) u hu
  let F := fixedTotalOccupationAction T rfl
    (fixedTotalOccupationCoreOperator_symmetric M hs hI hB) hJ hnorm hprop
  have hcut (N : ℕ) (u : H.E) : F.compression N u ∈ F.core N := by
    intro j hj
    change compression T rfl J hJ.le hnorm N u j = 0
    rw [compression_apply (P := P) (hP := hP) T rfl J hJ.le hnorm N u,
      cut_apply, ite_eq_right (Nat.not_le_of_lt hj)]
  refine ⟨F, (fun _ _ => Iff.rfl), ?_, ?_⟩
  · intro N u v
    let z : T.domain := ⟨(cut N u : H.E), (cut N u).property⟩
    have he : F.compression N u = (cut N (T z) : H.E) :=
      compression_apply (P := P) (hP := hP) T rfl J hJ.le hnorm N u
    calc
      ⟪v, F.compression N u⟫_ℂ = ⟪v, (cut N (T z) : H.E)⟫_ℂ := by rw [he]
      _ = ⟪(cut N v : H.E), T z⟫_ℂ := (cut_inner N v (T z)).symm
      _ = _ := fixedTotalOccupationCoreOperator_inner M hs hI hB (cut N u) (cut N v)
  · intro α β hβ hgap N L
    have hnorm := norm_fixedTotal_weighted_oneStep_compression hβ hgap F
      (fun _ _ => Iff.rfl) hcut N L
    change _ ≤ 3 * (C * P.1^3 * (1 + |Real.log P.1|)^b) * Real.exp β * (2 + (α-β)⁻¹)
    simpa only [F, fixedTotalOccupationAction, J, w, mul_assoc] using hnorm

theorem exists_fixedTotalOriginalMarkLog_cut_weighted (A : CollisionData) (c : Constants)
    (order : ℕ) (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ b : ℕ,
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ δ →
      let H := fixedTotalOccupationSumHilbert P hP
      ∃ F : FiniteCount.Action H,
        (∀ N (u v : H.E), ⟪v, F.compression N u⟫_ℂ =
          fixedTotalOccupationCoreElement (originalMarkRelativeLogBlock A c order) (cut N u) (cut N v)) ∧
        ∀ {α β : ℝ} (hβ : 0 ≤ β) (hgap : β < α) (N L : ℕ),
          ‖(fixedTotalWeightCut β hβ L).comp
              ((F.compression N).comp (fixedTotalWeightDecode α (hβ.trans hgap.le)))‖ ≤
            3 * (C * P.1^3 * (1 + |Real.log P.1|)^b) *
              Real.exp β * (2 + (α-β)⁻¹) := by
  obtain ⟨δ,hδ,C,hC,b,h⟩ := exists_fixedTotalOriginalMarkLog_cut_weighted_with_core A c order hA
  refine ⟨δ,hδ,C,hC,b,?_⟩
  intro P hP hPδ H
  obtain ⟨F,_,hPair,hNorm⟩ := h hP hPδ
  exact ⟨F,hPair,hNorm⟩

end QG.Scalar.Scattering
