import QG.Scalar.Measurements.Stations.Rays.StationCapEnergy
import QG.Scalar.Measurements.Stations.Rays.StationCapDense

/-! Energy approximation for scalar modes and complete polar pairs. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Preserve the rim values while approximating the energy of a finite cap list. -/
theorem stationCapDenseList {d : ℝ} (hd : 0 < d)
    {F : Profile} (hF : ∀ j, (∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 (F j) s) ∧ F j 0 = 0)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Profile, (∀ j, ContDiff ℝ ∞ (G j) ∧ (∃ δ > (0:ℝ), ∀ x < δ, G j x = 0) ∧
      G j d = F j d) ∧ stationCapEnergy d (F-G) S P < ε := by
  classical
  let count : ℝ := (S.card : ℝ) + 2 * P.card
  let δ := ε / (1 + count)
  have hDen : 0 < 1 + count := by dsimp [count]; positivity
  have hδ : 0 < δ := div_pos hε hDen
  have hApprox (j : ModeIndex) :
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∃ e > (0:ℝ), ∀ x < e, g x = 0) ∧
        g d = F j d ∧ stationCapMode d (order true j) (F j - g) < δ := by
    obtain ⟨g,hg,hOff,hRim,_,hError⟩ :=
      stationCapDense hd (order true j) (hF j).1 (hF j).2 hδ
    exact ⟨g,hg,hOff,hRim,hError⟩
  choose G hSmooth hOff hRim hError using hApprox
  refine ⟨G,fun j => ⟨hSmooth j,hOff j,hRim j⟩,?_⟩
  have hScalar (j : ModeIndex) : stationCapMode d (order true j) ((F-G) j) ≤ δ :=
    (hError j).le
  have hPairOrder (m : StationPolarIndex) (i : Fin 2) :
      order true (seedMasterHighPair m.1.property m.2 i) = m.1.val := by
    have hDeg : (seedMasterHighPair m.1.property m.2 i).degree = m.1.val := by
      fin_cases i <;> rfl
    have hm := m.1.property
    have h₀ : m.1.val ≠ 0 := by omega
    have h₁ : m.1.val ≠ 1 := by omega
    simp [order,hDeg,h₀,h₁]
  calc
    stationCapEnergy d (F-G) S P ≤ (∑ _j ∈ S, δ) + ∑ _m ∈ P, ∑ _i : Fin 2, δ := by
      unfold stationCapEnergy
      refine add_le_add (Finset.sum_le_sum fun j _ => hScalar j) ?_
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ => ?_
      simpa only [hPairOrder m i] using hScalar (seedMasterHighPair m.1.property m.2 i)
    _ = count * δ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,count]
      ring
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hDen).2 (by nlinarith only [hε])

end QG.Scalar.Measurements.Stations
