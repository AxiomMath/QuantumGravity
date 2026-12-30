import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthLow
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthCut
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthDefect
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularAnnulus

/-! Full angular error of the joined degree and azimuthal cut. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- On the retained degrees the azimuthal gap controls every removed
component. Above the annulus the full degree estimate controls the
projection as well. One extra power absorbs passage from rotated
coefficients to the original components. -/
theorem stationAzimuth_column {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ X ≥ (1:ℝ), ∀ {a D δ K : ℝ}, 0 < a → 0 < D → X*(a+a)^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {ε : ℕ → ℝ}, (∀ N, 0 < ε N) → rapid atTop (fun n : ℕ => (n:ℝ)) ε →
      ∀ r : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} {W : ℕ → ℝ}
        (M : StationAngularMenu T a a a a K W (ε N) k),
        (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (q : Finset ℕ), (∀ l : ℕ, a/2*N ≤ (l:ℝ) → (l:ℝ) ≤ D*N → l ∈ q) →
        ∀ (B : StationAzimuthBasis modes) (j : Fin k.cols × Fin k.s × Fin 5) (m : ModeIndex),
          let f := M.menu.column j
          ((N:ℝ)+m.degree)^r * |f m - B.cut (stationAzimuthWindow N a j.2.1) q f m| ≤ C := by
  obtain ⟨X,hX,hAnn⟩ := stationAngularAnnulus T
  refine ⟨X,hX,?_⟩
  intro a D δ K ha hD hHi hδ hK ε hε hr r
  have hlo : 2*(a/2)^2 < a^2 := by nlinarith only [sq_pos_of_pos ha]
  obtain ⟨A,hA,hFull⟩ := hAnn (add_pos ha ha) ha (half_pos ha) hD hlo hHi hδ hK (r+1)
  obtain ⟨L,hL,hLow⟩ := stationAzimuth_low T ha hD hδ hK hε hr (r+1)
  refine ⟨2*(A+L),by positivity,?_⟩
  filter_upwards [hLow] with N hN
  intro k W M hc q hq B j m f
  let S := stationAzimuthWindow N a j.2.1
  let t := (N:ℝ)+m.degree
  have hn : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr M.grid.scale
  have ht : 1 ≤ t := hn.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht₀ := zero_lt_one.trans_le ht
  have hAnn' := hFull M le_rfl le_rfl le_rfl hc j
  apply le_of_mul_le_mul_left _ ht₀
  rw [← mul_assoc,← pow_succ']
  by_cases hm : m.degree ∈ q
  · let z := fun l => f {m with component := l}
    have hDef := stationAzimuth_defect (B.R m.degree) (B.w m.degree) (B.rows _) (B.cols _)
      S z (pow_nonneg ht₀.le (r+1)) (add_nonneg hA hL)
    have hB : t^(r+1) * |f m - B.retain S f m| ≤
        (Fintype.card (Fin (2*m.degree+1)):ℝ) * (A+L) := by
      refine hDef ?_ m.component
      rcases le_or_gt (m.degree:ℝ) (D*N) with hl | hl
      · exact Or.inl fun i hi => (hN M hc B j m hl i hi).trans (le_add_of_nonneg_left hA)
      · exact Or.inr fun i => (hAnn' {m with component := i} (Or.inr hl)).trans
          (le_add_of_nonneg_right hL)
    have hcard : (Fintype.card (Fin (2*m.degree+1)):ℝ) ≤ t*2 := by
      rw [Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      unfold t
      linarith only [hn]
    rw [StationAzimuthBasis.cut,ite_eq_left hm,← mul_assoc t]
    exact hB.trans (mul_le_mul_of_nonneg_right hcard (add_nonneg hA hL))
  · have hout : (m.degree:ℝ) < a/2*N ∨ D*N < (m.degree:ℝ) := by
      by_contra! he
      exact hm (hq m.degree he.1 he.2)
    rw [StationAzimuthBasis.cut,ite_eq_right hm,sub_zero]
    exact (hAnn' m hout).trans ((show A ≤ 2*(A+L) from by linarith only [hA,hL]).trans
      (le_mul_of_one_le_left (by positivity) ht))

end QG.Scalar.Measurements.Stations
