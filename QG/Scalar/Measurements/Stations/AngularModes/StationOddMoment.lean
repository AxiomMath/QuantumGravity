import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMix
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMenu

/-! Polynomial moments of finite odd angular mixtures. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Synthesize a potential using one coefficient for each column. -/
noncomputable def stationPotentialSum {ι : Type} [Fintype ι] (g : ι → Function3) (a : ι → ℝ)
    (x : Space3) := ∑ i, a i * g i x

/-- The polynomially weighted odd moment of a single angular potential. -/
noncomputable def stationOddMoment (P : Polynomial ℝ) (f : Function3) : ℝ :=
  ∫ n : Angle, f n.val * QG.Scalar.Laboratory.applyAngularPoly (P * QG.Scalar.Laboratory.angularFactorPoly) f n.val ∂solid

private theorem stationPotentialSum_smooth {ι : Type} [Fintype ι] (g : ι → Function3)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a : ι → ℝ) :
    ContDiff ℝ ∞ (stationPotentialSum g a) :=
  ContDiff.sum (fun i _ => ContDiff.const_smul (a i) (hg i))

private theorem stationPotentialSum_read {ι : Type} [Fintype ι] (g : ι → Function3)
    (hg : ∀ i, Continuous (g i)) (a : ι → ℝ) (m : ModeIndex) :
    stationOddColumn Barriers.modes (stationPotentialSum g a) m =
      ∑ i, a i * stationOddColumn Barriers.modes (g i) m := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let := h
    simp [stationPotentialSum, stationOddColumn, readScalar]
  | inr h =>
    obtain ⟨j⟩ := h
    exact stationAngularMix_read g (Matrix.of fun i _ => a i) Barriers.modes hg j m

private theorem stationPotentialSum_tsupport {ι : Type} [Fintype ι] (g : ι → Function3)
    (a : ι → ℝ) {U : Set Space3}
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U) :
    tsupport (stationPotentialSum g a) ⊆ U := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let := h
    change tsupport (fun x => ∑ i, a i * g i x) ⊆ U
    simp
  | inr h =>
    obtain ⟨j⟩ := h
    exact (stationAngularMix_support g (Matrix.of fun i _ => a i) hg j).2.2

/-- Parseval gives the polynomial moment of the synthesized potential. -/
theorem stationOddMoment_hasSum {ι : Type} [Fintype ι] (g : ι → Function3)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a : ι → ℝ) (P : Polynomial ℝ) :
    HasSum (fun m => P.eval (angular m) * (∑ i, a i * stationOddColumn Barriers.modes (g i) m)^2)
      (stationOddMoment P (stationPotentialSum g a)) := by
  have hSmooth := stationPotentialSum_smooth g hg a
  refine (stationOddColumn_gram P hSmooth.continuous hSmooth).congr_fun fun m => ?_
  rw [stationPotentialSum_read g (fun i => (hg i).continuous) a m]
  ring

/-- Disjoint disks contribute additively to the polynomially weighted moment. -/
theorem StationOddMenu.moment {N : ℕ} {k : Scale N} {O : Fin 5 → Disk} (M : StationOddMenu k O)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (a : Fin k.cols × Fin k.s × Fin 5 → ℝ) (P : Polynomial ℝ) :
    HasSum (fun m => P.eval (angular m) * (∑ i, a i * M.column i m)^2)
      (∑ d : Fin 5, stationOddMoment P
        (stationPotentialSum (M.test d) (fun j => a (j.1,j.2,d)))) := by
  let u (d : Fin 5) := stationPotentialSum (M.test d) (fun j => a (j.1, j.2, d))
  let r (d : Fin 5) (m : ModeIndex) := stationOddColumn Barriers.modes (u d) m
  have hSmooth (d : Fin 5) : ContDiff ℝ ∞ (u d) :=
    stationPotentialSum_smooth _ (fun j => (M.supported d j).1) _
  have hSupport (d : Fin 5) : tsupport (u d) ⊆ (O d).region :=
    stationPotentialSum_tsupport _ _ (M.supported d)
  have hPair (d e : Fin 5) :
      HasSum (fun m => r d m * (P.eval (angular m) * r e m))
        (if d = e then stationOddMoment P (u d) else 0) := by
    by_cases h : d = e
    · subst e
      rw [ite_eq_left rfl]
      exact stationOddColumn_gram P (hSmooth d).continuous (hSmooth d)
    · rw [ite_eq_right h]
      exact stationOddColumn_separated P (hSmooth d).continuous (hSmooth e)
        ((hO h).mono (hSupport d) (hSupport e))
  have hSum : HasSum (fun m => ∑ d, ∑ e, r d m * (P.eval (angular m) * r e m))
      (∑ d, ∑ e, if d = e then stationOddMoment P (u d) else 0) :=
    hasSum_sum (s := Finset.univ) fun d _ =>
      hasSum_sum (s := Finset.univ) fun e _ => hPair d e
  have hDiagonal (d : Fin 5) :
      (∑ e : Fin 5, if d = e then stationOddMoment P (u d) else 0) = stationOddMoment P (u d) := by
    simp
  simp only [hDiagonal] at hSum
  have hTotal (m : ModeIndex) : (∑ i, a i * M.column i m) = ∑ d, r d m := by
    calc
      _ = ∑ i : (Fin k.cols × Fin k.s) × Fin 5, a (i.1.1, i.1.2, i.2) *
          M.column (i.1.1, i.1.2, i.2) m :=
        ((Equiv.prodAssoc (Fin k.cols) (Fin k.s) (Fin 5)).sum_comp
          (fun i => a i * M.column i m)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun d _ => ?_
        exact (stationPotentialSum_read (M.test d) (fun j => (M.supported d j).1.continuous)
          (fun j => a (j.1, j.2, d)) m).symm
  refine hSum.congr_fun fun m => ?_
  symm
  calc
    _ = (∑ d, r d m) * (P.eval (angular m) * ∑ e, r e m) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [hTotal m]
      ring

end QG.Scalar.Measurements.Stations
