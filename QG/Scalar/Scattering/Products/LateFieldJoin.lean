import QG.Scalar.Scattering.Products.FieldPhaseJoin
import QG.Scalar.Scattering.LateTime.Waves.LateColourFlight
import QG.Scalar.Scattering.LateTime.Waves.LateTreeAppend

/-! The finite field join appends the flight of one new group. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fieldJoin_symmetrize_addSlot_congr_right from QG.Scalar.Scattering.Products.FieldPhaseJoin

/-- Join a grouped flight with one further regular group in each of its occupations. -/
theorem late_field_join {H : Hilbert} (S : Sectors H) (r s n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b δ η D E : ℝ} {u v : ℝ → H.E}, 0 ≤ D → 0 ≤ E →
      LateColourFlight S n a b δ η u D →
      (∀ j, ∃ w : Sector j, LateTreeProfile w δ E ∧ LateGroupBand (fun _ => (0 : Fin 1)) w a b ∧
        ∀ t, S.wave j (v t) =ᵐ[volume] lateGroupMode (fun _ => (0 : Fin 1)) w t) →
      LateColourFlight S (n+1) a b δ η
        (fun t => fieldJoin S r s (orderedPure (u t) (v t))) (C*D*E) := by
  let I := (Finset.range (r+1)).product (Finset.range (s+1))
  let P (ij : ℕ × ℕ) : ℝ := Real.sqrt (((ij.1+ij.2).choose ij.1 : ℕ) : ℝ)
  let C := 2 * ∑ ij ∈ I, P ij
  have hP (ij : ℕ × ℕ) : 0 ≤ P ij := Real.sqrt_nonneg _
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun ij _ => hP ij))
  refine ⟨C, hC, ?_⟩
  intro a b δ η D E u v hD hE hu hv
  let J (ij : ℕ × ℕ) (t : ℝ) := (orderedSplit S ij.1 ij.2).adjoint (orderedPure (u t) (v t))
  have hTerms (i j : ℕ) : LateColourFlight S (n+1) a b δ η (J (i,j)) (P (i,j)*(2*D*E)) := by
    intro m
    let d := P (i,j)
    by_cases hCount : m = i+j
    · subst m
      obtain ⟨w, hp, hb, hw⟩ := hv j
      have hFlight := ((hu i).append hE hp hb).symm.smul (d : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (hP (i,j))] at hFlight
      refine hFlight.congr fun t => ?_
      have hSymm := (fieldJoin_symmetrize_addSlot_congr_right (S.wave i (u t)) (hw t)).const_smul d
      have hWave := orderedSplit_adjoint_wave S i j (u t) (v t)
      filter_upwards [(hWave.trans hSymm).symm] with k hk
      funext spin
      exact (RCLike.real_smul_eq_coe_mul (K := ℂ) d _).symm.trans (congrFun hk spin)
    · have hBudget : 0 ≤ P (i,j)*(2*D*E) :=
        mul_nonneg (hP (i,j)) (mul_nonneg (mul_nonneg (by norm_num) hD) hE)
      refine (LateTreeFlight.zero.mono hBudget).congr fun t => ?_
      have hOther := orderedCount_wave_other S hCount (J (i,j) t)
      change S.wave m (orderedCount S (i+j) ((orderedSplit S i j).adjoint
        (orderedPure (u t) (v t)))) =ᵐ[volume] 0 at hOther
      rw [orderedSplit_adjoint_count S i j] at hOther
      exact hOther.symm
  have hSum := LateColourFlight.sum I (f := J) (C := fun ij => P ij*(2*D*E))
    (fun ij _ => hTerms ij.1 ij.2)
  have hPrice : (∑ ij ∈ I, P ij*(2*D*E)) = C*D*E := by
    dsimp only [C]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun ij _ => by ring)
  rw [hPrice] at hSum
  have hJoin (t : ℝ) : (∑ ij ∈ I, J ij t) = fieldJoin S r s (orderedPure (u t) (v t)) := by
    simp only [fieldJoin, sum_apply]
    exact Finset.sum_product' _ _ (fun i j => J (i,j) t)
  simpa only [hJoin] using hSum

end QG.Scalar.Scattering
