import QG.Scalar.Geometry.Radial.Evolution.RadialLinearProfileWords
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalLeibniz
import QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

/-! Commuting a finite local principal row without spending an extra
derivative in its L² remainder. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open private radial_word_add from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_word_partialD radial_word_sum from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice
open private radial_memLp_mul_of_sup from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The extra free derivative in a principal term gives membership in
L². The relative bound on its remainder uses only the six free words. -/
theorem radial_linear_native_row_price {ι : Type} [Fintype ι]
    (F : Phase) (c : Component) (b : Option Axis) (d : Function3)
    (coef u : ι → Function3) (k : ι → Axis) {B D G : ℝ}
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hd : RadialRateJets (D * G) d)
    (hc : ∀ j, RadialCoefficientJets B (coef j))
    (hu : ∀ j, RadialRateJets (2 * G) (u j))
    (hTop : ∀ j l, l.length ≤ 7 → MemLp (spatialDerivative (u j) l) 2 volume)
    (hZero : ∀ h : MemLp (d + ∑ j, coef j * partialD (u j) (k j)) 2 volume,
      radialLinearWord F c b [] (by simp) = h.toLp _) :
    ∀ l hl, ∃ R : RadialLinearL2, ‖R‖ ≤ (D + (Fintype.card ι : ℝ) * (128 * B)) * G ∧
      ⇑(radialLinearWord F c b l hl) =ᵐ[volume] fun x =>
        R x + ∑ j, coef j x * partialD (spatialDerivative (u j) l) (k j) x := by
  let V (j : ι) : Function3 := coef j * partialD (u j) (k j)
  let N : Function3 := d + ∑ j, V j
  have hVs (j : ι) (n : ℕ) : ContDiff ℝ n (V j) :=
    ((hc j).smooth n).mul (partialD_smooth ((hu j).smooth (n + 1)) (k j))
  have hSumSmooth (n : ℕ) : ContDiff ℝ n (∑ j, V j) := by
    rw [show (∑ j, V j) = (fun x => ∑ j, V j x) from
      funext fun x => Finset.sum_apply x _ _]
    exact ContDiff.sum (fun j _ => hVs j n)
  have hWord (l : List Axis) : spatialDerivative N l =
      spatialDerivative d l + ∑ j, spatialDerivative (V j) l := by
    rw [show N = d + ∑ j, V j from rfl, radial_word_add hd.smooth hSumSmooth,
      radial_word_sum Finset.univ (fun j _ => hVs j)]
  let E (j : ι) (l : List Axis) :=
    spatialDerivative (V j) l - coef j * spatialDerivative (partialD (u j) (k j)) l
  have hE (j : ι) (l : List Axis) (hl : l.length ≤ 6) :
      MemLp (E j l) 2 volume ∧ lpNorm (E j l) 2 volume ≤ 64 * (B * (2 * G)) :=
    radial_principal_leibniz_remainder (hc j) (hu j) hB (by positivity) (k j) l hl
  have hV (j : ι) (l : List Axis) (hl : l.length ≤ 6) :
      MemLp (spatialDerivative (V j) l) 2 volume := by
    have ht : MemLp (spatialDerivative (partialD (u j) (k j)) l) 2 volume := by
      change MemLp (List.foldr (fun i f => partialD f i) (partialD (u j) (k j)) l) 2 volume
      simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
        hTop j (l ++ [k j]) (by simp only [List.length_append, List.length_singleton]; omega)
    have hp := (radial_memLp_mul_of_sup ((hc j).smooth 0).continuous ht hB
      ((hc j).bound [] (by simp)) (le_refl _)).1
    change MemLp (coef j * spatialDerivative (partialD (u j) (k j)) l) 2 volume at hp
    simpa only [E, sub_add_cancel] using (hE j l hl).1.add hp
  have hN : SpatialLpJets 2 6 N := by
    refine ⟨fun n => (hd.smooth n).add (hSumSmooth n), fun l hl => ?_⟩
    rw [hWord]
    exact (hd.bound l hl).1.add (memLp_finsetSum' Finset.univ fun j _ => hV j l hl)
  intro l hl
  let e := spatialDerivative d l + ∑ j, E j l
  have hSum : MemLp (∑ j, E j l) 2 volume :=
    memLp_finsetSum' Finset.univ fun j _ => (hE j l hl).1
  have he : MemLp e 2 volume := (hd.bound l hl).1.add hSum
  refine ⟨he.toLp e, ?_, ?_⟩
  · rw [Lp.norm_toLp, toReal_eLpNorm]
    calc
      _ ≤ lpNorm (spatialDerivative d l) 2 volume + lpNorm (∑ j, E j l) 2 volume :=
        lpNorm_add_le (hd.bound l hl).1 (by norm_num)
      _ ≤ D * G + ∑ j : ι, 64 * (B * (2 * G)) :=
        add_le_add (hd.bound l hl).2 ((lpNorm_sum_le (s := Finset.univ)
          (fun j _ => (hE j l hl).1) (by norm_num)).trans
          (Finset.sum_le_sum fun j _ => (hE j l hl).2))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · rw [radial_linear_word_eq_of_spatial F c b N hN (hZero hN.value)]
    filter_upwards [(hN.mem l hl).coeFn_toLp, he.coeFn_toLp] with x hx hr
    rw [hx, hr, hWord]
    simp only [e, Pi.add_apply, Finset.sum_apply, E, Pi.sub_apply, Pi.mul_apply,
      radial_word_partialD (hu _).smooth, Finset.sum_sub_distrib]
    ring

end QG.Scalar.Geometry.Dirichlet
