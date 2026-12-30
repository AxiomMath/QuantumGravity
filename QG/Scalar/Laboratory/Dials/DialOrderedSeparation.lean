import QG.Boson.TensorTests

/-! Separation of ordered screened sector waves by pure physical products. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel Boson Boson.TensorTests

open private coordinateCutoff measurable_coordinateCutoff exists_coordinateCutoff
  localizedCoordinate localizedCoordinate_amplitude from QG.Boson.TensorTests

private theorem dialOrdered_rectangle_eq_zero {n : ℕ} {v : Sector n}
    (hv : ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => v k (Function.update i j a))
    (h : ∀ f : Fin n → Amp, (∀ j, Amplitude (f j)) → sectorInner (productSector f) v = 0)
    (a : Spins n) {s : Fin n → Set Space3} {m : Fin n → ℕ}
    (hs : ∀ j, MeasurableSet (s j)) (hsub : ∀ j, s j ⊆ coordinateCutoff (m j)) :
    ∫ k in Set.univ.pi s, v k a = 0 := by
  classical
  let f : Fin n → Amp := fun j => localizedCoordinate (a j) (s j)
  have htest := h f (fun j => localizedCoordinate_amplitude (a j) (hs j) (hsub j))
  have hk : ∀ᵐ k : Shell n ∂volume, ∀ j, k j ≠ 0 :=
    ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ => volume) j 0
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  rw [← htest]
  apply integral_congr_ae
  filter_upwards [hk, hv] with k hk hscreen
  by_cases hm : k ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hm]
    have hmem (j : Fin n) : k j ∈ s j := hm j (Set.mem_univ j)
    unfold productSector
    simp_rw [map_prod, show ∀ j b, f j (k j) b = screenCoordinate (a j) (k j) b by
      intro j b
      simp [f, localizedCoordinate, hmem j]]
    exact (sum_coordinate_products k a (v k) hk hscreen).symm
  · rw [Set.indicator_of_notMem hm]
    simp only [Set.mem_univ_pi, not_forall] at hm
    obtain ⟨j, hj⟩ := hm
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hprod : productSector f k b = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [f, localizedCoordinate, hj]
    simp [hprod]

/-- Pure products separate screened ordered waves under the original Lebesgue measure. -/
theorem dialOrdered_zero_of_products {n : ℕ} {v : Sector n} (hv : ∀ a, MemLp (fun k => v k a) 2 volume)
    (hScreen : ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => v k (Function.update i j a))
    (h : ∀ f : Fin n → Amp, (∀ j, Amplitude (f j)) → sectorInner (productSector f) v = 0) :
    v =ᵐ[volume] 0 := by
  have hloc (a : Spins n) (m : Fin n → ℕ) :
      ∀ᵐ k : Shell n ∂volume, k ∈ Set.univ.pi (fun j => coordinateCutoff (m j)) → v k a = 0 := by
    let B : Set (Shell n) := Set.univ.pi fun j => coordinateCutoff (m j)
    have hB : MeasurableSet B := MeasurableSet.univ_pi (fun j => measurable_coordinateCutoff (m j))
    have hBfinite : volume B < ∞ := by
      rw [show B = Set.univ.pi (fun j => coordinateCutoff (m j)) from rfl, volume_pi_pi]
      exact ENNReal.prod_lt_top (fun j _ =>
        (measure_mono (fun _ hk => hk.1)).trans_lt measure_closedBall_lt_top)
    have : IsFiniteMeasure ((volume : Measure (Shell n)).restrict B) := ⟨by simpa using hBfinite⟩
    apply (ae_restrict_iff' hB).1
    have hg : Integrable (fun k => v k a) ((volume : Measure (Shell n)).restrict B) :=
      ((hv a).restrict B).integrable (by norm_num)
    apply ae_zero_of_rectangles hg
    intro s hs
    rw [Measure.restrict_restrict (MeasurableSet.univ_pi hs)]
    change ∫ k in (Set.univ.pi s) ∩ (Set.univ.pi _), v k a = 0
    rw [← Set.pi_inter_distrib]
    exact dialOrdered_rectangle_eq_zero hScreen h a
      (fun j => (hs j).inter (measurable_coordinateCutoff (m j))) (fun _ => Set.inter_subset_right)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hloc a)] with k hk
  funext a
  choose m hm using (fun j => exists_coordinateCutoff (k j))
  exact hk a m (fun j _ => hm j)

end QG.Scalar.Laboratory
