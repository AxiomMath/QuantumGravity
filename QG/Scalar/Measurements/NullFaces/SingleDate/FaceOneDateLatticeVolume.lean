import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedSiteCount
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The sharp leading spatial count for the literal Fourier lattice in Volume V, Corollary
`sp:V:bose`. -/

noncomputable section

open MeasureTheory Set WithLp
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel

open private measurable_oneDateCoordinateBox from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedLattice

private def latticePoint (s : ℝ) (n : Fin 3 → ℤ) : Space3 :=
  toLp 2 (fun i => s * (n i : ℝ))

private def latticeCell (s : ℝ) (n : Fin 3 → ℤ) : Set Space3 :=
  ofLp ⁻¹' oneDateCoordinateBox (fun i => s * (n i : ℝ)) s

private theorem measurable_latticeCell (s : ℝ) (n : Fin 3 → ℤ) :
    MeasurableSet (latticeCell s n) :=
  (measurable_oneDateCoordinateBox _ _).preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable

private theorem volume_latticeCell {s : ℝ} (hs : 0 ≤ s) (n : Fin 3 → ℤ) :
    (volume : Measure Space3).real (latticeCell s n) = s ^ 3 := by
  unfold latticeCell Measure.real
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (measurable_oneDateCoordinateBox _ _).nullMeasurableSet]
  rw [oneDateCoordinateBox, Real.volume_pi_Ioc_toReal (fun _ => by linarith)]
  simp

private theorem latticeCell_disjoint {s : ℝ} (hs : 0 < s) :
    Pairwise (fun m n => Disjoint (latticeCell s m) (latticeCell s n)) := by
  intro n m h
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ m i := Function.ne_iff.mp h
  rw [disjoint_left]
  intro x hx hy
  have hx' := hx i (mem_univ i)
  have hy' := hy i (mem_univ i)
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hi' : (n i : ℝ) + 1 ≤ m i := by exact_mod_cast (show n i + 1 ≤ m i by omega)
    exact hy'.1.not_ge (hx'.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hi' hs.le]))
  · have hi' : (m i : ℝ) + 1 ≤ n i := by exact_mod_cast (show m i + 1 ≤ n i by omega)
    exact hx'.1.not_ge (hy'.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hi' hs.le]))

private theorem latticeCell_dist {s : ℝ} (hs : 0 ≤ s) {n : Fin 3 → ℤ}
    {x : Space3} (hx : x ∈ latticeCell s n) : ‖x - latticePoint s n‖ ≤ 2 * s := by
  have hi (i : Fin 3) : ‖(x - latticePoint s n) i‖ ≤ s := by
    have hxi := hx i (mem_univ i)
    change s * (n i : ℝ) < x i ∧ x i ≤ s * (n i : ℝ) + s at hxi
    change ‖x i - s * (n i : ℝ)‖ ≤ s
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxi.1.le)]
    exact sub_le_iff_le_add.mpr (by linarith [hxi.2])
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * s)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin 3, s ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) _)
    _ ≤ (2 * s) ^ 2 := by simp; nlinarith

/-- Any finite list of distinct reciprocal-lattice sites in a closed
spatial collar has at most its volume divided by the cell volume, with
a collar enlargement of twice the lattice spacing. -/
theorem oneDate_latticeBall_card_bound (S : Finset (Fin 3 → ℤ)) {s R : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) (h : ∀ n ∈ S, ‖toLp 2 (fun i => s * (n i : ℝ))‖ ≤ R) :
    (S.card : ℝ) * s ^ 3 ≤ (4 * Real.pi / 3) * (R + 2 * s) ^ 3 := by
  have hMeasure := measureReal_biUnion_finset
    (μ := (volume : Measure Space3)) (s := S) (f := latticeCell s)
    (fun _ _ _ _ hij => latticeCell_disjoint hs hij) (fun n _ => measurable_latticeCell s n)
    (fun n _ => by
      have hv := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
        (measurable_oneDateCoordinateBox (fun i => s * (n i : ℝ)) s).nullMeasurableSet
      rw [latticeCell, hv, oneDateCoordinateBox, Real.volume_pi_Ioc]
      exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top))
  have hSubset : (⋃ n ∈ S, latticeCell s n) ⊆ Metric.closedBall (0 : Space3) (R + 2 * s) := by
    intro x hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb := norm_add_le (x - latticePoint s n) (latticePoint s n)
    rw [sub_add_cancel] at hb
    have hn' : ‖latticePoint s n‖ ≤ R := h n hn
    exact hb.trans (by linarith [latticeCell_dist hs.le hx, hn'])
  have hBound : (volume : Measure Space3).real (Metric.closedBall 0 (R + 2 * s)) =
      (4 * Real.pi / 3) * (R + 2 * s) ^ 3 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  calc
    _ = (volume : Measure Space3).real (⋃ n ∈ S, latticeCell s n) := by
      rw [hMeasure]
      simp_rw [volume_latticeCell hs.le]
      simp [nsmul_eq_mul]
    _ ≤ _ := hBound ▸ measureReal_mono hSubset (isCompact_closedBall _ _).measure_ne_top


/-- The three physical polarizations on a single tagged cube have the
Euclidean ball's leading coefficient and an explicit quadratic boundary
term. The estimate counts the original selected Fourier sites. -/
theorem oneDateCollarSites_card_sharp_singleton {ι : Type} (side : ι → ℝ) (Q : ι)
    {R L d : ℝ} (hR : 0 ≤ R) (hs : 0 < side Q) (hu : side Q ≤ L * d) :
    let a := R * side Q / (2 * Real.pi)
    ((oneDateCollarSites side {Q} R L d).card : ℝ) ≤
      4 * Real.pi * a ^ 3 + 4 * Real.pi * (6 * a ^ 2 + 12 * a + 8) := by
  intro a
  let C := oneDateCollarSites side {Q} R L d
  let S := C.image Prod.snd
  let s := 2 * Real.pi / side Q
  have hs' : 0 < s := by
    unfold s
    positivity
  have hmem (i : OneDateSiteLabel ι) (hi : i ∈ C) :
      i.1.1 = Q ∧ ‖(oneDateLatticeSite side i.1 i.2).position‖ ≤ R := by
    have hpos : ∀ Q' ∈ ({Q} : Finset ι), 0 < side Q' := by simpa
    have hcap : ∀ Q' ∈ ({Q} : Finset ι), side Q' ≤ L * d := by simpa
    simpa only [Finset.mem_singleton] using (mem_oneDateCollarSites side hR hpos hcap i).mp hi
  have hNorm : ∀ n ∈ S, ‖toLp 2 (fun i => s * (n i : ℝ))‖ ≤ R := by
    intro n hn
    obtain ⟨⟨⟨Q',p⟩,j⟩, hj, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hQ, hBound⟩ := hmem _ hj
    change Q' = Q at hQ
    subst Q'
    exact hBound
  have hCard : C.card ≤ 3 * S.card := by
    have hInj : Set.InjOn (fun i : OneDateSiteLabel ι => (i.1.2, i.2)) (↑C : Set _) := by
      intro i hi j hj h
      exact Prod.ext
        (Prod.ext ((hmem i hi).1.trans (hmem j hj).1.symm) (congrArg Prod.fst h))
        (congrArg (fun p : Fin 3 × (Fin 3 → ℤ) => p.2) h)
    have h := Finset.card_le_card_of_injOn (fun i : OneDateSiteLabel ι => (i.1.2, i.2))
      (t := (Finset.univ : Finset (Fin 3)) ×ˢ S)
      (fun i hi => by
        change (i.1.2, i.2) ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩) hInj
    rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  have hVol := oneDate_latticeBall_card_bound S hs' hR hNorm
  have ha : R + 2 * s = (a + 2) * s := by
    unfold a s
    field_simp
  rw [ha, mul_pow, ← mul_assoc] at hVol
  have hCount := le_of_mul_le_mul_right hVol (by positivity : 0 < s ^ 3)
  have hC : (C.card : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hCard
  change (C.card : ℝ) ≤ _
  calc
    _ ≤ 3 * ((4 * Real.pi / 3) * (a + 2) ^ 3) :=
      hC.trans (mul_le_mul_of_nonneg_left hCount (by norm_num))
    _ = _ := by ring

end QG.Scalar.Laboratory
