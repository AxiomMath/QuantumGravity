import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePhysicalGraph
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePrefixGraphs

/-! The physical one-particle Gram on the weighted white graph. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Removal
open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

private def energyWeight (hbar : ℝ) (p : Space3) : ℝ := Real.sqrt (hbar * ‖p‖)

private theorem energyWeight_le_graph (hbar : ℝ) (p : Space3) :
    |energyWeight hbar p| ≤ |whiteGraphWeight hbar p| := by
  unfold energyWeight whiteGraphWeight
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

private theorem whiteEnergy_le (hbar : ℝ) :
    whiteWeightedDomain (whiteGraphWeight hbar) ≤ whiteWeightedDomain (energyWeight hbar) := by
  intro u hu
  exact (whiteWeighted_of_support (w := energyWeight hbar)
    (by unfold energyWeight; fun_prop) zero_le_one (s := univ) (v := whiteGraphWeight hbar)
    (fun p _ => by simpa only [one_mul] using energyWeight_le_graph hbar p)
    ⟨u, hu⟩ (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)).choose

def whiteEnergyMap (hbar : ℝ) : whiteWeightedDomain (whiteGraphWeight hbar) →ₗ[ℝ] RealFrameAmbient :=
  (whiteWeightedMap (energyWeight hbar)).comp
    (Submodule.inclusion (whiteEnergy_le hbar))

theorem whiteEnergyMap_le {hbar : ℝ} (u : whiteWeightedDomain (whiteGraphWeight hbar)) :
    ‖whiteEnergyMap hbar u‖ ≤ ‖whiteWeightedMap (whiteGraphWeight hbar) u‖ := by
  obtain ⟨hu, h⟩ := whiteWeighted_of_support (w := energyWeight hbar)
    (by unfold energyWeight; fun_prop) zero_le_one (s := univ) (v := whiteGraphWeight hbar)
    (fun p _ => by simpa only [one_mul] using energyWeight_le_graph hbar p)
    u (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)
  rw [one_mul] at h
  exact h

private theorem whiteEnergyMap_ae {hbar : ℝ} (u : whiteWeightedDomain (whiteGraphWeight hbar)) :
    ⇑(whiteEnergyMap hbar u) =ᵐ[volume] fun p => energyWeight hbar p • whiteVal u.val p :=
  whiteWeightedMap_ae _ ⟨u.val, whiteEnergy_le hbar u.property⟩

private theorem whiteEnergyPoint_inner {hbar : ℝ} (hh : 0 ≤ hbar) (u v : realFrameSpace) (p : Space3) :
    ⟪energyWeight hbar p • whiteVal u p, energyWeight hbar p • whiteVal v p⟫_ℂ =
      (hbar * ‖p‖ : ℝ) * ∑ a : Component, conj (configuration u p a) * configuration v p a := by
  have hs := Real.sq_sqrt (mul_nonneg hh (norm_nonneg p))
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [RCLike.inner_apply']
  change conj ((energyWeight hbar p : ℂ) * frameRep u p a) *
      ((energyWeight hbar p : ℂ) * frameRep v p a) = _
  have he : ((energyWeight hbar p : ℝ) : ℂ) ^ 2 = ((hbar * ‖p‖ : ℝ) : ℂ) := by
    exact_mod_cast hs
  rw [← he]
  by_cases ha : a = sc
  · subst a
    simp only [configuration, undoScalar, ite_true, map_mul, Complex.conj_ofReal,
      map_neg, Complex.conj_I, neg_neg]
    calc
      _ = ((energyWeight hbar p : ℝ) : ℂ) ^ 2 * (-(Complex.I ^ 2)) *
          (conj (frameRep u p sc) * frameRep v p sc) := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  · simp only [configuration, undoScalar, ha, ite_false, map_mul, Complex.conj_ofReal]
    ring

/-- Each physical momentum-and-spin Gram entry is an inner product of weighted
white vectors. The scalar configuration rotation cancels in the pairing. -/
theorem cylinderEnergyGram_eq_whiteEnergy {n : ℕ} (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (i j : Fin n) (hi : b i.val ∈ whiteWeightedDomain (whiteGraphWeight hbar))
    (hj : b j.val ∈ whiteWeightedDomain (whiteGraphWeight hbar)) :
    cylinderEnergyGram b hbar i j = ⟪whiteEnergyMap hbar ⟨b i.val, hi⟩,
      whiteEnergyMap hbar ⟨b j.val, hj⟩⟫_ℂ := by
  rw [cylinderEnergyGram_eq_integral b hh i j (energyMode_memLp_of_whiteGraph hh b i hi)
    (energyMode_memLp_of_whiteGraph hh b j hj), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [whiteEnergyMap_ae ⟨b i.val, hi⟩, whiteEnergyMap_ae ⟨b j.val, hj⟩]
    with p hpi hpj
  rw [hpi, hpj, whiteEnergyPoint_inner hh]

/-- The full cubic Gram with a finite real coefficient array is a sum of
squared norms of the weighted rows. -/
theorem cylinderEnergyGram_row_square {n : ℕ} (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (he : ∀ i : Fin n, b i.val ∈ whiteWeightedDomain (whiteGraphWeight hbar))
    (a : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b hbar i j *
      ((a i * a j : ℝ) : ℂ)) =
      ((‖∑ i : Fin n, a i • whiteEnergyMap hbar ⟨b i.val, he i⟩‖ ^ 2 : ℝ) : ℂ) := by
  let x : RealFrameAmbient := ∑ i : Fin n, a i • whiteEnergyMap hbar ⟨b i.val, he i⟩
  have hx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).trans (Complex.ofReal_pow _ _).symm
  change _ = ((‖x‖ ^ 2 : ℝ) : ℂ)
  rw [← hx]
  dsimp only [x]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cylinderEnergyGram_eq_whiteEnergy b hh i j (he i) (he j)]
  let ei := whiteEnergyMap hbar ⟨b i.val, he i⟩
  let ej := whiteEnergyMap hbar ⟨b j.val, he j⟩
  change ⟪ei, ej⟫_ℂ * ((a i * a j : ℝ) : ℂ) =
    ⟪(a i : ℂ) • ei, (a j : ℂ) • ej⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Rearrange the full Wick covariance, with all off-diagonal Gram entries
retained. The coefficient array can be any real finite tensor. -/
theorem cylinderEnergyGram_rows {n : ℕ} (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (he : ∀ i : Fin n, b i.val ∈ whiteWeightedDomain (whiteGraphWeight hbar))
    (B : Fin n → Fin n → Fin n → ℝ) (t : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b hbar i j *
        ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ)).re =
      18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n,
        ‖∑ i : Fin n, B i a d • whiteEnergyMap hbar ⟨b i.val, he i⟩‖ ^ 2 := by
  have h (i j : Fin n) :
      cylinderEnergyGram b hbar i j *
        ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ) =
      ((18 * t ^ 2 : ℝ) : ℂ) * ∑ a : Fin n, ∑ d : Fin n,
        cylinderEnergyGram b hbar i j * ((B i a d * B j a d : ℝ) : ℂ) := by
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    ring
  let M (i j a d : Fin n) :=
    cylinderEnergyGram b hbar i j * ((B i a d * B j a d : ℝ) : ℂ)
  have hswap : (∑ i, ∑ j, ∑ a, ∑ d, M i j a d) = ∑ a, ∑ d, ∑ i, ∑ j, M i j a d := by
    calc
      _ = ∑ i, ∑ a, ∑ j, ∑ d, M i j a d := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ d, M i j a d := Finset.sum_comm
      _ = ∑ a, ∑ d, ∑ i, ∑ j, M i j a d := by
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = ∑ i, ∑ d, ∑ j, M i j a d := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
  simp_rw [h]
  change (∑ i, ∑ j, ((18 * t ^ 2 : ℝ) : ℂ) * ∑ a, ∑ d, M i j a d).re = _
  simp_rw [← Finset.mul_sum]
  rw [hswap]
  simp_rw [M, cylinderEnergyGram_row_square b hh he]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

end QG.Scalar.Laboratory
