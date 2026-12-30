import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellBump
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellCentres
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellWeight

/-! Permutation-symmetric length profiles in a common labelled chamber.
The single length order on the chamber makes the supporting permutation
unique. Consequently distinct cells stay disjoint after symmetrization. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff Topology

namespace QG.Scalar.Binding.HardCellSymmetric

open MovingHardQuotient HardCellGrid HardCellBump
open private order_isometry_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardHanded
open private vacancyLengthSort from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

variable {n : ℕ} {χ : Shell (n + 1) → ℝ} {F : Bands (n + 1)}
    {G : Set (Shell (n + 1))}

/-- Sum over all assignments of the seven distinguished lengths. -/
def profile (χ : Shell (n + 1) → ℝ) (e : Fin 7 ↪ Fin n)
    (y : Shell (n + 1)) (w : ℝ) (z : Shell (n + 1)) : ℝ :=
  ∑ π : Equiv.Perm (Fin (n + 1)), bump χ e y w (z ∘ π)

private theorem relabel_smooth (π : Equiv.Perm (Fin (n + 1))) :
    ContDiff ℝ ∞ (fun z : Shell (n + 1) => z ∘ π) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ Space3 (π i)

private theorem normalized_relabel {z : Shell (n + 1)}
    (hz : z ∈ normalizedShapeSpace (n + 1)) (π : Equiv.Perm (Fin (n + 1))) :
    z ∘ π ∈ normalizedShapeSpace (n + 1) :=
  ⟨(Equiv.sum_comp π z).trans hz.1, (Equiv.sum_comp π (fun i => ‖z i‖)).trans hz.2⟩

theorem smooth (hχ : ContDiff ℝ ∞ χ)
    (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ) :
    ContDiff ℝ ∞ (profile χ e y w) :=
  ContDiff.sum fun π _ => (bump_smooth hχ e y w).comp (relabel_smooth π)

theorem invariant (hχ : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (R ∘ z) = χ z)
    (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (π : Equiv.Perm (Fin (n + 1))) (z : Shell (n + 1)) :
    profile χ e y w (fun i => R (z (π i))) = profile χ e y w z := by
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro σ
  exact bump_rotation hχ e y w R (z ∘ π ∘ σ)

private theorem profile_range (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ) (z : Shell (n + 1)) :
    bump χ e y w z ≤ profile χ e y w z ∧
    ‖profile χ e y w z‖ ≤ Fintype.card (Equiv.Perm (Fin (n + 1))) := by
  have h (π : Equiv.Perm (Fin (n + 1))) := bump_range hχ e y w (z ∘ π)
  have hlo : bump χ e y w z ≤ profile χ e y w z :=
    Finset.single_le_sum (fun π _ => (h π).1) (Finset.mem_univ (Equiv.refl _))
  refine ⟨hlo, ?_⟩
  rw [Real.norm_of_nonneg ((bump_range hχ e y w z).1.trans hlo)]
  simpa only [profile, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => (h π).2)

/-- Compact set containing every permutation of the common chamber. -/
def carrier (G : Set (Shell (n + 1))) : Set (Shell (n + 1)) :=
  ⋃ π : Equiv.Perm (Fin (n + 1)), (fun z : Shell (n + 1) => z ∘ π) '' G

theorem compact (hG : IsCompact G) : IsCompact (carrier G) :=
  isCompact_iUnion fun π => hG.image (relabel_smooth π).continuous

theorem subset (hG : G ⊆ F.sets 0) : carrier G ⊆ F.sets 0 := by
  intro z hz
  obtain ⟨π, y, hy, rfl⟩ := mem_iUnion.mp hz
  exact (F.invariant 0 (LinearIsometryEquiv.refl ℝ Space3) π y).mpr (hG hy)

private theorem mem_carrier {z : Shell (n + 1)} (π : Equiv.Perm (Fin (n + 1)))
    (h : z ∘ π ∈ G) : z ∈ carrier G :=
  mem_iUnion.mpr ⟨π.symm, z ∘ π, h, by ext i; simp⟩

theorem zero_off (hGχ : ∀ z ∈ normalizedShapeSpace (n + 1), z ∉ G → χ =ᶠ[𝓝 z] 0)
    (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ)
    (z : Shell (n + 1)) (hz : z ∈ normalizedShapeSpace (n + 1)) (hzG : z ∉ carrier G) :
    profile χ e y w =ᶠ[𝓝 z] 0 := by
  have h (π : Equiv.Perm (Fin (n + 1))) : ∀ᶠ t in 𝓝 z, χ (t ∘ π) = 0 :=
    (relabel_smooth π).continuous.continuousAt.eventually
      (hGχ _ (normalized_relabel hz π) (fun h => hzG (mem_carrier π h)))
  filter_upwards [eventually_all.mpr h] with t ht
  exact Finset.sum_eq_zero fun π _ => by rw [bump,ht,zero_mul]

private theorem mem_chamber (hGχ : ∀ z ∈ normalizedShapeSpace (n + 1), z ∉ G → χ =ᶠ[𝓝 z] 0)
    {e : Fin 7 ↪ Fin n} {y : Shell (n + 1)} {w : ℝ}
    {z : Shell (n + 1)} (hz : z ∈ normalizedShapeSpace (n + 1))
    (h : profile χ e y w z ≠ 0) :
    ∃ π : Equiv.Perm (Fin (n + 1)), z ∘ π ∈ G ∧ bump χ e y w (z ∘ π) ≠ 0 := by
  obtain ⟨π, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨π, ?_, hb⟩
  by_contra hout
  have hc : χ (z ∘ π) = 0 := (hGχ _ (normalized_relabel hz π) hout).eq_of_nhds
  exact hb (by rw [bump,hc,zero_mul])

private theorem perm_unique {y₀ : Shell (n + 1)} (hG : G ⊆ F.sets 0)
    (hsort : ∀ z ∈ G, vacancyLengthSort z = vacancyLengthSort y₀)
    {z : Shell (n + 1)} {π σ : Equiv.Perm (Fin (n + 1))}
    (hπ : z ∘ π ∈ G) (hσ : z ∘ σ ∈ G) : π = σ := by
  have hz : z ∈ F.sets 0 := subset hG (mem_carrier π hπ)
  have he (ρ : Equiv.Perm (Fin (n + 1))) :
      vacancyLengthSort (z ∘ ρ) = (vacancyLengthSort z).trans ρ.symm :=
    order_isometry_perm (F.subset 0 hz).2.2.1 (LinearIsometryEquiv.refl ℝ Space3) ρ
  have hs := (hsort _ hπ).trans (hsort _ hσ).symm
  rw [he,he] at hs
  have hp : π.symm = σ.symm := by
    apply Equiv.ext
    intro i
    obtain ⟨j, rfl⟩ := (vacancyLengthSort z).surjective i
    exact DFunLike.congr_fun hs j
  simpa using congrArg Equiv.symm hp

theorem disjoint {y₀ : Shell (n + 1)} (hG : G ⊆ F.sets 0)
    (hsort : ∀ z ∈ G, vacancyLengthSort z = vacancyLengthSort y₀)
    (hGχ : ∀ z ∈ normalizedShapeSpace (n + 1), z ∉ G → χ =ᶠ[𝓝 z] 0)
    {e : Fin 7 ↪ Fin n} {y y' : Shell (n + 1)} {w w' : ℝ}
    (hw : 0 < w) (hw' : 0 < w')
    (hsep : ∃ k : Fin 7, w + w' ≤ |‖y (e k).castSucc‖ ^ 2 - ‖y' (e k).castSucc‖ ^ 2|)
    (z : Shell (n + 1)) (hz : z ∈ normalizedShapeSpace (n + 1))
    (h : profile χ e y w z ≠ 0) : profile χ e y' w' z = 0 := by
  by_contra h'
  obtain ⟨π,hπ,hb⟩ := mem_chamber hGχ hz h
  obtain ⟨σ,hσ,hb'⟩ := mem_chamber hGχ hz h'
  obtain rfl := perm_unique hG hsort hπ hσ
  obtain ⟨k,hk⟩ := hsep
  have hlo := bump_dist_lt e hw hb k
  have hhi := bump_dist_lt e hw' hb' k
  rw [abs_sub_comm] at hlo
  exact (not_lt_of_ge hk) ((abs_sub_le _ _ _).trans_lt (add_lt_add hlo hhi))

theorem square_mass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {χ : Shell (m + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hRange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (e : Fin 7 ↪ Fin (m + 1)) (y : Shell (m + 2)) (w : ℝ) :
    (∫ z, bump χ e y w z ^ 2 ∂reference c hn) ≤ ∫ z, profile χ e y w z ^ 2 ∂reference c hn := by
  let _ := reference_probability c hn
  have hi {g : Shell (m + 2) → ℝ} (hg : ContDiff ℝ ∞ g) (D : ℝ) (h : ∀ z, ‖g z‖ ≤ D) :
      Integrable (fun z => g z ^ 2) (reference c hn) := by
    refine Integrable.of_bound (hg.continuous.pow 2).aestronglyMeasurable (D ^ 2)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2
  have hb := fun z => bump_range hRange e y w z
  have hs := fun z => profile_range hRange e y w z
  exact integral_mono
    (hi (bump_smooth hχ e y w) 1 fun z => by rw [Real.norm_of_nonneg (hb z).1]; exact (hb z).2)
    (hi (smooth hχ e y w) _ fun z => (hs z).2)
    (fun z => pow_le_pow_left₀ (hb z).1 (hs z).1 2)

end QG.Scalar.Binding.HardCellSymmetric
