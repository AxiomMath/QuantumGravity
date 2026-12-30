import QG.Oscillator.BandSymbol
import QG.Spectral.Sparse

/-! Extension of finite-band form and eigenvector conditions to arbitrary finite sections. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator
open ScalarModel Spectral

variable {n r : ℕ} {σ : Fin n → ℂ} {K : Entries n}

def reference (b₀ : ℝ) (K : Entries n) : Entries n :=
  diagEntry (fun m => b₀ * level m) + K

def bandVector {H : Hilbert} (b : HilbertBasis (Occupation n) ℂ H.E)
    (r : ℕ) (f : Occupation n → ℂ) : H.E :=
  ∑ j ∈ lowBand n r, f j • b j

private def sectionCoeff (s : Finset (Occupation n)) (u : Occupation n → ℂ)
    (j : Occupation n) : ℂ := if j ∈ s then u j else 0

private theorem sum_sectionCoeff {α : Type*} [AddCommMonoid α]
    (s t : Finset (Occupation n)) (u : Occupation n → ℂ)
    (F : Occupation n → ℂ → α) (hF : ∀ j, F j 0 = 0) :
    (∑ j ∈ t, F j (sectionCoeff s u j)) = ∑ j ∈ s ∩ t, F j (u j) := by
  rw [Finset.inter_comm s t, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases hj : j ∈ s <;> simp [sectionCoeff, hj, hF]

private theorem doubleSum_eq_inter {α : Type*} [AddCommMonoid α] (s t : Finset (Occupation n))
    (a : Occupation n → Occupation n → α)
    (hrow : ∀ i ∉ t, ∀ j, a i j = 0) (hcol : ∀ j ∉ t, ∀ i, a i j = 0) :
    (∑ i ∈ s, ∑ j ∈ s, a i j) = ∑ i ∈ s ∩ t, ∑ j ∈ s ∩ t, a i j := by
  have he : (∑ i ∈ s ∩ t, ∑ j ∈ s, a i j) = ∑ i ∈ s, ∑ j ∈ s, a i j := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hin
    exact Finset.sum_eq_zero fun j _ => hrow i (fun ht => hin (Finset.mem_inter.mpr ⟨hi, ht⟩)) j
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro j hj hjn
  exact hcol j (fun ht => hjn (Finset.mem_inter.mpr ⟨hj, ht⟩)) i

private theorem finiteMatrixForm_sectionCoeff (s t : Finset (Occupation n)) (T : Entries n)
    (u : Occupation n → ℂ) :
    finiteMatrixForm t T (sectionCoeff s u) (sectionCoeff s u) = finiteMatrixForm (s ∩ t) T u u := by
  unfold finiteMatrixForm
  rw [doubleSum_eq_inter t s _
    (fun i hi j => by simp [sectionCoeff, hi]) (fun j hj i => by simp [sectionCoeff, hj]),
    Finset.inter_comm t s]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [sectionCoeff, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1]

private theorem finiteMatrixForm_band (hK : BandMatrix σ r K) (s : Finset (Occupation n))
    (u : Occupation n → ℂ) :
    finiteMatrixForm s K u u =
      finiteMatrixForm (lowBand n r) K (sectionCoeff s u) (sectionCoeff s u) := by
  rw [finiteMatrixForm_sectionCoeff]
  exact doubleSum_eq_inter s (lowBand n r) _
    (fun i hi j => by
      have hz : K i j = 0 := by
        by_contra hz
        exact hi (mem_lowBand.mpr (hK.band i j hz).1)
      simp [hz])
    (fun j hj i => by
      have hz : K i j = 0 := by
        by_contra hz
        exact hj (mem_lowBand.mpr (hK.band i j hz).2)
      simp [hz])

theorem BandMatrix.form_nonnegative (hK : BandMatrix σ r K)
    (hpos : ∀ u : Occupation n → ℂ, 0 ≤ (finiteMatrixForm (lowBand n r) K u u).re) :
    ∀ (s : Finset (Occupation n)) (u : Occupation n → ℂ), 0 ≤ (finiteMatrixForm s K u u).re := by
  intro s u
  rw [finiteMatrixForm_band hK]
  exact hpos _

private theorem repr_finset_sum {H : Hilbert} (b : HilbertBasis (Occupation n) ℂ H.E)
    (s : Finset (Occupation n)) (u : Occupation n → ℂ) (j : Occupation n) :
    b.repr (∑ i ∈ s, u i • b i) j = sectionCoeff s u j := by
  rw [HilbertBasis.repr_apply_apply]
  by_cases hj : j ∈ s
  · simpa only [sectionCoeff, ite_eq_left hj] using b.orthonormal.inner_right_sum u hj
  · rw [sectionCoeff, ite_eq_right hj, inner_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hji : j ≠ i := fun he => hj (he ▸ hi)
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, ite_eq_right hji, mul_zero]

theorem repr_bandVector {H : Hilbert} (b : HilbertBasis (Occupation n) ℂ H.E)
    (r : ℕ) (f : Occupation n → ℂ) (j : Occupation n) :
    b.repr (bandVector b r f) j = if level j ≤ r then f j else 0 := by
  simp only [bandVector, repr_finset_sum, sectionCoeff, mem_lowBand]

theorem inner_bandVector_sum {H : Hilbert} (b : HilbertBasis (Occupation n) ℂ H.E)
    (r : ℕ) (f : Occupation n → ℂ) (s : Finset (Occupation n)) (u : Occupation n → ℂ) :
    ⟪bandVector b r f, ∑ j ∈ s, u j • b j⟫_ℂ =
      ∑ j ∈ s ∩ lowBand n r, conj (f j) * u j := by
  rw [bandVector, basis_sum_pair]
  simp only [repr_finset_sum]
  exact sum_sectionCoeff s (lowBand n r) u (fun j z => conj (f j) * z) (fun _ => mul_zero _)

theorem finiteMatrixForm_diagEntry_re (s : Finset (Occupation n))
    (d : Occupation n → ℝ) (u : Occupation n → ℂ) :
    (finiteMatrixForm s (diagEntry d) u u).re = ∑ j ∈ s, d j * ‖u j‖ ^ 2 := by
  unfold finiteMatrixForm
  simp only [diagEntry, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ite_eq_left hj, mul_right_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

theorem finiteMatrixForm_reference_re (s : Finset (Occupation n))
    (b₀ : ℝ) (K : Entries n) (u : Occupation n → ℂ) :
    (finiteMatrixForm s (reference b₀ K) u u).re =
      (∑ j ∈ s, b₀ * (level j : ℝ) * ‖u j‖ ^ 2) + (finiteMatrixForm s K u u).re := by
  have h : finiteMatrixForm s (reference b₀ K) u u =
      finiteMatrixForm s (diagEntry (fun j => b₀ * level j)) u u + finiteMatrixForm s K u u := by
    simp only [finiteMatrixForm, reference, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [h, Complex.add_re, finiteMatrixForm_diagEntry_re]

/-- A band floor and gap extend to all finite sections when the first off-band
diagonal entry is at least the band floor plus the gap. -/
theorem BandMatrix.reference_floor {H : Hilbert} (hK : BandMatrix σ r K)
    (b : HilbertBasis (Occupation n) ℂ H.E) (f : Occupation n → ℂ)
    {b₀ κ Δ : ℝ} (hb₀ : 0 < b₀) (htop : κ + Δ ≤ b₀ * ((r : ℝ) + 1))
    (hfloor : ∀ u : Occupation n → ℂ,
      κ * (∑ j ∈ lowBand n r, ‖u j‖ ^ 2) +
        Δ * ((∑ j ∈ lowBand n r, ‖u j‖ ^ 2) -
          ‖∑ j ∈ lowBand n r, conj (f j) * u j‖ ^ 2) ≤
        (finiteMatrixForm (lowBand n r) (reference b₀ K) u u).re)
    (s : Finset (Occupation n)) (u : Occupation n → ℂ) :
    κ * (∑ j ∈ s, ‖u j‖ ^ 2) +
      Δ * ((∑ j ∈ s, ‖u j‖ ^ 2) - ‖⟪bandVector b r f, ∑ j ∈ s, u j • b j⟫_ℂ‖ ^ 2) ≤
      (finiteMatrixForm s (reference b₀ K) u u).re := by
  let B := lowBand n r
  let v := sectionCoeff s u
  have hband := hfloor v
  have hnorm : (∑ j ∈ B, ‖v j‖ ^ 2) = ∑ j ∈ s ∩ B, ‖u j‖ ^ 2 :=
    sum_sectionCoeff s B u (fun _ z => ‖z‖ ^ 2) (fun _ => by simp)
  have hdiag : (∑ j ∈ B, b₀ * (level j : ℝ) * ‖v j‖ ^ 2) =
      ∑ j ∈ s ∩ B, b₀ * (level j : ℝ) * ‖u j‖ ^ 2 :=
    sum_sectionCoeff s B u (fun j z => b₀ * (level j : ℝ) * ‖z‖ ^ 2) (fun _ => by simp)
  have hinner : (∑ j ∈ B, conj (f j) * v j) =
      ⟪bandVector b r f, ∑ j ∈ s, u j • b j⟫_ℂ := by
    rw [inner_bandVector_sum]
    exact sum_sectionCoeff s B u (fun j z => conj (f j) * z) (fun _ => mul_zero _)
  change κ * (∑ j ∈ B, ‖v j‖ ^ 2) +
    Δ * ((∑ j ∈ B, ‖v j‖ ^ 2) - ‖∑ j ∈ B, conj (f j) * v j‖ ^ 2) ≤
    (finiteMatrixForm B (reference b₀ K) v v).re at hband
  have hK' : finiteMatrixForm B K v v = finiteMatrixForm s K u u :=
    (finiteMatrixForm_band hK s u).symm
  rw [finiteMatrixForm_reference_re, hnorm, hdiag, hinner, hK'] at hband
  have hout : (κ + Δ) * ∑ j ∈ s \ B, ‖u j‖ ^ 2 ≤ ∑ j ∈ s \ B, b₀ * (level j : ℝ) * ‖u j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hlt : r < level j :=
      lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hj).2 (mem_lowBand.mpr h))
    have hle : (r : ℝ) + 1 ≤ (level j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact mul_le_mul_of_nonneg_right (htop.trans (mul_le_mul_of_nonneg_left hle hb₀.le)) (sq_nonneg _)
  rw [finiteMatrixForm_reference_re,
    ← Finset.sum_inter_add_sum_sdiff s B (fun j => ‖u j‖ ^ 2),
    ← Finset.sum_inter_add_sum_sdiff s B (fun j => b₀ * (level j : ℝ) * ‖u j‖ ^ 2)]
  linarith only [hband, hout]

/-- Agreement of columns through the band transports the finite eigenvector
equation to the graph on the underlying Hilbert space. -/
theorem BandMatrix.graph_bandVector {H : Hilbert} (hK : BandMatrix σ r K)
    (b : HilbertBasis (Occupation n) ℂ H.E) (f : Occupation n → ℂ) (b₀ κ : ℝ)
    {T : PartialOp H} {A : Entries n}
    (heigen : ∀ i ∈ lowBand n r,
      ∑ j ∈ lowBand n r, reference b₀ K i j * f j = (κ : ℂ) * f i)
    (hcols : MatrixColumns T b A)
    (hagrees : ∀ i j, level j ≤ r → A i j = reference b₀ K i j) :
    Graph T (bandVector b r f) (κ • bandVector b r f) := by
  obtain ⟨y, hy, hcoord⟩ := hcols.action (lowBand n r) f
  have he : y = κ • bandVector b r f := by
    apply b.repr.injective
    apply lp.ext
    funext i
    change b.repr y i = b.repr (κ • bandVector b r f) i
    rw [hcoord i, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, repr_bandVector]
    have hs : (∑ j ∈ lowBand n r, A i j * f j) =
        ∑ j ∈ lowBand n r, reference b₀ K i j * f j :=
      Finset.sum_congr rfl fun j hj => by rw [hagrees i j (mem_lowBand.mp hj)]
    rw [hs]
    by_cases hi : level i ≤ r
    · rw [ite_eq_left hi]
      exact heigen i (mem_lowBand.mpr hi)
    · rw [ite_eq_right hi, mul_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun he => hi (he ▸ mem_lowBand.mp hj)
      have hz : K i j = 0 := by
        by_contra hz
        exact hi (hK.band i j hz).1
      simp [reference, diagEntry_ne _ hij, hz]
  exact he ▸ hy

end QG.Oscillator
