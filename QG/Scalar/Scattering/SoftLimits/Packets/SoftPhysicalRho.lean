import QG.Scalar.Scattering.Collision.Occupation.MarkedCutoff
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData

/-! Physical mass and marked rest-energy fractions on the anisotropic band. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

private theorem softPhysicalRho_compact_bounds {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsCompact A) {f : X → ℝ} (hf : ContinuousOn f A)
    (hp : ∀ x ∈ A, 0 < f x) :
    ∃ d > (0 : ℝ), ∃ K > (0 : ℝ), ∀ x ∈ A, f x ∈ Icc d K := by
  by_cases hne : A.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn hne hf
    obtain ⟨K, hK⟩ := hA.bddAbove_image hf
    exact ⟨f x₀, hp x₀ hx₀, max 1 K, zero_lt_one.trans_le (le_max_left _ _),
      fun x hx => ⟨hmin hx, (hK (mem_image_of_mem f hx)).trans (le_max_right _ _)⟩⟩
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

private theorem softPhysicalRho_null_smul {a : ℝ} (ha : 0 ≤ a) (k : Space3) :
    nullVec (a • k) = a • nullVec k := by
  simp only [nullVec, Prod.smul_mk, norm_smul, Real.norm_of_nonneg ha, smul_eq_mul]

private theorem softPhysicalRho_scale {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {T : Four} (hm : invariantMass T ≠ 0) (k : Space3) :
    -minkowski (a • T) (nullVec (b • k)) / invariantMass (a • T) ^ 2 =
      (b / a) * (-minkowski T (nullVec k) / invariantMass T ^ 2) := by
  have hbilinear : minkowski (a • T) (b • nullVec k) = a * b * minkowski T (nullVec k) := by
    simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [softPhysicalRho_null_smul hb, invariantMass_smul a ha.le, hbilinear]
  field_simp [ha.ne', hm]

/-- On the full observed band, the conserving incoming mass is bounded above
and below at scale `a`, and the third rest-energy fraction at scale `a^5`.
The two hard rest-energy fractions have a common positive floor. -/
theorem softPhysicalRho_bounds {U V : Set (Shell 2)} (hUV : Hard U V) {r R : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1,
      ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
      let q : Shell 3 := ![a • k 0, a • k 1, a ^ 6 • k 2]
      ∀ p : Shell 2, total p = total q →
        invariantMass (total p) ∈ Icc (δ * a) (K * a) ∧
          markedRho p q 2 ∈ Icc (δ * a ^ 5) (K * a ^ 5) ∧
          ∀ j, j ≠ 2 → δ ≤ markedRho p q j := by
  let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  let A := Icc (0 : ℝ) 1 ×ˢ P
  let T (x : ℝ × Shell 3) := total (firstTwo x.2) + x.1 ^ 5 • nullVec (x.2 2)
  let m (x : ℝ × Shell 3) := invariantMass (T x)
  let f (j : Fin 3) (x : ℝ × Shell 3) := -minkowski (T x) (nullVec (x.2 j)) / m x ^ 2
  obtain ⟨hP, ⟨d, hd, hFloor⟩, hFuture, _⟩ := softBand_data (R := R) hUV hr
  have hA : IsCompact A := isCompact_Icc.prod hP
  have hPairTotal (k : Shell 3) :
      total (firstTwo k) = nullVec (k 0) + nullVec (k 1) := by
    simp [total, firstTwo, Fin.sum_univ_two]
  have hT : ∀ x ∈ A, T x ∈ futureCone := by
    intro x hx
    have ha : 0 ≤ x.1 := hx.1.1
    let S := total (firstTwo x.2)
    have hS : ‖S.2‖ < S.1 := (hFuture x.2 hx.2).1
    change S + x.1 ^ 5 • nullVec (x.2 2) ∈ futureCone
    rw [← softPhysicalRho_null_smul (pow_nonneg ha 5)]
    change ‖S.2 + x.1 ^ 5 • x.2 2‖ < S.1 + ‖x.1 ^ 5 • x.2 2‖
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hS le_rfl)
  have hMass (x : ℝ × Shell 3) (hx : x ∈ A) : 0 < m x :=
    invariantMass_pos_of_future (T x) (hT x hx)
  have hPos (j : Fin 3) (x : ℝ × Shell 3) (hx : x ∈ A) : 0 < f j x := by
    have hLeg : 0 < ‖x.2 j‖ := hd.trans_le (hFloor x.2 hx.2 j)
    have ht : ‖(T x).2‖ < (T x).1 := hT x hx
    apply div_pos (neg_pos.mpr ?_) (sq_pos_of_pos (hMass x hx))
    change -(T x).1 * ‖x.2 j‖ + ⟪(T x).2, x.2 j⟫_ℝ < 0
    linarith only [mul_lt_mul_of_pos_right ht hLeg, real_inner_le_norm (T x).2 (x.2 j)]
  have hTC : Continuous T := by
    simp only [T, hPairTotal]
    unfold nullVec
    fun_prop
  have hMC : Continuous m := by
    unfold m invariantMass minkowski
    fun_prop
  have hFC (j : Fin 3) : ContinuousOn (f j) A := by
    apply ContinuousOn.div
    · apply Continuous.continuousOn
      unfold minkowski nullVec
      fun_prop
    · exact (hMC.pow 2).continuousOn
    · exact fun x hx => (sq_pos_of_pos (hMass x hx)).ne'
  obtain ⟨dm, hdm, Km, hKm, hmBounds⟩ := softPhysicalRho_compact_bounds hA hMC.continuousOn hMass
  choose df hdf Kf hKf hfBounds using fun j => softPhysicalRho_compact_bounds hA (hFC j) (hPos j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_min_image df Finset.univ_nonempty
  let δ := min dm (df j₀)
  let K := max Km (Kf 2)
  have hδ (j : Fin 3) : δ ≤ df j :=
    (min_le_right _ _).trans (hj₀ j (Finset.mem_univ j))
  refine ⟨δ, lt_min hdm (hdf j₀), K, hKm.trans_le (le_max_left _ _), ?_⟩
  intro a ha k hkV hkr
  let q : Shell 3 := ![a • k 0, a • k 1, a ^ 6 • k 2]
  change ∀ p : Shell 2, total p = total q →
    invariantMass (total p) ∈ Icc (δ * a) (K * a) ∧
      markedRho p q 2 ∈ Icc (δ * a ^ 5) (K * a ^ 5) ∧ ∀ j, j ≠ 2 → δ ≤ markedRho p q j
  intro p hp
  have ha₀ : 0 < a := ha.1
  have hx : (a, k) ∈ A := ⟨⟨ha₀.le, ha.2⟩, hkV, hkr⟩
  have hq : total q = a • T (a, k) := by
    rw [total, Fin.sum_univ_three]
    change nullVec (a • k 0) + nullVec (a • k 1) + nullVec (a ^ 6 • k 2) =
      a • (total (firstTwo k) + a ^ 5 • nullVec (k 2))
    rw [hPairTotal, softPhysicalRho_null_smul ha₀.le, softPhysicalRho_null_smul ha₀.le,
      softPhysicalRho_null_smul (pow_nonneg ha₀.le 6), smul_add, smul_add, smul_smul,
      mul_comm a (a ^ 5), ← pow_succ]
  have hρ (j : Fin 3) {b : ℝ} (hb : 0 ≤ b) (hj : q j = b • k j) :
      markedRho p q j = (b / a) * f j (a, k) := by
    unfold markedRho
    rw [hp, hq, hj]
    exact softPhysicalRho_scale ha₀ hb (hMass (a, k) hx).ne' (k j)
  have hmBound := hmBounds (a, k) hx
  have hfBound := hfBounds 2 (a, k) hx
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, hq, invariantMass_smul a ha₀.le, mul_comm δ a, mul_comm K a]
    exact ⟨mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hmBound.1) ha₀.le,
      mul_le_mul_of_nonneg_left (hmBound.2.trans (le_max_left _ _)) ha₀.le⟩
  · rw [hρ 2 (pow_nonneg ha₀.le 6) rfl,
      show a ^ 6 / a = a ^ 5 by rw [pow_succ, mul_div_cancel_right₀ _ ha₀.ne'],
      mul_comm δ (a ^ 5), mul_comm K (a ^ 5)]
    exact ⟨mul_le_mul_of_nonneg_left ((hδ 2).trans hfBound.1) (pow_nonneg ha₀.le 5),
      mul_le_mul_of_nonneg_left (hfBound.2.trans (le_max_right _ _)) (pow_nonneg ha₀.le 5)⟩
  · intro j hj
    have hqj : q j = a • k j := by
      fin_cases j
      · rfl
      · rfl
      · exact (hj rfl).elim
    rw [hρ j ha₀.le hqj, div_self ha₀.ne', one_mul]
    exact (hδ j).trans (hfBounds j (a, k) hx).1

end QG.Scalar.Scattering
