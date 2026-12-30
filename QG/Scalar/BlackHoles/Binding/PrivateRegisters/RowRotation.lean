import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum

/-! The actual rest-Lorentz rotation preserves every closed marker row and
its canonical price filter. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators Classical Topology

namespace QG.Scalar.Binding.RowRotation

open QG.Canonical.BindingRanges (rowSpan scale)
open BindingSourceRotation (spinEntry spinWeight spinMix wave_boost_rest)

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)

private theorem frequency_rotation (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    frequency c (R k) = frequency c k := by
  simp only [frequency, R.norm_map]

private theorem bandSum_rotation (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (k : Shell n) (I : Set ℝ) :
    Body.bandSum c (vacancyShellIsometry R n k) I = Body.bandSum c k I := by
  simp only [Body.bandSum, vacancyShellIsometry_apply, frequency_rotation]

private theorem num_rotation (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (k : Shell n) (I : Set ℝ) :
    Body.num c (vacancyShellIsometry R n k) I = Body.num c k I := by
  simp only [Body.num, vacancyShellIsometry_apply, frequency_rotation]

theorem price_rotation (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) :
    Body.price p c a hard (vacancyShellIsometry R n k) = Body.price p c a hard k := by
  simp only [Body.price, bandSum_rotation]

theorem row_rotation (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (a : ℝ) (copy hard : Bool) (q : Space3) (k : Shell n) (σ : Spins n) :
    Body.row p c a copy hard (R q) (vacancyShellIsometry R n k) σ ↔
      Body.row p c a copy hard q k σ := by
  have htotal : ‖R q + c.length • ∑ i, R (k i)‖ = ‖q + c.length • ∑ i, k i‖ := by
    rw [← map_sum, ← map_smul, ← map_add, R.norm_map]
  simp only [Body.row, bandSum_rotation, num_rotation, price_rotation, vacancyShellIsometry_apply,
    frequency_rotation, R.norm_map, htotal]

private theorem row_spin {n : ℕ} (a : ℝ) (copy hard : Bool) (q : Space3) (k : Shell n)
    {σ η : Spins n} (h : ∀ i, σ i = sc ↔ η i = sc) :
    Body.row p c a copy hard q k σ ↔ Body.row p c a copy hard q k η := by
  simp only [Body.row, h]

private theorem spinWeight_scalar_iff (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} {σ η : Spins n} (h : spinWeight R σ η ≠ 0) (i : Fin n) :
    σ i = sc ↔ η i = sc := by
  have hi : spinEntry R (σ i) (η i) ≠ 0 :=
    fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rcases hs : σ i with ⟨r, s⟩ | u <;> rcases he : η i with ⟨r', s'⟩ | u'
  · simp [sc]
  · simp [hs, he, spinEntry] at hi
  · simp [hs, he, spinEntry] at hi
  · simp [sc]

private theorem spinEntry_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Component) :
    spinEntry R sc v = if v = sc then 1 else 0 := by
  rcases v with ⟨r, s⟩ | u <;> simp [spinEntry, sc]

private theorem spinWeight_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (v : Spins n) :
    spinWeight R (fun _ => sc) v = if v = (fun _ => sc) then 1 else 0 := by
  by_cases h : v = fun _ => sc
  · subst v
    simp [spinWeight, spinEntry_scalar]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [spinEntry_scalar, ite_eq_right hi])

private def residualLeg {n : ℕ} (ρ : Equiv.Perm (Fin (n + 3))) (i : Fin n) : Fin (n + 3) :=
  ρ (Fin.castAdd 3 i)

private def markerLeg {n : ℕ} (ρ : Equiv.Perm (Fin (n + 3))) (i : Fin 3) : Fin (n + 3) :=
  ρ (Fin.natAdd n i)

private theorem spinWeight_split (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (ρ : Equiv.Perm (Fin (n + 3))) (σ η : Spins (n + 3)) :
    spinWeight R σ η =
      spinWeight R (σ ∘ residualLeg ρ) (η ∘ residualLeg ρ) *
        spinWeight R (σ ∘ markerLeg ρ) (η ∘ markerLeg ρ) := by
  rw [spinWeight, ← Equiv.prod_comp ρ (fun i => spinEntry R (σ i) (η i)), Fin.prod_univ_add]
  rfl

private theorem spinMix_residual (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (ρ : Equiv.Perm (Fin (n + 3))) (σ : Spins (n + 3))
    (hσ : ∀ i, σ (markerLeg ρ i) = sc) (g : Spins n → ℂ) :
    spinMix R (fun η => g (η ∘ residualLeg ρ)) σ = spinMix R g (σ ∘ residualLeg ρ) := by
  let e : Spins n × Spins 3 ≃ Spins (n + 3) :=
    (Fin.appendEquiv n 3).trans (Equiv.arrowCongr ρ (Equiv.refl Component))
  have hres (v : Spins n × Spins 3) : e v ∘ residualLeg ρ = v.1 := by
    funext i
    simp [e, residualLeg]
  have hmar (v : Spins n × Spins 3) : e v ∘ markerLeg ρ = v.2 := by
    funext i
    simp [e, markerLeg]
  have hsc : σ ∘ markerLeg ρ = fun _ => sc := funext hσ
  unfold spinMix
  rw [← Equiv.sum_comp e (fun η => spinWeight R σ η * g (η ∘ residualLeg ρ)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [spinWeight_split R ρ, hres, hmar, hsc, spinWeight_scalar, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul]
  simp

/-- The inverse rotation of marker momentum and residual momenta, followed
by the tensor action on the residual spin coordinates. -/
def residualRotation (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (g : Space3 → Sector n) :
    Space3 → Sector n :=
  fun q k σ => spinMix R (g (R.symm q) (vacancyShellIsometry R.symm n k)) σ

private theorem sectionWave_pull (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (a : ℝ) (copy hard : Bool) (U : Set ℝ) (g : Space3 → Sector n) (k : Shell (n + 3)) :
    Body.sectionWave p x a copy hard U g (vacancyShellIsometry R.symm (n + 3) k) =
      Body.sectionWave p x a copy hard U
        (fun q w => g (R.symm q) (vacancyShellIsometry R.symm n w)) k := by
  funext σ
  unfold Body.sectionWave
  apply Finset.sum_congr rfl
  intro ρ _
  dsimp only
  have hq : c.length • (∑ i : Fin 3, R.symm (k (markerLeg ρ i))) =
      R.symm (c.length • ∑ i : Fin 3, k (markerLeg ρ i)) := by
    rw [map_smul, map_sum]
  change (if (∀ i, σ (markerLeg ρ i) = sc) ∧
      Body.row p c a copy hard (c.length • ∑ i : Fin 3, R.symm (k (markerLeg ρ i)))
        (vacancyShellIsometry R.symm n (k ∘ residualLeg ρ)) (σ ∘ residualLeg ρ) ∧
      Body.price p c a hard (vacancyShellIsometry R.symm n (k ∘ residualLeg ρ)) ∈ U
      then (∏ i : Fin 3, Body.marker a copy (frequency c (R.symm (k (markerLeg ρ i))))) *
        g (c.length • ∑ i : Fin 3, R.symm (k (markerLeg ρ i)))
          (vacancyShellIsometry R.symm n (k ∘ residualLeg ρ)) (σ ∘ residualLeg ρ)
      else 0) = _
  rw [hq, row_rotation p c R.symm, price_rotation p c R.symm]
  simp only [frequency_rotation]
  rfl

private theorem sectionWave_mix (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (a : ℝ) (copy hard : Bool) (U : Set ℝ) (g : Space3 → Sector n)
    (k : Shell (n + 3)) (σ : Spins (n + 3)) :
    spinMix R (Body.sectionWave p x a copy hard U g k) σ =
      Body.sectionWave p x a copy hard U (fun q w => spinMix R (g q w)) k σ := by
  change (∑ η, spinWeight R σ η * Body.sectionWave p x a copy hard U g k η) = _
  unfold Body.sectionWave
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  let q := c.length • ∑ i : Fin 3, k (markerLeg ρ i)
  let w := k ∘ residualLeg ρ
  let C := Complex.ofReal (∏ i : Fin 3, Body.marker a copy (frequency c (k (markerLeg ρ i))))
  let allowed (η : Spins (n + 3)) :=
    (∀ i, η (markerLeg ρ i) = sc) ∧
      Body.row p c a copy hard q w (η ∘ residualLeg ρ) ∧ Body.price p c a hard w ∈ U
  change (∑ η, spinWeight R σ η * (if allowed η then C * g q w (η ∘ residualLeg ρ) else 0)) =
    if allowed σ then C * spinMix R (g q w) (σ ∘ residualLeg ρ) else 0
  have hgate (η : Spins (n + 3)) (h : spinWeight R σ η ≠ 0) : allowed η ↔ allowed σ := by
    have hs := spinWeight_scalar_iff R h
    have hm : (∀ i, η (markerLeg ρ i) = sc) ↔ (∀ i, σ (markerLeg ρ i) = sc) :=
      forall_congr' fun i => (hs (markerLeg ρ i)).symm
    have hr : Body.row p c a copy hard q w (η ∘ residualLeg ρ) ↔
        Body.row p c a copy hard q w (σ ∘ residualLeg ρ) :=
      row_spin p a copy hard q w fun i => (hs (residualLeg ρ i)).symm
    simp only [allowed, hm, hr]
  have hsum :
      (∑ η, spinWeight R σ η * (if allowed η then C * g q w (η ∘ residualLeg ρ) else 0)) =
        ∑ η, if allowed σ then C * (spinWeight R σ η * g q w (η ∘ residualLeg ρ)) else 0 := by
    apply Finset.sum_congr rfl
    intro η _
    by_cases hs : spinWeight R σ η = 0
    · simp [hs]
    · by_cases h : allowed σ
      · rw [ite_eq_left ((hgate η hs).mpr h), ite_eq_left h]
        ring
      · rw [ite_eq_right (fun hη => h ((hgate η hs).mp hη)), ite_eq_right h, mul_zero]
  rw [hsum]
  by_cases h : allowed σ
  · simp only [h, ite_true, ← Finset.mul_sum]
    apply congrArg (C * ·)
    exact spinMix_residual R ρ σ h.1 (g q w)
  · simp only [h, ite_false, Finset.sum_const_zero]

/-- Rotating an exact marker section changes only the residual coefficient.
The marker profile and the price filter are unchanged. -/
theorem sectionWave_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (a : ℝ) (copy hard : Bool) (U : Set ℝ) (g : Space3 → Sector n)
    (k : Shell (n + 3)) (σ : Spins (n + 3)) :
    spinMix R (Body.sectionWave p x a copy hard U g (vacancyShellIsometry R.symm (n + 3) k)) σ =
      Body.sectionWave p x a copy hard U (residualRotation R g) k σ := by
  rw [sectionWave_pull p x R a copy hard U g k]
  exact sectionWave_mix p x R a copy hard U _ k σ

/-- Every canonical marker row at a fixed copy and price set is invariant
under the actual Fock rest-Lorentz action. -/
theorem rowSpan_mapsTo (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (m : ℕ) (copy : Bool) (U : Set ℝ) :
    MapsTo (x.F.boost A) (rowSpan x p m copy U) (rowSpan x p m copy U) := by
  let R := (vacancyLorentzRotation A hA).val
  let L := RowTableSpectrum.rowSubmodule p x m copy U
  let T := (x.F.boost A).toLinearIsometry.toContinuousLinearMap
  rw [← RowTableSpectrum.rowSubmodule_coe p x m copy U]
  change L ≤ L.comap T.toLinearMap
  apply Submodule.topologicalClosure_minimal _ _
    ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
  apply Submodule.span_le.mpr
  rintro v ⟨n, g, hard, hzero, hw⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨n, residualRotation R g, hard, ?_, ?_⟩
  · intro j hj
    filter_upwards [wave_boost_rest x.F A hA j v,
      (vacancyShellIsometry_measurePreserving R.symm j).quasiMeasurePreserving.ae (hzero j hj)]
      with k hr hz
    change x.F.wave j v (vacancyShellIsometry R.symm j k) = 0 at hz
    funext σ
    change x.F.wave j (x.F.boost A v) k σ = 0
    rw [hr σ, hz]
    simp [spinMix]
  · filter_upwards [wave_boost_rest x.F A hA (n + 3) v,
      (vacancyShellIsometry_measurePreserving R.symm (n + 3)).quasiMeasurePreserving.ae hw]
      with k hr hv
    change x.F.wave (n + 3) v (vacancyShellIsometry R.symm (n + 3) k) =
      Body.sectionWave p x (scale m) copy hard U g (vacancyShellIsometry R.symm (n + 3) k) at hv
    funext σ
    change x.F.wave (n + 3) (x.F.boost A v) k σ = _
    rw [hr σ, hv]
    exact sectionWave_rotation p x R (scale m) copy hard U g k σ

end QG.Scalar.Binding.RowRotation
