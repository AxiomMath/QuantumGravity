import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Products.OrderedDense

/-! Localize ordered density to the prescribed Cartesian band and species. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson

private def datedAnnular_spin (tensor : Bool) (s : Component) : Prop :=
  if tensor then s ≠ sc else s = sc

private def datedAnnular_leg (tensor : Bool) (r R : ℝ) (g : Amp) : Amp :=
  fun k s => if ‖k‖ ∈ Set.Icc r R ∧ datedAnnular_spin tensor s then g k s else 0

private theorem datedAnnular_leg_amplitude (tensor : Bool) (r R : ℝ)
    {g : Amp} (hg : Amplitude g) : Amplitude (datedAnnular_leg tensor r R g) := by
  constructor
  · intro s
    have hMeas : MeasurableSet {k : Space3 | ‖k‖ ∈ Set.Icc r R} :=
      measurable_norm measurableSet_Icc
    by_cases hs : datedAnnular_spin tensor s
    · have hEq : (fun k => datedAnnular_leg tensor r R g k s) =
          {k : Space3 | ‖k‖ ∈ Set.Icc r R}.indicator (fun k => g k s) := by
        funext k
        simp only [datedAnnular_leg, hs, and_true, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hEq]
      exact (hg.1 s).indicator hMeas.nullMeasurableSet
    · have hEq : (fun k => datedAnnular_leg tensor r R g k s) = 0 := by
        funext k
        simp [datedAnnular_leg, hs]
      rw [hEq]
      exact MemLp.zero
  · filter_upwards [hg.2] with k hk
    by_cases hb : ‖k‖ ∈ Set.Icc r R
    · cases tensor
      · simp [Screen, datedAnnular_leg, datedAnnular_spin, hb, sc, tt]
      · simpa [Screen, datedAnnular_leg, datedAnnular_spin, hb, sc, tt] using hk
    · have hZero : datedAnnular_leg tensor r R g k = 0 := by
        funext s
        simp [datedAnnular_leg, hb]
      rw [hZero]
      exact screen_zero k

private theorem datedAnnular_leg_band (tensor : Bool) (r R : ℝ) (g : Amp) :
    inBand r R (datedAnnular_leg tensor r R g) :=
  Eventually.of_forall fun k hk => funext fun s => by simp [datedAnnular_leg, hk]

private theorem datedAnnular_leg_species (tensor : Bool) (r R : ℝ) (g : Amp) :
    if tensor then TensorOnly (datedAnnular_leg tensor r R g)
    else ScalarOnly (datedAnnular_leg tensor r R g) := by
  cases tensor
  · exact Eventually.of_forall fun k i j => by simp [datedAnnular_leg, datedAnnular_spin, sc, tt]
  · exact Eventually.of_forall fun k => by simp [datedAnnular_leg, datedAnnular_spin]

private def datedAnnular_mask (c : Constants) (tensor : Bool) (r R : ℝ) {n : ℕ} :
    Sector n →ₗ[ℂ] Sector n where
  toFun u k s := if ∀ i, ‖k i‖ ∈ Set.Icc (c.hbar * r) (c.hbar * R) ∧
      datedAnnular_spin tensor (s i) then u k s else 0
  map_add' u v := by
    funext k s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a u := by
    funext k s
    simp only [Pi.smul_apply]
    split_ifs <;> simp

private theorem datedAnnular_mask_apply (c : Constants) (tensor : Bool) (r R : ℝ) {n : ℕ}
    (u : Sector n) (k : Shell n) (s : Spins n) :
    datedAnnular_mask c tensor r R u k s =
      if ∀ i, ‖k i‖ ∈ Set.Icc (c.hbar * r) (c.hbar * R) ∧
        datedAnnular_spin tensor (s i) then u k s else 0 := rfl

private theorem datedAnnular_scale_mem (c : Constants) (r R : ℝ) (k : Space3) :
    ‖c.hbar • k‖ ∈ Set.Icc (c.hbar * r) (c.hbar * R) ↔ ‖k‖ ∈ Set.Icc r R := by
  simp only [Set.mem_Icc, norm_smul, Real.norm_of_nonneg c.quantum.le,
    mul_le_mul_iff_right₀ c.quantum]

private theorem datedAnnular_mask_cartesian (c : Constants) (tensor : Bool) (r R : ℝ) {n : ℕ}
    (u : Sector n) (k : Shell n) (s : Spins n) :
    cartesian c (datedAnnular_mask c tensor r R u) k s =
      if ∀ i, ‖k i‖ ∈ Set.Icc r R ∧ datedAnnular_spin tensor (s i) then cartesian c u k s else 0 := by
  simp only [cartesian, datedAnnular_mask_apply, Pi.smul_apply, datedAnnular_scale_mem]
  split <;> simp

private theorem datedAnnular_mask_product (c : Constants) (tensor : Bool) (r R : ℝ) {n : ℕ}
    (g : Fin n → Amp) :
    datedAnnular_mask c tensor r R (invariant c (productLabel g)) =
      invariant c (productLabel fun j => datedAnnular_leg tensor r R (g j)) := by
  funext k s
  have hScale (j : Fin n) :
      ‖k j‖ ∈ Set.Icc (c.hbar * r) (c.hbar * R) ↔ ‖(c.hbar⁻¹ • k) j‖ ∈ Set.Icc r R := by
    simpa only [Pi.smul_apply, smul_inv_smul₀ c.quantum.ne'] using
      datedAnnular_scale_mem c r R (c.hbar⁻¹ • k j)
  rw [datedAnnular_mask_apply]
  by_cases h : ∀ i, ‖k i‖ ∈ Set.Icc (c.hbar * r) (c.hbar * R) ∧
      datedAnnular_spin tensor (s i)
  · rw [ite_eq_left h]
    simp only [invariant, productLabel, datedAnnular_leg]
    congr 1
    exact Finset.prod_congr rfl fun j _ =>
      (ite_eq_left ⟨(hScale j).mp (h j).1, (h j).2⟩).symm
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hZero : datedAnnular_leg tensor r R (g j) ((c.hbar⁻¹ • k) j) (s j) = 0 :=
      ite_eq_right (fun hj' => hj ⟨(hScale j).mpr hj'.1, hj'.2⟩)
    have hProd := Finset.prod_eq_zero
      (f := fun i => datedAnnular_leg tensor r R (g i) ((c.hbar⁻¹ • k) i) (s i))
      (Finset.mem_univ j) hZero
    simp only [invariant, productLabel, hProd, mul_zero]

private theorem datedAnnular_mask_fixed {c : Constants} {n : ℕ} {r R : ℝ} (tensor : Bool)
    {u : Sector n} (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Set.Icc r R)
    (ht : ∀ᵐ k ∂volume, ∀ s, cartesian c u k s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    cartesian c (datedAnnular_mask c tensor r R u) =ᵐ[volume] cartesian c u := by
  filter_upwards [hs, ht] with k hk hspin
  funext s
  rw [datedAnnular_mask_cartesian]
  by_cases hz : cartesian c u k s = 0
  · simp [hz]
  · have hz' : cartesian c u k ≠ 0 := fun h => hz (congrFun h s)
    exact ite_eq_left fun i => ⟨hk hz' i, hspin s hz i⟩

private theorem datedAnnular_mask_norm_le {c : Constants} {n : ℕ} {r R : ℝ} (tensor : Bool)
    {w : Sector n} (hw : ∀ s, MemLp (fun k => cartesian c w k s) 2 volume) :
    normSector (cartesian c (datedAnnular_mask c tensor r R w)) ≤ normSector (cartesian c w) := by
  have hMasked (s : Spins n) :
      MemLp (fun k => cartesian c (datedAnnular_mask c tensor r R w) k s) 2 volume := by
    let K : Set (Shell n) := {k | ∀ i, ‖k i‖ ∈ Set.Icc r R ∧ datedAnnular_spin tensor (s i)}
    have hK : MeasurableSet K := by
      change MeasurableSet {k : Shell n | ∀ i, ‖k i‖ ∈ Set.Icc r R ∧ datedAnnular_spin tensor (s i)}
      rw [show {k : Shell n | ∀ i, ‖k i‖ ∈ Set.Icc r R ∧ datedAnnular_spin tensor (s i)} =
          ⋂ i, {k : Shell n | ‖k i‖ ∈ Set.Icc r R ∧ datedAnnular_spin tensor (s i)} by
        ext k
        simp]
      apply MeasurableSet.iInter
      intro i
      by_cases hi : datedAnnular_spin tensor (s i)
      · have hCoord : Measurable (fun k : Shell n => k i) := measurable_pi_apply i
        simpa only [hi, and_true, Set.preimage] using hCoord.norm measurableSet_Icc
      · simp [hi]
    have hEq : (fun k => cartesian c (datedAnnular_mask c tensor r R w) k s) =
        K.indicator (fun k => cartesian c w k s) := by
      funext k
      rw [datedAnnular_mask_cartesian]
      simp only [K, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hEq]
    exact (hw s).indicator hK.nullMeasurableSet
  simp only [normSector, sectorInner_diag_re]
  apply Real.sqrt_le_sqrt
  refine integral_mono
    (integrable_finsetSum _ fun s _ => (hMasked s).integrable_norm_pow (by decide))
    (integrable_finsetSum _ fun s _ => (hw s).integrable_norm_pow (by decide))
    (fun k => Finset.sum_le_sum fun s _ => ?_)
  rw [datedAnnular_mask_cartesian]
  split
  · exact le_rfl
  · simp

private theorem datedAnnular_cartesian_sub (c : Constants) {n : ℕ} (u v : Sector n) :
    cartesian c (u - v) = cartesian c u - cartesian c v := by
  funext k s
  simp only [cartesian, Pi.sub_apply, sub_div]

/-- Ordered labels supported in one annulus and one species admit products
with the same band and species and summable Cartesian approximation errors. -/
theorem datedAnnular_dense {c : Constants} {n : ℕ} {r R : ℝ} (tensor : Bool)
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Set.Icc r R)
    (ht : ∀ᵐ k ∂volume, ∀ s, cartesian c u k s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    ∃ v : ℕ → Sector n,
      (∀ m, v m ∈ Submodule.span ℂ {w : Sector n | ∃ g : Fin n → Amp,
        (∀ i, Amplitude (g i)) ∧ (∀ i, inBand r R (g i)) ∧
        (∀ i, if tensor then TensorOnly (g i) else ScalarOnly (g i)) ∧
        w = invariant c (productLabel g)}) ∧
      Summable (fun m => normSector (cartesian c (u - v m))) := by
  let P := Submodule.span ℂ {w : Sector n | ∃ g : Fin n → Amp,
    (∀ i, Annular (g i)) ∧ w = invariant c (productLabel g)}
  let Q := Submodule.span ℂ {w : Sector n | ∃ g : Fin n → Amp,
    (∀ i, Amplitude (g i)) ∧ (∀ i, inBand r R (g i)) ∧
    (∀ i, if tensor then TensorOnly (g i) else ScalarOnly (g i)) ∧
    w = invariant c (productLabel g)}
  let M := datedAnnular_mask (n := n) c tensor r R
  have hMap : P ≤ Q.comap M := by
    apply Submodule.span_le.mpr
    rintro w ⟨g, hg, rfl⟩
    change datedAnnular_mask c tensor r R (invariant c (productLabel g)) ∈ Q
    rw [datedAnnular_mask_product]
    exact Submodule.subset_span ⟨_, (fun i => datedAnnular_leg_amplitude tensor r R (hg i).1),
      (fun i => datedAnnular_leg_band tensor r R (g i)),
      (fun i => datedAnnular_leg_species tensor r R (g i)), rfl⟩
  have hApprox (m : ℕ) : ∃ w ∈ P, Ordered (cartesian c w) ∧
      normSector (cartesian c (u - w)) < (1 / 2 : ℝ) ^ m :=
    ordered_dense c hu (pow_pos (by norm_num) m)
  choose w hW hOrdered hDist using hApprox
  refine ⟨fun m => M (w m), fun m => hMap (hW m), ?_⟩
  have hGeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  apply hGeom.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _)
  intro m
  have hDiff (i : Spins n) : MemLp (fun k => cartesian c (u - w m) k i) 2 volume := by
    rw [datedAnnular_cartesian_sub]
    exact (hu.1 i).sub ((hOrdered m).1 i)
  have hEq : cartesian c (u - M (w m)) =ᵐ[volume] cartesian c (M (u - w m)) := by
    rw [map_sub, datedAnnular_cartesian_sub, datedAnnular_cartesian_sub]
    filter_upwards [datedAnnular_mask_fixed tensor hs ht] with k hk
    simp only [Pi.sub_apply, show cartesian c (M u) k = cartesian c u k from hk]
  calc
    normSector (cartesian c (u - M (w m))) = normSector (cartesian c (M (u - w m))) :=
      congrArg Real.sqrt (congrArg Complex.re (Boson.sectorInner_congr hEq hEq))
    _ ≤ normSector (cartesian c (u - w m)) := datedAnnular_mask_norm_le tensor hDiff
    _ ≤ (1 / 2 : ℝ) ^ m := (hDist m).le

end QG.Scalar.Scattering
