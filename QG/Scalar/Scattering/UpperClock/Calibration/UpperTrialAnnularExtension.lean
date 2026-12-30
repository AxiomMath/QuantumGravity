import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProduct
import Mathlib.GroupTheory.Perm.Finite

/-! Inverse Bose extension of a separately symmetric annular product section. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

private def trialBlockPerm {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p+q)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ τ)

private theorem trialBlockPerm_append {V : Type*} {p q : ℕ} (σ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) (u : Fin p → V) (v : Fin q → V) :
    Fin.append u v ∘ trialBlockPerm σ τ = Fin.append (u ∘ σ) (v ∘ τ) := by
  funext i
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  cases i <;> simp [trialBlockPerm, Equiv.permCongr_apply]

private theorem trialBlockPerm_exists {p q : ℕ} (σ : Equiv.Perm (Fin (p+q)))
    (hσ : ∀ i ∈ trialAnnularPattern p q, σ i ∈ trialAnnularPattern p q) :
    ∃ ρ τ, σ = trialBlockPerm ρ τ := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let f : Equiv.Perm (Fin p ⊕ Fin q) := Equiv.permCongr e.symm σ
  have hf : Set.MapsTo f (range Sum.inl) (range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have hi : e (Sum.inl i) ∈ trialAnnularPattern p q :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hσ _ hi)
    refine ⟨j, ?_⟩
    change e (Sum.inl j) = σ (e (Sum.inl i)) at hj
    apply e.injective
    simpa only [f, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using hj
  obtain ⟨⟨ρ, τ⟩, he⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hf
  refine ⟨ρ, τ, ?_⟩
  apply Equiv.ext
  intro i
  have h := congrArg (fun g : Equiv.Perm (Fin p ⊕ Fin q) => e (g (e.symm i))) he
  simpa only [trialBlockPerm, ← show e = finSumFinEquiv from rfl, f, Equiv.Perm.sumCongrHom_apply,
    Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using h.symm

private def trialSortedPermutations {p q : ℕ} (V : Set Space3) (k : Shell (p+q)) :
    Finset (Equiv.Perm (Fin (p+q))) :=
  Finset.univ.filter fun σ => k ∘ σ ∈ trialActivePattern V (trialAnnularPattern p q)

private theorem trialSortedPermutations_base {p q : ℕ} {V : Set Space3} {k : Shell (p+q)}
    (h : k ∈ trialActivePattern V (trialAnnularPattern p q)) :
    (trialSortedPermutations V k).Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩

private theorem trialSortedPermutations_block {p q : ℕ} {V : Set Space3} {k : Shell (p+q)}
    (h : k ∈ trialActivePattern V (trialAnnularPattern p q))
    {σ : Equiv.Perm (Fin (p+q))} (hσ : σ ∈ trialSortedPermutations V k) :
    ∃ ρ τ, σ = trialBlockPerm ρ τ := by
  apply trialBlockPerm_exists σ
  intro i hi
  have h₀ : trialActiveLegs V k = trialAnnularPattern p q := h
  have h₁ : trialActiveLegs V (k ∘ σ) = trialAnnularPattern p q := (Finset.mem_filter.mp hσ).2
  rw [← h₁] at hi
  rw [← h₀]
  simpa only [trialActiveLegs, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi

/-- On each total occupation the inverse extension averages over all
permutations that place the active legs first. -/
def trialAnnularExtend {p q : ℕ} (V : Set Space3)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ) : Sector (p+q) := fun k i =>
  let S := trialSortedPermutations V k
  (∑ σ ∈ S, g ((trialAnnularAppend p q).symm (k ∘ σ))
    ((fun j => i (σ (j.castAdd q))), (fun j => i (σ (j.natAdd p))))) /
      ((S.card : ℂ) * (Real.sqrt ((p+q).choose p : ℝ) : ℂ))

private theorem trialSortedPermutations_map {p q : ℕ} (V : Set Space3) (k : Shell (p+q))
    (σ : Equiv.Perm (Fin (p+q))) :
    (trialSortedPermutations V (k ∘ σ)).map (Equiv.mulLeft σ).toEmbedding =
      trialSortedPermutations V k := by
  ext τ
  rw [Finset.mem_map_equiv]
  simp only [trialSortedPermutations, Finset.mem_filter, Finset.mem_univ, true_and]
  have he : (k ∘ ⇑σ) ∘ ⇑((Equiv.mulLeft σ).symm τ) = k ∘ τ := by
    change k ∘ ⇑(σ * ((Equiv.mulLeft σ).symm τ)) = _
    rw [show σ * ((Equiv.mulLeft σ).symm τ) = τ from (Equiv.mulLeft σ).apply_symm_apply τ]
  rw [he]

/-- The output of the extension is fully Bose invariant. -/
theorem trialAnnularExtend_perm {p q : ℕ} (V : Set Space3)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    (σ : Equiv.Perm (Fin (p+q))) (k : Shell (p+q)) (i : Spins (p+q)) :
    trialAnnularExtend V g (k ∘ σ) (i ∘ σ) = trialAnnularExtend V g k i := by
  have hmap := trialSortedPermutations_map V k σ
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  unfold trialAnnularExtend
  dsimp only
  rw [hcard]
  congr 1
  rw [← hmap, Finset.sum_map]
  rfl

open private trialActivePattern_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-- The extension has exactly the required active occupation support. -/
theorem trialAnnularExtend_zero {p q : ℕ} (V : Set Space3)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    {k : Shell (p+q)} (hk : (trialActiveLegs V k).card ≠ p) :
    trialAnnularExtend V g k = 0 := by
  have hS : trialSortedPermutations V k = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨σ, hσ⟩
    have he := (trialActivePattern_perm V (trialAnnularPattern p q) σ k).mp (Finset.mem_filter.mp hσ).2
    change trialActiveLegs V k = _ at he
    exact hk (by rw [he, Finset.card_map, card_trialAnnularPattern])
  funext i
  simp [trialAnnularExtend, hS]

/-- A measurable product section extends to a measurable full Bose wave. -/
theorem trialAnnularExtend_measurable {p q : ℕ} {V : Set Space3} (hV : MeasurableSet V)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    (hg : ∀ i, Measurable (g · i)) (i : Spins (p+q)) :
    Measurable (trialAnnularExtend V g · i) := by
  simp only [trialAnnularExtend, trialSortedPermutations, Finset.sum_filter, Finset.card_filter]
  apply Measurable.div
  · apply Finset.measurable_sum
    intro σ _
    have hσ := (Boson.shell_perm_preserving σ).measurable
    exact ((hg _).comp ((trialAnnularAppend p q).symm.measurable.comp hσ)).ite
      (hσ (trialActivePattern_measurable hV _)) measurable_const
  · push_cast
    apply Measurable.mul_const
    apply Finset.measurable_sum
    intro σ _
    have hσ := (Boson.shell_perm_preserving σ).measurable
    exact (Measurable.ite (hσ (trialActivePattern_measurable hV _))
      measurable_const measurable_const)

/-- Every square-integrable component extends from the product of the
restricted measures to a square-integrable Cartesian Bose component. -/
theorem trialAnnularExtend_memLp {p q : ℕ} {V : Set Space3} (hV : MeasurableSet V)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    (hg : ∀ i, Measurable (g · i))
    (h₂ : ∀ i, MemLp (g · i) 2
      ((volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q))))
    (i : Spins (p+q)) : MemLp (trialAnnularExtend V g · i) 2 volume := by
  let E := trialAnnularAppend p q
  let M := trialActivePattern V (trialAnnularPattern p q)
  let comp (σ : Equiv.Perm (Fin (p+q))) (k : Shell (p+q)) :=
    g (E.symm (k ∘ σ)) (fun j => i (σ (j.castAdd q)), fun j => i (σ (j.natAdd p)))
  let sel (σ : Equiv.Perm (Fin (p+q))) := (fun k : Shell (p+q) => k ∘ σ) ⁻¹' M
  have hsel (σ : Equiv.Perm (Fin (p+q))) : MeasurableSet (sel σ) :=
    (Boson.shell_perm_preserving σ).measurable (trialActivePattern_measurable hV _)
  have hterm (σ : Equiv.Perm (Fin (p+q))) : MemLp ((sel σ).indicator (comp σ)) 2 volume := by
    rw [memLp_indicator_iff_restrict (hsel σ).nullMeasurableSet]
    exact (h₂ _).comp_measurePreserving
      ((trialAnnularAppend_measurePreserving hV p q).symm E |>.comp
        ((Boson.shell_perm_preserving σ).restrict_preimage (trialActivePattern_measurable hV _)))
  let w (k : Shell (p+q)) := ∑ σ : Equiv.Perm (Fin (p+q)), (sel σ).indicator (comp σ) k
  have hw : MemLp w 2 volume := memLp_finsetSum Finset.univ fun σ _ => hterm σ
  let B := Real.sqrt ((p+q).choose p : ℝ)
  have hB : 0 < B := Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (n := p+q) (k := p) (by omega))
  apply hw.of_le_mul (c := B⁻¹) (trialAnnularExtend_measurable hV g hg i).aestronglyMeasurable
  refine Eventually.of_forall fun k => ?_
  have he : (∑ σ ∈ trialSortedPermutations V k, comp σ k) = w k := by
    simp only [trialSortedPermutations, Finset.sum_filter, w, sel, Set.indicator, Set.mem_preimage]
    rfl
  change ‖(∑ σ ∈ trialSortedPermutations V k, comp σ k) /
    (((trialSortedPermutations V k).card : ℂ) * (B : ℂ))‖ ≤ _
  rw [he, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hB.le]
  by_cases h : (trialSortedPermutations V k).card = 0
  · simp [h, mul_nonneg (inv_nonneg.mpr hB.le) (norm_nonneg _)]
  · have hcard : (1 : ℝ) ≤ (trialSortedPermutations V k).card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    calc
      _ ≤ ‖w k‖ / B := div_le_div_of_nonneg_left (norm_nonneg _) hB
        (by simpa using mul_le_mul_of_nonneg_right hcard hB.le)
      _ = _ := by ring

/-- The extension of a separately screened product section is a valid Fock
wave. Screening is required almost everywhere for the product pattern. -/
theorem trialAnnularExtend_valid {p q : ℕ} {V : Set Space3} (hV : MeasurableSet V)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    (hg : ∀ i, Measurable (g · i))
    (h₂ : ∀ i, MemLp (g · i) 2
      ((volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q))))
    (hS : ∀ᵐ k ∂(volume.restrict (trialActivePattern V (trialAnnularPattern p q))),
      ∀ (i : Spins (p+q)) (j : Fin (p+q)), Screen (k j) fun a =>
        g ((trialAnnularAppend p q).symm k)
          (fun l => Function.update i j a (l.castAdd q), fun l => Function.update i j a (l.natAdd p))) :
    SymmetricSector (trialAnnularExtend V g) := by
  refine ⟨fun i => trialAnnularExtend_memLp hV g hg h₂ i,
    fun σ => Eventually.of_forall fun k i => trialAnnularExtend_perm V g σ k i, ?_⟩
  have hS' := (ae_restrict_iff' (trialActivePattern_measurable hV (trialAnnularPattern p q))).mp hS
  have hscreen : ∀ᵐ k ∂volume, ∀ (σ : Equiv.Perm (Fin (p+q)))
      (_ : σ ∈ trialSortedPermutations V k) (i : Spins (p+q)) (j : Fin (p+q)),
      Screen (k j) fun a => g ((trialAnnularAppend p q).symm (k ∘ σ))
        (fun l => Function.update i j a (σ (l.castAdd q)),
          fun l => Function.update i j a (σ (l.natAdd p))) := by
    apply ae_all_iff.mpr
    intro σ
    filter_upwards [(Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hS'] with k hk hσ i j
    have hs := hk ((Finset.mem_filter.mp hσ).2) (i ∘ σ) (σ.symm j)
    simpa only [← Function.update_comp_equiv, Function.comp_apply, Equiv.apply_symm_apply] using hs
  filter_upwards [hscreen] with k hk i j
  let f (σ : Equiv.Perm (Fin (p+q))) (a : Component) := g ((trialAnnularAppend p q).symm (k ∘ σ))
    (fun l => Function.update i j a (σ (l.castAdd q)), fun l => Function.update i j a (σ (l.natAdd p)))
  let R := ((trialSortedPermutations V k).card : ℂ) * (Real.sqrt ((p+q).choose p : ℝ) : ℂ)
  have hsum : Screen (k j) (∑ σ ∈ trialSortedPermutations V k, f σ) :=
    Finset.sum_induction f (Screen (k j)) (fun _ _ => Boson.screen_add)
      (Boson.screen_zero _) (fun σ hσ => hk σ hσ i j)
  have hs := Boson.screen_smul R⁻¹ hsum
  change Screen (k j) (fun a => R⁻¹ • (∑ σ ∈ trialSortedPermutations V k, f σ) a) at hs
  simpa only [Finset.sum_apply, smul_eq_mul, ← div_eq_inv_mul, f, R, trialAnnularExtend] using hs

/-- The inverse extension recovers the supplied product section on its
labelled pattern with the same binomial normalization as the restriction. -/
theorem trialAnnularExtend_normalized {p q : ℕ} {V : Set Space3}
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    (hs : ∀ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) z i,
      g (z.1 ∘ σ, z.2 ∘ τ) (i.1 ∘ σ, i.2 ∘ τ) = g z i)
    {z : Shell p × Shell q} (hz : z ∈ trialLegSet V p ×ˢ trialLegSet Vᶜ q)
    (i : Spins p × Spins q) :
    (Real.sqrt ((p+q).choose p : ℝ) : ℂ) *
      trialAnnularExtend V g (Fin.append z.1 z.2) (Fin.append i.1 i.2) = g z i := by
  let k := Fin.append z.1 z.2
  let S := trialSortedPermutations V k
  have hk : k ∈ trialActivePattern V (trialAnnularPattern p q) := by
    change Fin.append z.1 z.2 ∈ _
    rw [← trialAnnularAppend_apply]
    have hm : z ∈ trialAnnularAppend p q ⁻¹' trialActivePattern V (trialAnnularPattern p q) := by
      rw [trialAnnularAppend_preimage]
      exact hz
    exact hm
  have hG (σ : Equiv.Perm (Fin (p+q))) (hσ : σ ∈ S) :
      g ((trialAnnularAppend p q).symm (k ∘ σ))
        ((fun j => (Fin.append i.1 i.2) (σ (j.castAdd q))),
          (fun j => (Fin.append i.1 i.2) (σ (j.natAdd p)))) = g z i := by
    obtain ⟨ρ, τ, rfl⟩ := trialSortedPermutations_block hk hσ
    have he : (trialAnnularAppend p q).symm (k ∘ trialBlockPerm ρ τ) = (z.1 ∘ ρ, z.2 ∘ τ) := by
      apply (trialAnnularAppend p q).injective
      rw [MeasurableEquiv.apply_symm_apply, trialAnnularAppend_apply]
      exact trialBlockPerm_append ρ τ _ _
    have hi₁ : (fun j => (Fin.append i.1 i.2) (trialBlockPerm ρ τ (j.castAdd q))) = i.1 ∘ ρ := by
      funext j
      exact congrFun (trialBlockPerm_append ρ τ i.1 i.2) (j.castAdd q) |>.trans (Fin.append_left _ _ _)
    have hi₂ : (fun j => (Fin.append i.1 i.2) (trialBlockPerm ρ τ (j.natAdd p))) = i.2 ∘ τ := by
      funext j
      exact congrFun (trialBlockPerm_append ρ τ i.1 i.2) (j.natAdd p) |>.trans (Fin.append_right _ _ _)
    rw [he, hi₁, hi₂, hs]
  have hS : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (trialSortedPermutations_base hk).card_pos.ne'
  have hroot : (Real.sqrt ((p+q).choose p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (n := p+q) (k := p) (by omega))).ne'
  change _ * ((∑ σ ∈ S, _) / _) = _
  rw [Finset.sum_congr rfl hG, Finset.sum_const, nsmul_eq_mul]
  change (Real.sqrt ((p+q).choose p : ℝ) : ℂ) *
    (((S.card : ℂ) * g z i) / ((S.card : ℂ) * (Real.sqrt ((p+q).choose p : ℝ) : ℂ))) = g z i
  field_simp

private def trialAnnularSpinAppend (p q : ℕ) : Spins p × Spins q ≃ Spins (p+q) where
  toFun a := Fin.append a.1 a.2
  invFun a := (fun i => a (i.castAdd q), fun i => a (i.natAdd p))
  left_inv a := by simp
  right_inv a := by
    funext i
    exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- Squared Hilbert mass of the inverse Bose extension is exactly the
product mass with counting measure on both spin tuples. -/
theorem trialAnnularExtend_mass {p q : ℕ} {V : Set Space3} (hV : MeasurableSet V)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ)
    (hs : ∀ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) z i,
      g (z.1 ∘ σ, z.2 ∘ τ) (i.1 ∘ σ, i.2 ∘ τ) = g z i)
    (hv : SymmetricSector (trialAnnularExtend V g)) :
    (∫⁻ k, trialSectorDensity (trialAnnularExtend V g) k) =
      ∫⁻ z, ∑ i, ‖g z i‖ₑ^2
        ∂((volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q))) := by
  let A := {k : Shell (p+q) | (trialActiveLegs V k).card = p}
  have hA : MeasurableSet A := by
    have he : A = ⋃ I : Finset (Fin (p+q)), ⋃ (_h : I.card = p), trialActivePattern V I := by
      ext k
      change (trialActiveLegs V k).card = p ↔ _
      simp only [mem_iUnion]
      constructor
      · intro h
        exact ⟨_, h, rfl⟩
      · rintro ⟨I, hI, h⟩
        exact (congrArg Finset.card (show trialActiveLegs V k = I from h)).trans hI
    rw [he]
    exact MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun _ => trialActivePattern_measurable hV I
  have he : A.indicator (trialSectorDensity (trialAnnularExtend V g)) =
      trialSectorDensity (trialAnnularExtend V g) := by
    funext k
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk, trialSectorDensity, trialAnnularExtend_zero V g hk]
      simp
  rw [← he, lintegral_indicator hA, trialAnnularAppend_sector_norm hV hv]
  apply lintegral_congr_ae
  have hm : ∀ᵐ z ∂((volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q))),
      z ∈ trialLegSet V p ×ˢ trialLegSet Vᶜ q := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((trialLegSet_measurable hV p).prod (trialLegSet_measurable hV.compl q))
  filter_upwards [hm] with z hz
  unfold trialSectorDensity
  rw [← (trialAnnularSpinAppend p q).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt ((p+q).choose p : ℝ) : ℂ) *
    trialAnnularExtend V g (Fin.append z.1 z.2) (Fin.append i.1 i.2)‖ₑ ^ 2 = _
  rw [trialAnnularExtend_normalized g hs hz]

end QG.Scalar.Scattering
