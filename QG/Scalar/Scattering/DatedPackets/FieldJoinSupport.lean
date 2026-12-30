import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailVacuum

/-! Finite Bose joins add the energy cutoffs and preserve a common colour-tail
vacuum window. Spatial flight preserves both windows. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

private theorem fieldJoinSupport_fixed_iff {H : Hilbert} (S : Sectors H) (P : Op H)
    (A : ∀ n, Shell n → Prop)
    (hP : ∀ n v, ∀ᵐ k ∂volume, S.wave n (P v) k =
      if A n k then S.wave n v k else 0) (v : H.E) :
    P v = v ↔ ∀ n, ∀ᵐ k ∂volume, ¬ A n k → S.wave n v k = 0 := by
  constructor
  · intro hv n
    filter_upwards [hP n v] with k hk hBad
    rwa [hv, ite_eq_right hBad] at hk
  · intro hv
    apply S.ext
    intro n
    filter_upwards [hP n v, hv n] with k hk hz
    by_cases hGood : A n k
    · simpa only [ite_eq_left hGood] using hk
    · rw [hk, ite_eq_right hGood, hz hGood]

private theorem fieldJoinSupport_join {H : Hilbert} (S : Sectors H)
    (P₁ P₂ P : Op H) (A₁ A₂ A : ∀ n, Shell n → Prop)
    (hP₁ : ∀ n v, ∀ᵐ k ∂volume, S.wave n (P₁ v) k =
      if A₁ n k then S.wave n v k else 0)
    (hP₂ : ∀ n v, ∀ᵐ k ∂volume, S.wave n (P₂ v) k =
      if A₂ n k then S.wave n v k else 0)
    (hP : ∀ n v, ∀ᵐ k ∂volume, S.wave n (P v) k =
      if A n k then S.wave n v k else 0)
    (hAppend : ∀ i j (k : Shell (i+j)),
      A₁ i (k ∘ Fin.castAdd j) → A₂ j (k ∘ Fin.natAdd i) → A (i+j) k)
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) (k : Shell n), A n (k ∘ σ) ↔ A n k)
    (r s : ℕ) {u v : H.E} (hu : P₁ u = u) (hv : P₂ v = v) :
    P (fieldJoin S r s (orderedPure u v)) = fieldJoin S r s (orderedPure u v) := by
  have hU := (fieldJoinSupport_fixed_iff S P₁ A₁ hP₁ u).mp hu
  have hV := (fieldJoinSupport_fixed_iff S P₂ A₂ hP₂ v).mp hv
  have hTerm (i j : ℕ) :
      P ((orderedSplit S i j).adjoint (orderedPure u v)) =
        (orderedSplit S i j).adjoint (orderedPure u v) := by
    let w := (orderedSplit S i j).adjoint (orderedPure u v)
    apply (fieldJoinSupport_fixed_iff S P A hP w).mpr
    intro n
    by_cases hCount : n = i+j
    · subst n
      let e := fieldJoinAppend i j
      have he := (fieldJoinAppend_preserving i j).symm e
      let F := addSlot (S.wave i u) (S.wave j v)
      have hProduct : ∀ᵐ k ∂volume, ¬ A (i+j) k → F k = 0 := by
        filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae
          (hU i), (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae (hV j)]
          with k hu' hv' hBad
        change ¬ A₁ i (k ∘ Fin.castAdd j) → S.wave i u (k ∘ Fin.castAdd j) = 0 at hu'
        change ¬ A₂ j (k ∘ Fin.natAdd i) → S.wave j v (k ∘ Fin.natAdd i) = 0 at hv'
        funext a
        change S.wave i u (k ∘ Fin.castAdd j) (a ∘ Fin.castAdd j) *
          S.wave j v (k ∘ Fin.natAdd i) (a ∘ Fin.natAdd i) = 0
        by_cases h₁ : A₁ i (k ∘ Fin.castAdd j)
        · have h₂ : ¬ A₂ j (k ∘ Fin.natAdd i) := fun h₂ => hBad (hAppend i j k h₁ h₂)
          simp only [hv' h₂, Pi.zero_apply, mul_zero]
        · simp only [hu' h₁, Pi.zero_apply, zero_mul]
      have hEach (σ : Equiv.Perm (Fin (i+j))) :
          ∀ᵐ k ∂volume, ¬ A (i+j) (k ∘ σ) → F (k ∘ σ) = 0 :=
        (shell_perm_preserving σ).quasiMeasurePreserving.ae hProduct
      filter_upwards [orderedSplit_adjoint_wave S i j u v, ae_all_iff.mpr hEach]
        with k hk hEach' hBad
      have hSymm : symmetrize F k = 0 := by
        funext a
        have hz (σ : Equiv.Perm (Fin (i+j))) : F (k ∘ σ) = 0 :=
          hEach' σ (fun hGood => hBad ((hPerm (i+j) σ k).mp hGood))
        simp [symmetrize, hz]
      change S.wave (i+j) w k = _ at hk
      rw [hk]
      change Real.sqrt ((i+j).choose i) • symmetrize F k = 0
      rw [hSymm, smul_zero]
    · have hOther := orderedCount_wave_other S hCount w
      change S.wave n (orderedCount S (i+j) ((orderedSplit S i j).adjoint
        (orderedPure u v))) =ᵐ[volume] 0 at hOther
      rw [orderedSplit_adjoint_count S i j] at hOther
      exact hOther.mono fun _ hk _ => hk
  simp only [fieldJoin, sum_apply, map_sum, hTerm]

private theorem fieldJoinSupport_flight {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (P : Op x.H)
    (A : ∀ n, Shell n → Prop)
    (hP : ∀ n v, ∀ᵐ k ∂volume, S.wave n (P v) k =
      if A n k then S.wave n v k else 0)
    (t : ℝ) {u : x.H.E} (hu : P u = u) : P (fieldFlight x t u) = fieldFlight x t u := by
  have hU := (fieldJoinSupport_fixed_iff S P A hP u).mp hu
  apply (fieldJoinSupport_fixed_iff S P A hP _).mpr
  intro n
  have hFlight := fieldFlight_wave x n u t
  rw [hF] at hFlight
  filter_upwards [hFlight, hU n] with k hk hu' hBad
  change S.wave n (fieldFlight x t u) k =
    forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave n u k at hk
  rw [hk, hu' hBad, smul_zero]

private theorem fieldJoinSupport_energy_wave {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (D : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, S.wave n (x.F.energy.P (Iic D) v) k =
      if (freeTotal c.hbar k).1 ≤ D then S.wave n v k else 0 := by
  have h := x.F.particles (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n v
  rw [← x.F.totalEnergy (Iic D) measurableSet_Iic] at h
  have hW : x.F.wave = S.wave := by rw [hF]; rfl
  rwa [hW] at h

/-- Joining two free-energy-clipped vectors adds the two energy ceilings. -/
theorem fieldJoin_energy_fixed {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (r s : ℕ) {D E : ℝ} {u v : x.H.E}
    (hu : x.F.energy.P (Iic D) u = u) (hv : x.F.energy.P (Iic E) v = v) :
    x.F.energy.P (Iic (D+E)) (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure u v) := by
  let A (b : ℝ) (n : ℕ) (k : Shell n) := (freeTotal c.hbar k).1 ≤ b
  refine fieldJoinSupport_join S _ _ _ (A D) (A E) (A (D+E))
    (fieldJoinSupport_energy_wave S hF D) (fieldJoinSupport_energy_wave S hF E)
    (fieldJoinSupport_energy_wave S hF (D+E)) ?_ ?_ r s hu hv
  · intro i j k h₁ h₂
    dsimp only [A] at h₁ h₂ ⊢
    simpa only [freeTotal_time, Fin.sum_univ_add, Function.comp_apply] using add_le_add h₁ h₂
  · intro n σ k
    dsimp only [A]
    have h : freeTotal c.hbar (k ∘ σ) = freeTotal c.hbar k :=
      (ShellObservable.charge c.hbar).perm n σ k
    rw [h]

/-- Spatial flight preserves a free-energy clip. -/
theorem fieldFlight_energy_fixed {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {D : ℝ} {u : x.H.E} (hu : x.F.energy.P (Iic D) u = u) :
    x.F.energy.P (Iic D) (fieldFlight x t u) = fieldFlight x t u :=
  fieldJoinSupport_flight S hF _ (fun _ k => (freeTotal c.hbar k).1 ≤ D)
    (fieldJoinSupport_energy_wave S hF D) t hu

private def fieldJoinSupport_colourClear (d : ℕ) (J : ℕ → ℝ) (colour M : ℕ)
    (n : ℕ) (k : Shell n) : Prop :=
  ∀ i, ‖k i‖ ∉ wickVertexDyadic_colourTailRadii d J colour M

private theorem fieldJoinSupport_colour_wave {H : Hilbert} (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (colour M : ℕ) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (wickVertexDyadic_colourTailVacuum S d J colour M v) k =
      if fieldJoinSupport_colourClear d J colour M n k then S.wave n v k
      else 0 := by
  let B := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J colour M}
  let hB : MeasurableSet B := (wickVertexDyadic_colourTailRadii_measurable d J colour M).preimage
    continuous_norm.measurable
  let A := relativeEntry_countBandNumber B hB
  filter_upwards [A.spectral_event S (Iio 1) measurableSet_Iio n v] with k hk
  change S.wave n (wickVertexDyadic_colourTailVacuum S d J colour M v) k = _ at hk
  rw [hk]
  have hEmpty : A.value n k ∈ Iio (1 : ℝ) ↔ ∀ i : Fin n, k i ∉ B := by
    constructor
    · intro h i hi
      have hSingle : (1 : ℝ) ≤ A.value n k := by
        change (1 : ℝ) ≤ ∑ j : Fin n, if k j ∈ B then 1 else 0
        calc
          1 = (if k i ∈ B then (1 : ℝ) else 0) := (ite_eq_left hi).symm
          _ ≤ _ := Finset.single_le_sum (f := fun j : Fin n => if k j ∈ B then (1 : ℝ) else 0)
            (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
      exact (not_lt_of_ge hSingle) h
    · intro h
      change (∑ j : Fin n, if k j ∈ B then (1 : ℝ) else 0) < 1
      simp [h]
  change A.value n k ∈ Iio (1 : ℝ) ↔ fieldJoinSupport_colourClear d J colour M n k at hEmpty
  by_cases h : fieldJoinSupport_colourClear d J colour M n k
  · rw [ite_eq_left (hEmpty.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hm => h (hEmpty.mp hm)), ite_eq_right h]

/-- Joining two vectors in the same colour-tail vacuum keeps the joined
vector in that vacuum window, with every other momentum band retained. -/
theorem fieldJoin_colourTailVacuum_fixed {H : Hilbert} (S : Sectors H)
    (d : ℕ) (J : ℕ → ℝ) (colour M r s : ℕ) {u v : H.E}
    (hu : wickVertexDyadic_colourTailVacuum S d J colour M u = u)
    (hv : wickVertexDyadic_colourTailVacuum S d J colour M v = v) :
    wickVertexDyadic_colourTailVacuum S d J colour M (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure u v) := by
  let A := fieldJoinSupport_colourClear d J colour M
  have hWave := fieldJoinSupport_colour_wave S d J colour M
  refine fieldJoinSupport_join S _ _ _ A A A hWave hWave hWave ?_ ?_ r s hu hv
  · intro i j k h₁ h₂ l
    cases l using Fin.addCases with
    | left l => exact h₁ l
    | right l => exact h₂ l
  · intro n σ k
    change (∀ i : Fin n, ‖k (σ i)‖ ∉ wickVertexDyadic_colourTailRadii d J colour M) ↔ _
    exact (σ.surjective.forall
      (p := fun i => ‖k i‖ ∉ wickVertexDyadic_colourTailRadii d J colour M)).symm

/-- Spatial flight preserves the colour-tail vacuum. -/
theorem fieldFlight_colourTailVacuum_fixed {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : ℕ) (J : ℕ → ℝ) (colour M : ℕ) (t : ℝ) {u : x.H.E}
    (hu : wickVertexDyadic_colourTailVacuum S d J colour M u = u) :
    wickVertexDyadic_colourTailVacuum S d J colour M (fieldFlight x t u) =
      fieldFlight x t u :=
  fieldJoinSupport_flight S hF _ (fieldJoinSupport_colourClear d J colour M)
    (fieldJoinSupport_colour_wave S d J colour M) t hu

end QG.Scalar.Scattering
