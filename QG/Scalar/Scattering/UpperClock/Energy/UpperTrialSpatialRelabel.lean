import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialCarrier

/-! Permute all active legs in the measured chart at fixed physical total. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

/-- A permutation of Cartesian slots, written with the source index for
each new slot. -/
def trialShellPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Shell n ≃ᵐ Shell n :=
  MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm

theorem trialShellPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Shell n) (i : Fin n) :
    trialShellPerm σ q i = q (σ i) := by
  simpa only [trialShellPerm, Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => Space3) q (σ i))

theorem trialShellPerm_measurePreserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (trialShellPerm σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => Space3) σ.symm

/-- Reorder the full list, then retain its independent coordinates. -/
def trialSpatialFibrePerm (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (q : Shell n) : Shell n :=
  fun i => atSpatial c P q (σ i.castSucc)

theorem atSpatial_trialSpatialFibrePerm (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (q : Shell n) :
    atSpatial c P (trialSpatialFibrePerm c P σ q) = fun i => atSpatial c P q (σ i) := by
  have hsum : ∑ i, atSpatial c P q (σ i) = c.hbar⁻¹ • P := by
    rw [Equiv.sum_comp σ, atSpatial_eq_snoc, Fin.sum_univ_castSucc]
    simp [add_sub_cancel]
  rw [atSpatial_eq_snoc]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, ← hsum, Fin.sum_univ_castSucc]
    simp only [trialSpatialFibrePerm, add_sub_cancel_left]
  · exact Fin.snoc_castSucc ..

private theorem trialSpatialFibrePerm_mul (c : Constants) (P : Space3) {n : ℕ}
    (σ ρ : Equiv.Perm (Fin (n+1))) :
    trialSpatialFibrePerm c P (σ * ρ) = trialSpatialFibrePerm c P ρ ∘ trialSpatialFibrePerm c P σ := by
  funext q i
  exact (congrFun (atSpatial_trialSpatialFibrePerm c P σ q) (ρ i.castSucc)).symm

private theorem trialSpatialFibrePerm_one (c : Constants) (P : Space3) (n : ℕ) :
    trialSpatialFibrePerm c P (1 : Equiv.Perm (Fin (n+1))) = id := by
  funext q i
  simp [trialSpatialFibrePerm, atSpatial_eq_snoc]

private theorem trialSpatialFibrePerm_swap_last (c : Constants) (P : Space3) {n : ℕ}
    (i : Fin (n+1)) :
    MeasurePreserving (trialSpatialFibrePerm c P (Equiv.swap i.castSucc (Fin.last (n+1)))) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) i
  have he : MeasurePreserving e (volume : Measure (Shell (n+1)))
      ((volume : Measure Space3).prod (volume : Measure (Shell n))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space3) i
  let a := c.hbar⁻¹ • P
  let g (q : Shell n) (x : Space3) := (a - ∑ j, q j) - x
  have hg : MeasurePreserving (fun z : Shell n × Space3 => (z.1,g z.1 z.2))
      ((volume : Measure (Shell n)).prod (volume : Measure Space3))
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)) := by
    apply (MeasurePreserving.id (volume : Measure (Shell n))).skew_product (g := g)
    · exact (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply j).comp measurable_fst)).sub measurable_snd
    · exact Filter.Eventually.of_forall fun q => by
        simpa only [g, sub_eq_add_neg, Function.comp_def] using
          ((measurePreserving_add_left (volume : Measure Space3) (a + -(∑ j, q j))).comp
            (measurePreserving_neg (volume : Measure Space3))).map_eq
  let T (z : Space3 × Shell n) := (g z.2 z.1,z.2)
  have hT : MeasurePreserving T ((volume : Measure Space3).prod (volume : Measure (Shell n)))
      ((volume : Measure Space3).prod (volume : Measure (Shell n))) :=
    measurePreserving_swap.comp (hg.comp measurePreserving_swap)
  have h : MeasurePreserving (e.symm ∘ T ∘ e) (volume : Measure (Shell (n+1))) volume :=
    (he.symm e).comp (hT.comp he)
  convert h using 1
  funext q
  apply e.injective
  rw [Function.comp_apply, e.apply_symm_apply]
  apply Prod.ext
  · change atSpatial c P q (Equiv.swap i.castSucc (Fin.last (n+1)) i.castSucc) =
      (a - ∑ j, q (i.succAbove j)) - q i
    rw [Equiv.swap_apply_left, atSpatial_eq_snoc, Fin.snoc_last,
      i.sum_univ_succAbove q]
    abel
  · funext j
    change atSpatial c P q (Equiv.swap i.castSucc (Fin.last (n+1)) (i.succAbove j).castSucc) =
      q (i.succAbove j)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne (Fin.succAbove_ne _ _))
      (Fin.castSucc_ne_last _), atSpatial_eq_snoc, Fin.snoc_castSucc]

/-- Active-slot relabelling preserves the fibre Lebesgue measure for every
total, including the zero total and the zero-dimensional one-leg fibre. -/
theorem trialSpatialFibrePerm_measurePreserving (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) : MeasurePreserving (trialSpatialFibrePerm c P σ) volume volume := by
  have hmul (ρ π : Equiv.Perm (Fin (n+1)))
      (hρ : MeasurePreserving (trialSpatialFibrePerm c P ρ) volume volume)
      (hπ : MeasurePreserving (trialSpatialFibrePerm c P π) volume volume) :
      MeasurePreserving (trialSpatialFibrePerm c P (ρ * π)) volume volume := by
    rw [trialSpatialFibrePerm_mul]
    exact hπ.comp hρ
  have hlast (i : Fin (n+1)) :
      MeasurePreserving (trialSpatialFibrePerm c P (Equiv.swap i (Fin.last n))) volume volume := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Equiv.swap_eq_one_iff.mpr rfl, trialSpatialFibrePerm_one]
      exact MeasurePreserving.id _
    · cases n with
      | zero => exact j.elim0
      | succ n => exact trialSpatialFibrePerm_swap_last c P j
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [trialSpatialFibrePerm_one]
    exact MeasurePreserving.id _
  | swap_mul ρ i j hij hρ =>
    refine hmul _ _ ?_ hρ
    by_cases hi : i = Fin.last n
    · subst i
      rw [Equiv.swap_comm]
      exact hlast j
    by_cases hj : j = Fin.last n
    · subst j
      exact hlast i
    rw [← Equiv.swap_mul_swap_mul_swap (y := Fin.last n) hj hij.symm]
    rw [Equiv.swap_comm (Fin.last n) i]
    exact hmul _ _ (hmul _ _ (hlast i) (hlast j)) (hlast i)

/-- The measured reindexing of a single spatial fibre. The inverse uses
the inverse slot permutation at the same total. -/
def trialSpatialFibrePermEquiv (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) : Shell n ≃ᵐ Shell n where
  toFun := trialSpatialFibrePerm c P σ
  invFun := trialSpatialFibrePerm c P σ⁻¹
  left_inv q := by
    change (trialSpatialFibrePerm c P σ⁻¹ ∘ trialSpatialFibrePerm c P σ) q = q
    rw [← trialSpatialFibrePerm_mul, mul_inv_cancel, trialSpatialFibrePerm_one]
    rfl
  right_inv q := by
    change (trialSpatialFibrePerm c P σ ∘ trialSpatialFibrePerm c P σ⁻¹) q = q
    rw [← trialSpatialFibrePerm_mul, inv_mul_cancel, trialSpatialFibrePerm_one]
    rfl
  measurable_toFun := (trialSpatialFibrePerm_measurePreserving c P σ).measurable
  measurable_invFun := (trialSpatialFibrePerm_measurePreserving c P σ⁻¹).measurable

end QG.Scalar.Scattering
