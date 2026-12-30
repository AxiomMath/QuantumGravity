import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum

/-! Shell observables in the physical momentum coordinates of the occupied release. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical

namespace QG.Scalar.Binding.OccupiedCharges

/-- The physical momentum carried by the legs outside the travelling band. -/
def remaining (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) : Space3 :=
  ∑ a, if outerBand R (frequency c (k a)) then 0 else c.length • k a

theorem remaining_perm (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (π : Equiv.Perm (Fin n)) :
    remaining c R (k ∘ π) = remaining c R k :=
  Equiv.sum_comp π (fun a => if outerBand R (frequency c (k a)) then 0 else c.length • k a)

theorem sectorCharge_perm (c : Constants) (edge : ℝ) (n : ℕ) (k : Shell n)
    (σ : Spins n) (π : Equiv.Perm (Fin n)) :
    sectorCharge c 1 edge true n (k ∘ π) (σ ∘ π) = sectorCharge c 1 edge true n k σ :=
  Equiv.sum_comp π (fun a =>
    if σ a = sc ∧ edge < frequency c (k a) then frequency c (k a) else 0)

theorem measurable_remaining (c : Constants) (R : ℝ) (n : ℕ) :
    Measurable (remaining c R (n := n)) := by
  unfold remaining
  refine Finset.measurable_sum _ fun a _ => ?_
  have hvector : Measurable (fun k : Shell n => c.length • k a) :=
    (measurable_pi_apply a).const_smul c.length
  exact Measurable.ite (RowTablePrice.measurable_frequency_at c a measurableSet_Icc)
    measurable_const hvector

private def momentumObservable (c : Constants) (R : ℝ) : QG.Boson.ShellObservable Space3 where
  value _ := remaining c R
  measurable := measurable_remaining c R
  perm _ π k := remaining_perm c R k π

variable {c : Constants} (x : Realized c) (R : ℝ)

/-- The physical rest-momentum cut, excluding exactly the outer-band legs. -/
def cut (U : Set Space3) : Op x.H :=
  ((momentumObservable c R).spectral (RowTableSpectrum.sectors x)).P U

theorem cut_projection {U : Set Space3} (hU : MeasurableSet U) : IsStarProjection (cut x R U) := by
  let S := (momentumObservable c R).spectral (RowTableSpectrum.sectors x)
  refine ⟨?_, S.symm U hU⟩
  change S.P U * S.P U = S.P U
  rw [← S.inter U U hU hU, Set.inter_self]

theorem cut_wave_shell {U : Set Space3} (hU : MeasurableSet U) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (cut x R U v) k =
      if remaining c R k ∈ U then x.F.wave n v k else 0 :=
  (momentumObservable c R).spectral_event (RowTableSpectrum.sectors x) U hU n v

/-- The literal spin-coordinate momentum cut required by the release placement. -/
theorem cut_wave {U : Set Space3} (hU : MeasurableSet U) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (cut x R U v) k σ =
      if remaining c R k ∈ U then x.F.wave n v k σ else 0 := by
  filter_upwards [cut_wave_shell x R hU n v] with k hk σ
  rw [hk]
  split_ifs <;> rfl

end QG.Scalar.Binding.OccupiedCharges
