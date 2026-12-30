import QG.Scalar.Integration.Emission.RegisteredHardLegProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTablePrice
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell

/-! V, positive test on the unperturbed end of the comparison.
In the central aperture discard configurations whose energy above
R^(-2/3) reaches R^(1/3). This also controls the rounded ratio
on a growing aperture at each fixed stage. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Canonical.CellRegion (shellSetProjection shellSetProjection_wave shellSetProjection_projection)
open QG.Scalar.Binding.HardLarge (frequency_nonneg bandSum_eq_sum_legs)
open QG.Scalar.Binding.RowTablePrice (measurable_frequency_at measurable_bandSum)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {a b R : ℝ} {n : ℕ} {k : Shell n}

def quiet (c : Constants) (a b R : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | Body.energy c k ∈ Icc (a*R) (b*R) ∧
    Body.bandSum c k (Ici (R ^ (-2/3:ℝ))) < R ^ (1/3:ℝ)}

private theorem measurable_quiet (c : Constants) (a b R : ℝ) (n : ℕ) :
    MeasurableSet (quiet c a b R n) := by
  have he : Measurable (fun k : Shell n => Body.energy c k) :=
    Finset.measurable_sum _ (fun i _ => measurable_frequency_at c i)
  exact (he measurableSet_Icc).inter (measurable_bandSum c
    (I := Ici (R ^ (-2/3:ℝ))) measurableSet_Ici measurableSet_Iio)

private theorem quiet_perm (c : Constants) (a b R : ℝ)
    (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ π ∈ quiet c a b R n ↔ k ∈ quiet c a b R n := by
  have he : Body.energy c (k ∘ π) = Body.energy c k :=
    Equiv.sum_comp π fun i => frequency c (k i)
  have hp (I : Set ℝ) : Body.bandSum c (k ∘ π) I = Body.bandSum c k I :=
    Equiv.sum_comp π fun i => if frequency c (k i) ∈ I then frequency c (k i) else 0
  simp only [quiet, mem_ofPred_eq, he, hp]

def keep (x : Realized c) (a b R : ℝ) : Op x.H :=
  shellSetProjection x (quiet c a b R) (measurable_quiet c a b R) (quiet_perm c a b R)

def activePart (x : Realized c) (a b R : ℝ) : Op x.H := 1 - keep x a b R

theorem keep_project (x : Realized c) (a b R : ℝ) :
    IsSelfAdjoint (keep x a b R) ∧ keep x a b R * keep x a b R = keep x a b R :=
  shellSetProjection_projection x _ _ _

theorem keep_wave (x : Realized c) (a b R : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (keep x a b R v) k =
      if k ∈ quiet c a b R n then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ _ _ n v

theorem activePart_project (x : Realized c) (a b R : ℝ) :
    (activePart x a b R).adjoint * activePart x a b R = activePart x a b R := by
  obtain ⟨hs, hp⟩ := keep_project x a b R
  rw [activePart, map_sub, adjoint_one, hs.adjoint_eq, sub_mul, one_mul, mul_sub, mul_one,
    hp, sub_self, sub_zero]

theorem keep_support (x : Realized c) (a b R : ℝ) (v : x.H.E) :
    Canonical.BodyPlacement.Supported x (keep x a b R v)
      (fun n k _ => k ∈ quiet c a b R n) := by
  intro n
  filter_upwards [keep_wave x a b R n v] with k hk σ hσ
  exact of_not_not fun hn => hσ (by rw [hk, ite_eq_right hn]; rfl)

theorem leg (hR : 1 ≤ R) (hk : k ∈ quiet c a b R n) (i : Fin n) :
    frequency c (k i) < R ^ (1/2:ℝ) := by
  by_contra! hi
  have hmem : frequency c (k i) ∈ Ici (R ^ (-2/3:ℝ)) :=
    (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (-2/3:ℝ) ≤ 1/2)).trans hi
  refine hk.2.not_ge ((Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1/3:ℝ) ≤ 1/2)).trans (hi.trans ?_))
  rw [bandSum_eq_sum_legs]
  exact Finset.single_le_sum (f := fun j => frequency c (k j))
    (fun j _ => frequency_nonneg c _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)

/-- Uniform comparison of two powers, with the smaller evaluated at
the observation radius and the larger at the actual shell energy. -/
theorem eventually_power {u v : ℝ} (huv : u < v) (hv : 0 ≤ v) (ha : 0 < a) {C : ℝ}
    (hC : 0 < C) : ∀ᶠ R : ℝ in atTop, ∀ D : ℝ, a*R ≤ D → R ^ u ≤ C * D ^ v := by
  have h : 0 < C * a ^ v := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr huv)).eventually_ge_atTop (1 / (C * a ^ v))]
    with R hR hb D hD
  have ht := (div_le_iff₀' h).mp hb
  calc
    _ ≤ (C * a ^ v * R ^ (v-u)) * R ^ u :=
      le_mul_of_one_le_left (by positivity) ht
    _ = C * (a*R) ^ v := by
      rw [mul_assoc, ← Real.rpow_add hR, sub_add_cancel, Real.mul_rpow ha.le hR.le, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD hv) hC.le

theorem eventually_small (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ b : ℝ, ∀ {c : Constants} {n : ℕ} {k : Shell n},
      k ∈ quiet c a b R n → 6 < n ∧
        ∀ i, frequency c (k i) < 1/20 * Body.energy c k ∧
          frequency c (k i) < Body.energy c k ^ (11/20:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_power (by norm_num : (1/2:ℝ) < 1) zero_le_one ha (by norm_num : (0:ℝ) < 1/20),
    eventually_power (by norm_num : (1/2:ℝ) < 11/20) (by norm_num) ha zero_lt_one]
    with R hR hfrac hpow b c n k hk
  have h₁ := hfrac _ hk.1.1
  have h₂ := hpow _ hk.1.1
  rw [Real.rpow_one] at h₁
  rw [one_mul] at h₂
  refine ⟨?_, fun i => ⟨(leg hR hk i).trans_le h₁, (leg hR hk i).trans_le h₂⟩⟩
  by_contra! h
  have hn : (n:ℝ) ≤ 6 := by exact_mod_cast h
  have hp := zero_lt_one.trans_le hR
  have he : Body.energy c k ≤ (n:ℝ) * R ^ (1/2:ℝ) := by
    unfold Body.energy
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ => (leg hR hk i).le
  have hD : 0 < Body.energy c k := (mul_pos ha hp).trans_le hk.1.1
  linarith only [he.trans (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp.le _)), h₁, hD]

theorem eventually_vacancies (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ b : ℝ, ∀ {c : Constants} (x : Realized c) (v : x.H.E),
      NoScalarVacancyWaves x (keep x a b R v) ∧
      ∀ Q : Op x.H, IsSelfAdjoint Q → (∀ w, HardFraction x (1/20) (Q w)) →
        Q (keep x a b R v) = 0 := by
  filter_upwards [eventually_small ha] with R hR b c x v
  have h := keep_support x a b R v
  constructor
  · intro n hn
    filter_upwards [h n] with k hk
    apply not_ne_iff.mp
    intro hne
    have hn' := (hR b (hk _ hne)).1
    omega
  · intro Q hQ hhard
    apply apply_eq_zero_of_inner hQ
    intro w
    apply Fields.inner_eq_zero_of_wave_disjoint
    intro n
    filter_upwards [h n, hhard w n] with k hk hw σ hσ
    obtain ⟨i, hi⟩ := hw σ hσ
    exact not_ne_iff.mp fun hv => ((hR b (hk _ hv)).2 i).1.not_ge hi

end QG.Scalar.Integration.RegisteredQuiet
