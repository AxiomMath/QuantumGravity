import QG.Scalar.Scattering.Clustering.ClusterTangent
import Mathlib.RingTheory.PowerSeries.Basic

/-! Formal generating series of the tested occupation coefficients. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- The outer degree labels the input family and the inner degree labels
the occupation of the test vector. -/
def clusterSeries (S : Sectors H) (t : H.E) (V : ℕ → H.E) : PowerSeries (PowerSeries ℂ) :=
  PowerSeries.mk fun a => PowerSeries.mk fun b => ⟪orderedCount S b t, V a⟫_ℂ

@[simp]
theorem clusterSeries_coeff (S : Sectors H) (t : H.E) (V : ℕ → H.E) (a b : ℕ) :
    PowerSeries.coeff b (PowerSeries.coeff a (clusterSeries S t V)) =
      ⟪orderedCount S b t, V a⟫_ℂ := by
  simp only [clusterSeries, PowerSeries.coeff_mk]

private def clusterSeries_occupation (S : Sectors H) (t u : H.E) : PowerSeries ℂ :=
  PowerSeries.mk fun b => ⟪orderedCount S b t, u⟫_ℂ

private theorem clusterSeries_occupation_mul (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : x.H.E) (ht : ∀ r s, orderedSplit S r s t =
      orderedPure (orderedCount S r t) (orderedCount S s t))
    {u v w : x.H.E} (hw : Multiplies x.F u v w) :
    clusterSeries_occupation S t w =
      clusterSeries_occupation S t u * clusterSeries_occupation S t v := by
  rw [hF] at hw
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [clusterSeries_occupation, PowerSeries.coeff_mk]
  rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint,
    (multiplies_iff_orderedCount S c.hbar u v w).mp hw n, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ht, orderedPure_inner]

private theorem clusterSeries_occupation_vac (S : Sectors H) (t : H.E)
    (ht₀ : ⟪orderedCount S 0 t, S.vac⟫_ℂ = 1) :
    clusterSeries_occupation S t S.vac = 1 := by
  apply PowerSeries.ext
  intro n
  rw [clusterSeries_occupation, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · rwa [ite_eq_left hn, hn]
  · rw [ite_eq_right hn, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint,
      orderedLow_vac S n (Nat.pos_of_ne_zero hn), inner_zero_right]

private theorem clusterSeries_occupation_prod (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (t : x.H.E)
    (ht : ∀ r s, orderedSplit S r s t =
      orderedPure (orderedCount S r t) (orderedCount S s t))
    (ht₀ : ⟪orderedCount S 0 t, S.vac⟫_ℂ = 1)
    {k : ℕ} (u : Fin k → x.H.E) (hu : ∀ i, CountEntire S (u i)) :
    clusterSeries_occupation S t (clusterProduct x u) = ∏ i, clusterSeries_occupation S t (u i) := by
  induction k with
  | zero =>
    have hw := clusterProduct_spec S hF ho hu
    rw [List.ofFn_zero] at hw
    change clusterProduct x u = x.o at hw
    rw [hw, ho, clusterSeries_occupation_vac S t ht₀, Fin.prod_univ_zero]
  | succ k ih =>
    have hw := clusterProduct_spec S hF ho hu
    rw [List.ofFn_succ] at hw
    obtain ⟨v, hv, hmul⟩ := hw
    let uTail (i : Fin k) := u i.succ
    have huTail (i : Fin k) : CountEntire S (uTail i) := hu i.succ
    have he : v = clusterProduct x uTail :=
      bosonProduct_unique S hF hv (clusterProduct_spec S hF ho huTail)
    rw [clusterSeries_occupation_mul S hF t ht hmul, he, ih uTail huTail, Fin.prod_univ_succ]

private theorem clusterSeries_coeff_prod_univ {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (f : ι → PowerSeries R) (N : ℕ) :
    PowerSeries.coeff N (∏ i, f i) =
      ∑ a ∈ Finset.piAntidiag Finset.univ N, ∏ i, PowerSeries.coeff (a i) (f i) := by
  let e : (ι →₀ ℕ) ≃ (ι → ℕ) := Finsupp.equivFunOnFinite
  have he : (Finset.finsuppAntidiag (Finset.univ : Finset ι) N).map e.toEmbedding =
      Finset.piAntidiag Finset.univ N := by
    ext a
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_finsuppAntidiag, Finset.mem_piAntidiag, Finset.subset_univ,
      Finset.mem_univ, implies_true, and_true, e, Finsupp.coe_equivFunOnFinite_symm]
  rw [PowerSeries.coeff_prod, ← he, Finset.sum_map]
  rfl

/-- For a splitting-compatible normalized test, the series of the finite
Fock product is the product of the formal series of its factors. -/
theorem clusterSeries_prod (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    (t : x.H.E) (ht : ∀ r s, orderedSplit S r s t =
      orderedPure (orderedCount S r t) (orderedCount S s t))
    (ht₀ : ⟪orderedCount S 0 t, S.vac⟫_ℂ = 1)
    {k : ℕ} (V : Fin k → ℕ → x.H.E) (hV : ∀ i a, CountEntire S (V i a)) :
    clusterSeries S t (fun N => ∑ a ∈ Finset.piAntidiag Finset.univ N,
      clusterProduct x (fun i => V i (a i))) = ∏ i, clusterSeries S t (V i) := by
  apply PowerSeries.ext
  intro N
  rw [clusterSeries_coeff_prod_univ]
  simp only [clusterSeries, PowerSeries.coeff_mk]
  apply PowerSeries.ext
  intro b
  rw [PowerSeries.coeff_mk, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := congrArg (PowerSeries.coeff (R := ℂ) b)
    (clusterSeries_occupation_prod S hF ho t ht ht₀ (fun i => V i (a i)) (fun i => hV i (a i)))
  simpa only [clusterSeries_occupation, PowerSeries.coeff_mk] using he

end QG.Scalar.Scattering
