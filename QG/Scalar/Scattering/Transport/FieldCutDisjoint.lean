import QG.Scalar.Scattering.Transport.FieldCutBose
import QG.Scalar.Fields.Occupation.FockSector
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Assembling scalar tests for a physical sum with disjoint spin-wave supports. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Scattering

set_option autoImplicit false

variable {ι : Type*} [Countable ι] {c : Constants} {g k : ℕ} {x : Realized c}

private theorem fieldCut_disjoint_wave (s : Spins k) (D : ι → Set (Shell k))
    (hdisj : Pairwise fun i l => Disjoint (D i) (D l)) {u : ι → x.H.E} {v : x.H.E}
    (hsum : HasSum u v) (hsupp : ∀ i, ∀ᵐ q ∂volume, q ∉ D i → x.F.wave k (u i) q s = 0) :
    ∀ᵐ q ∂volume,
      ((∀ i, q ∉ D i) → x.F.wave k v q s = 0) ∧
      (∀ i, q ∈ D i → x.F.wave k v q s = x.F.wave k (u i) q s) := by
  classical
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let T := Fields.spinCoord S k s
  have hLp : Tendsto (fun I : Finset ι => ∑ i ∈ I, T (u i)) atTop (𝓝 (T v)) :=
    T.hasSum hsum
  obtain ⟨I, hI, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae'
  have hfin : ∀ᵐ q ∂volume, ∀ n, (∑ i ∈ I n, T (u i) : Fields.SpinWave k) q =
      ∑ i ∈ I n, x.F.wave k (u i) q s := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_fun_finsetSum (I n) (fun i => T (u i)),
      ae_all_iff.mpr (fun i => Fields.spinCoord_ae S (u i) s)] with q hsumq huq
    refine hsumq.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact huq i
  filter_upwards [hlim, hfin, Fields.spinCoord_ae S v s, ae_all_iff.mpr hsupp]
    with q hlimq hfinq hvq hsq
  have hlim' : Tendsto (fun n => ∑ i ∈ I n, x.F.wave k (u i) q s) atTop
      (𝓝 (x.F.wave k v q s)) := by
    change T v q = x.F.wave k v q s at hvq
    rw [← hvq]
    exact hlimq.congr hfinq
  constructor
  · intro hnone
    have hz (n : ℕ) : (∑ i ∈ I n, x.F.wave k (u i) q s) = 0 :=
      Finset.sum_eq_zero fun i _ => hsq i (hnone i)
    exact tendsto_nhds_unique (hlim'.congr hz) tendsto_const_nhds
  · intro i hi
    have he : ∀ᶠ n in atTop, (∑ l ∈ I n, x.F.wave k (u l) q s) =
        x.F.wave k (u i) q s := by
      filter_upwards [hI.eventually (eventually_ge_atTop ({i} : Finset ι))] with n hn
      have hmem : i ∈ I n := hn (Finset.mem_singleton_self i)
      exact Finset.sum_eq_single_of_mem i hmem fun l _ hli =>
        hsq l (Set.disjoint_left.mp (hdisj hli.symm) hi)
    exact tendsto_nhds_unique (hlim'.congr' he) tendsto_const_nhds

/-- Countably many scalar tests on pairwise disjoint momentum supports
assemble into a test for their uniformly norm-bounded physical sum. -/
theorem FieldCutTest.of_disjoint (s : Spins k) (D : ι → Set (Shell k))
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise fun i l => Disjoint (D i) (D l))
    {u : ι → ℕ → x.H.E} {v : ℕ → x.H.E} (hsum : ∀ j, HasSum (fun i => u i j) (v j))
    (hbound : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C)
    (hsupp : ∀ i j, ∀ᵐ q ∂volume, q ∉ D i → x.F.wave k (u i j) q s = 0)
    (htest : ∀ i, FieldCutTest c g (fun j q => x.F.wave k (u i j) q s)) :
    FieldCutTest c g (fun j q => x.F.wave k (v j) q s) := by
  have hwave (j : ℕ) := fieldCut_disjoint_wave s D hdisj (hsum j) (fun i => hsupp i j)
  refine FieldCutTest.of_cover D hD (fun j => (x.F.valid k (v j)).1 s)
    (fieldCut_bound hbound s) ?_ ?_
  · intro j
    filter_upwards [hwave j] with q hq hnz
    by_contra! hnone
    exact hnz (hq.1 hnone)
  · intro i
    refine (htest i).congr fun j => ?_
    filter_upwards [hwave j, hsupp i j] with q hq hs
    by_cases hi : q ∈ D i
    · rw [indicator_of_mem hi, hq.2 i hi]
    · rw [indicator_of_notMem hi, hs hi]

end QG.Scalar.Scattering
