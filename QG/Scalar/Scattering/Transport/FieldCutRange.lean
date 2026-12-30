import QG.Scalar.Scattering.Transport.FieldCutTest
import QG.Scalar.Scattering.Clustering.FieldSplitPair
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Scalar tests of the energy-cut displacement imply strong placement escape. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private split_inner_sum from QG.Scalar.Scattering.Clustering.FieldSplitPair
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {g k : ℕ}

theorem FieldCutTest.zero : FieldCutTest c g (0 : ℕ → Shell k → ℂ) where
  square _ := MemLp.zero
  pair _ _ _ _ _ _ := by
    simpa only [Pi.zero_apply, map_zero, zero_mul, integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

theorem FieldCutTest.add {v w : ℕ → Shell k → ℂ}
    (hv : FieldCutTest c g v) (hw : FieldCutTest c g w) : FieldCutTest c g (v + w) where
  square j := (hv.square j).add (hw.square j)
  pair u hu huLp t ht s := by
    have hp := (hv.pair u hu huLp t ht s).add (hw.pair u hu huLp t ht s)
    rw [add_zero] at hp
    refine hp.congr fun j => ?_
    have hvI : Integrable (fun q => conj (v j q) * u (t j) q s) :=
      (hv.square j).star.integrable_mul (huLp (t j) s)
    have hwI : Integrable (fun q => conj (w j q) * u (t j) q s) :=
      (hw.square j).star.integrable_mul (huLp (t j) s)
    simpa only [Pi.add_apply, map_add, add_mul] using (integral_add hvI hwI).symm

theorem FieldCutTest.sum {ι : Type*} (I : Finset ι) {v : ι → ℕ → Shell k → ℂ}
    (hv : ∀ i ∈ I, FieldCutTest c g (v i)) : FieldCutTest c g (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (FieldCutTest.zero (c := c) (g := g) (k := k))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self i I)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

theorem FieldCutTest.congr {v w : ℕ → Shell k → ℂ}
    (hv : FieldCutTest c g v) (he : ∀ j, v j =ᵐ[volume] w j) : FieldCutTest c g w where
  square j := (memLp_congr_ae (he j)).mp (hv.square j)
  pair u hu huLp t ht s :=
    (hv.pair u hu huLp t ht s).congr fun j =>
      integral_congr_ae ((he j).mono fun q hq => by rw [hq])

variable {x : Realized c}

private theorem unitary_displacement_sq (U : Unitary x.H x.H) (v : x.H.E) :
    ‖U v - v‖ ^ 2 = -2 * (⟪U v - v, v⟫_ℂ).re := by
  have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, RCLike.re_to_complex,
    inner_sub_left, Complex.sub_re, hv]
  ring

/-- Scalar tests of the projected displacement yield escape in full Fock norm
for each signed end, even when the unprojected displacement changes occupation. -/
theorem FieldCutEscape.of_range {U : Unitary x.H x.H}
    (h : ∀ n ≥ 2, ∀ L > (0 : ℝ), ∀ w : ℕ → x.H.E,
      (∀ j, finiteCount x (2*n) (w j)) →
      (∀ j, x.F.energy.P (Iic L) (w j) = w j) →
      (∃ C : ℝ, ∀ j, ‖w j‖ ≤ C) →
      ∀ k ≤ 2*n, ∀ s : Spins k,
        FieldCutTest c n (fun j q => x.F.wave k (x.F.energy.P (Iic L) (U (w j) - w j)) q s)) :
    FieldCutEscape x U := by
  apply FieldCutEscape.of_energy
  intro n hn v hv hp L hL henergy hnorm out
  let : (times out).IsCountablyGenerated := by cases out <;> dsimp [times] <;> infer_instance
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  let w (j : ℕ) := v (t j)
  let P := x.F.energy.P (Iic L)
  let z (j : ℕ) := P (U (w j) - w j)
  have hcoord := h n hn L hL w (fun j => hv (t j)) (fun j => henergy (t j))
    (hnorm.imp fun _ hC j => hC (t j))
  have ht' := ht.mono_right (times_le_cocompact out)
  have hsector (k : ℕ) (hk : k ≤ 2*n) :
      Tendsto (fun j => sectorInner (x.F.wave k (z j)) (x.F.wave k (w j))) atTop (𝓝 0) := by
    have hspin (s : Spins k) :=
      (hcoord k hk s).pair (fun t => x.F.wave k (v t)) (hp k)
        (fun t s => (x.F.valid k (v t)).1 s) t ht' s
    have hs := tendsto_finsetSum Finset.univ fun s _ => hspin s
    rw [Finset.sum_const_zero] at hs
    refine hs.congr fun j => ?_
    symm
    exact integral_finsetSum Finset.univ (fun s _ =>
      ((x.F.valid k (z j)).1 s).star.integrable_mul ((x.F.valid k (w j)).1 s))
  have hpair : Tendsto (fun j => ⟪U (w j) - w j, w j⟫_ℂ) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.range (2*n+1)) fun k hk =>
      hsector k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Finset.sum_const_zero] at hs
    refine hs.congr fun j => ?_
    have hwaves (k : ℕ) (hk : 2*n < k) := (finiteCount_iff (2*n) (w j)).mp (hv (t j)) k hk
    rw [← split_inner_sum (z j) (w j) hwaves]
    have hP (u y : x.H.E) : ⟪P u, y⟫_ℂ = ⟪u, P y⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (x.F.energy.symm (Iic L) measurableSet_Iic) u y
    change ⟪P (U (w j) - w j), w j⟫_ℂ = _
    rw [hP, show P (w j) = w j from henergy (t j)]
  have hRe : Tendsto (fun j => (⟪U (w j) - w j, w j⟫_ℂ).re) atTop (𝓝 0) := by
    exact (Complex.continuous_re.tendsto (0 : ℂ)).comp hpair
  have hsq := (tendsto_const_nhds (x := (-2 : ℝ))).mul hRe
  rw [mul_zero] at hsq
  have hsq' := hsq.congr fun j => (unitary_displacement_sq U (w j)).symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun j => ‖U (w j) - w j‖) atTop (𝓝 0)
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq'
  change Tendsto (fun j => Real.sqrt (‖U (w j) - w j‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs

end QG.Scalar.Scattering
