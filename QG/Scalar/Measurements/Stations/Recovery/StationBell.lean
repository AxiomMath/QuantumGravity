import QG.ScalarModel.BlackHoles.Access
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.BlackHoles.Records.Memory.Schmidt
import QG.Witness.Processing

/-! Two idle labels compare the environment columns of any two unit inputs. -/

noncomputable section
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open private outer_idleAxis from QG.Scalar.BlackHoles.Records.Memory.ChoiEntries
open private idle_sum_axes from QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
open private schmidt_left_outer from QG.Scalar.BlackHoles.Records.Memory.Schmidt

set_option autoImplicit false

private theorem split_slice_entry {H M W : Hilbert} (B : Split H M W)
    (V : Iso H W) (x y : H.E) :
    ⟪V x, B.left.pull (outer x y) (V y)⟫_ℂ =
      ⟪schmidtSlice B (V x) x, schmidtSlice B (V y) y⟫_ℂ := by
  rw [schmidt_left_outer, ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.adjoint_inner_left (pairWith (swapLegs B) x) _ _).symm

private theorem idle_rankOne_expansion {H : Hilbert} {ι : Type} [Fintype ι]
    (v : Idle H ι) :
    outer (H := joint H ι) (K := joint H ι) v v =
      ∑ i, ∑ j, unitBlock i j (outer (v i) (v j)) := by
  apply ContinuousLinearMap.ext
  intro w
  calc
    _ = ∑ i, ∑ j, ⟪idleAxis H j (v j), w⟫_ℂ • idleAxis H i (v i) := by
      change ⟪v,w⟫_ℂ • v = _
      conv_lhs => rw [← idle_sum_axes v]
      simp only [sum_inner, Finset.sum_smul, Finset.smul_sum]
    _ = _ := by
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun T : Op (joint H ι) => T w) (outer_idleAxis i j (v i) (v j))

private theorem pure_block {H : Hilbert} {ι : Type} [Countable ι]
    (v : Idle H ι) (hv : ‖v‖ = 1) (i j : ι) (P : Op H) :
    block (Density.pure v hv) i j P = ⟪v i, P (v j)⟫_ℂ := by
  exact (readBlock (H := H) (Density.pure v hv) i j P).symm.trans
    ((pureRead (H := joint H ι) v hv (unitBlock i j P)).trans (unitBlockEntry (K := H) i j P v v))

private theorem bell_slice_mass {H M W : Hilbert} (B : Split H M W) (V : Iso H W)
    {ι : Type} [Fintype ι] (v : Idle H ι) (hv : ‖v‖ = 1)
    (T : Channel H H) (hT : ∀ A, T.pull A = (process B.left V).pull A)
    (σ : State (joint H ι)) (hσ : Applies T (Density.pure v hv) σ) :
    σ.read (outer (H := joint H ι) (K := joint H ι) v v) =
      (‖∑ i, schmidtSlice B (V (v i)) (v i)‖ ^ 2 : ℝ) := by
  rw [idle_rankOne_expansion]
  let z (i : ι) := schmidtSlice B (V (v i)) (v i)
  calc
    _ = ∑ i, ∑ j, ⟪z i, z j⟫_ℂ := by
      change readFunctional (H := joint H ι) σ _ = _
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hr := readBlock (H := H) σ i j (outer (v i) (v j))
      change σ.read (unitBlock i j (outer (v i) (v j))) = _ at hr
      change σ.read (unitBlock i j (outer (v i) (v j))) = _
      rw [hr, hσ i j, pure_block, hT]
      change ⟪v i, sandwich V.toContinuousLinearMap (B.left.pull (outer (v i) (v j))) (v j)⟫_ℂ = _
      rw [sandwichEntry, LinearIsometry.coe_toContinuousLinearMap, split_slice_entry B V]
    _ = ⟪∑ i, z i, ∑ j, z j⟫_ℂ := by
      simp only [sum_inner, inner_sum]
      exact Finset.sum_comm
    _ = _ := by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]

private theorem slice_scale {H M W : Hilbert} (B : Split H M W) (V : Iso H W)
    (x : H.E) (c : ℂ) :
    schmidtSlice B (V (c • x)) (c • x) = (conj c * c) • schmidtSlice B (V x) x := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_smul_right]
  unfold schmidtSlice
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, map_smul]
  change ⟪B.pair (c • x) y, c • V x⟫_ℂ = _
  have hp : B.pair (c • x) y = c • B.pair x y := map_smul (pairWith B y) _ _
  rw [hp, inner_smul_left, inner_smul_right, mul_assoc]
  rfl

/-- A two-label Bell test bounds the norm of the average of the two
environment slices, for every pair of unit message vectors. -/
theorem station_bell_two_slices {H M W : Hilbert} (B : Split H M W) (V : Iso H W)
    {ε : ℝ} (h : BellError (process B.left V).pull ε)
    (x u : H.E) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    1 - ε ≤ ‖((1 / 2 : ℂ) •
      (schmidtSlice B (V x) x + schmidtSlice B (V u) u))‖ ^ 2 := by
  let c : ℂ := (Real.sqrt (1 / 2) : ℝ)
  have hc : conj c * c = (1 / 2 : ℂ) := by
    rw [show conj c = c from Complex.conj_ofReal _, ← pow_two]
    change ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    push_cast
    rfl
  have hcn : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    change ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  let f : Fin 2 → H.E := ![x, u]
  let v : Idle H (Fin 2) := ⟨fun i => c • f i, Memℓp.all _⟩
  have hv : ‖v‖ = 1 := by
    have hs := (idleSquare v).tsum_eq
    rw [tsum_fintype, Fin.sum_univ_two] at hs
    change ‖c • x‖ ^ 2 + ‖c • u‖ ^ 2 = ‖v‖ ^ 2 at hs
    simp only [norm_smul, hx, hu, mul_one, hcn] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  obtain ⟨T, hT, σ, hσ, he⟩ := h.2 (Fin 2) v hv
  have hm := congrArg Complex.re (bell_slice_mass B V v hv T (fun A => (hT A).symm) σ hσ)
  change (σ.read (InnerProductSpace.rankOne ℂ v v)).re = _ at hm
  rw [Complex.ofReal_re, Fin.sum_univ_two] at hm
  change _ = ‖schmidtSlice B (V (c • x)) (c • x) + schmidtSlice B (V (c • u)) (c • u)‖ ^ 2 at hm
  rw [slice_scale, slice_scale, hc, ← smul_add] at hm
  linarith only [he, hm]


/-- Insert the same unit environment on the right of each message vector. -/
def station_environmentColumn {H M W : Hilbert} (B : Split H M W) (w : M.E)
    (hw : ‖w‖ = 1) : Iso H W where
  toLinearMap := (pairWith B w).toLinearMap
  norm_map' x := by
    change ‖B.pair x w‖ = ‖x‖
    rw [pairNorm, hw, mul_one]

/-- The two-label test yields a common isometric comparison before any
environment is discarded. -/
theorem station_bell_environmentColumn {H M W : Hilbert} (B : Split H M W) (V : Iso H W)
    (u : H.E) (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1 / 4)
    (h : BellError (process B.left V).pull ε) :
    ∃ (w : M.E) (hw : ‖w‖ = 1),
      ‖V.toContinuousLinearMap - (station_environmentColumn B w hw).toContinuousLinearMap‖ ≤
        4 * Real.sqrt ε := by
  let z (x : H.E) := schmidtSlice B (V x) x
  have hz (x : H.E) (hx : ‖x‖ = 1) : ‖z x‖ ≤ 1 := by
    let L := pairWith (swapLegs B) x
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      change ‖B.pair x y‖ ≤ 1 * ‖y‖
      rw [pairNorm, hx]
    change ‖L.adjoint (V x)‖ ≤ 1
    refine (L.adjoint.le_opNorm (V x)).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, V.norm_map, hx, mul_one]
    exact hL
  have hsq (x : H.E) (hx : ‖x‖ = 1) : ‖z x‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hz x hx) 2
  have hCross (x : H.E) (hx : ‖x‖ = 1) : 1 - 2 * ε ≤ (⟪z x,z u⟫_ℂ).re := by
    have hm := station_bell_two_slices B V h x u hx hu
    change 1 - ε ≤ ‖(1 / 2 : ℂ) • (z x + z u)‖ ^ 2 at hm
    rw [norm_smul, mul_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num [norm_div],
      norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex] at hm
    linarith only [hm, hsq x hx, hsq u hu]
  have hraw (x : H.E) (hx : ‖x‖ = 1) : ‖V x - B.pair x (z u)‖ ≤ 2 * Real.sqrt ε := by
    have he : ⟪V x, B.pair x (z u)⟫_ℂ = ⟪z x,z u⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (pairWith (swapLegs B) x) (z u) (V x)).symm
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, he, V.norm_map, pairNorm, hx, one_mul,
      mul_pow, Real.sq_sqrt hε]
    linarith only [hCross x hx, hsq u hu]
  have hnonzero : z u ≠ 0 := by
    intro hzero
    have hh := hCross u hu
    rw [hzero, inner_zero_left, Complex.zero_re] at hh
    linarith
  let w := NormedSpace.normalize (z u)
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hnonzero
  have hnorm : ‖w - z u‖ ≤ 2 * Real.sqrt ε := by
    have huDiff := norm_sub_norm_le (V u) (B.pair u (z u))
    rw [V.norm_map, pairNorm, hu, one_mul] at huDiff
    have he : w - z u = (1 - ‖z u‖) • w := by
      rw [sub_smul, one_smul, NormedSpace.norm_smul_normalize (z u)]
    rw [he, norm_smul, hw, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr (hz u hu))]
    exact huDiff.trans (hraw u hu)
  refine ⟨w, hw, ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_⟩
  intro x hx
  change ‖V x - B.pair x w‖ ≤ _
  have hp : B.pair x (z u - w) = B.pair x (z u) - B.pair x w :=
    map_sub (pairWith (swapLegs B) x) (z u) w
  calc
    _ = ‖(V x - B.pair x (z u)) + (B.pair x (z u) - B.pair x w)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖V x - B.pair x (z u)‖ + ‖B.pair x (z u) - B.pair x w‖ := norm_add_le _ _
    _ ≤ 4 * Real.sqrt ε := by
      rw [← hp, pairNorm, hx, one_mul, norm_sub_rev (z u) w]
      linarith only [hraw x hx, hnorm]

end QG.Scalar.Measurements.Stations
