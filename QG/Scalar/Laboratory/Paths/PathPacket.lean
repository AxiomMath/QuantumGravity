import QG.Scalar.Laboratory.Resets.PathReset
import QG.Scalar.Laboratory.Paths.PathMemoryComplete
import QG.Approximation.Symbols.Separable
import QG.Oscillator.StrongWeyl
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Four ordinary Schrödinger slots with the exact fresh reset packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator

private def pathSlotIndex : Fin 4 ≃ Paths.Slot :=
  (Fintype.equivFin Paths.Slot).symm

private def pathCoordinates (a : Paths.Slot → ℝ) : Coord 4 :=
  WithLp.toLp 2 (a ∘ pathSlotIndex)

abbrev pathMemory : Hilbert where
  E := Osc 4
  separable := Approximation.osc_separable 4

/-- The midpoint-phase displacement on the canonical four-slot memory. -/
def pathMemoryWeyl (a b : Paths.Slot → ℝ) : Unitary pathMemory pathMemory :=
  weylCoord 1 (pathCoordinates b) (pathCoordinates a)

theorem pathMemoryWeyl_regular (v : pathMemory.E) :
    Continuous (fun ab : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) => pathMemoryWeyl ab.1 ab.2 v) := by
  have h : Continuous pathCoordinates :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => continuous_apply (pathSlotIndex i))
  let args (ab : (Paths.Slot → ℝ) × (Paths.Slot → ℝ)) : (Coord 4 × Coord 4) × Osc 4 :=
    ((pathCoordinates ab.2, pathCoordinates ab.1), v)
  have hq : Continuous (fun ab : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) =>
      pathCoordinates ab.2) := h.comp continuous_snd
  have hp : Continuous (fun ab : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) =>
      pathCoordinates ab.1) := h.comp continuous_fst
  have hargs : Continuous args := (hq.prodMk hp).prodMk continuous_const
  let action (z : (Coord 4 × Coord 4) × Osc 4) : Osc 4 :=
    weylCoord 1 z.1.1 z.1.2 z.2
  have haction : Continuous action := continuous_weylCoord (n := 4) 1
  change Continuous (action ∘ args)
  exact haction.comp hargs

theorem pathMemoryWeyl_zero :
    pathMemoryWeyl 0 0 = LinearIsometryEquiv.refl ℂ pathMemory.E := by
  apply LinearIsometryEquiv.ext
  intro v
  change weylCoord 1 (pathCoordinates 0) (pathCoordinates 0) v = v
  have hc : pathCoordinates 0 = 0 := by ext i; rfl
  rw [hc, weylCoord_zero]

private theorem pathCoordinates_add (a b : Paths.Slot → ℝ) :
    pathCoordinates (a+b) = pathCoordinates a + pathCoordinates b := by
  ext i
  rfl

private theorem pathCoordinates_inner (a b : Paths.Slot → ℝ) :
    ⟪pathCoordinates a, pathCoordinates b⟫_ℝ = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  change (∑ i : Fin 4, a (pathSlotIndex i) * b (pathSlotIndex i)) = _
  exact pathSlotIndex.sum_comp (fun i => a i * b i)

theorem pathMemoryWeyl_mul (a b u v : Paths.Slot → ℝ) :
    unitaryOp (pathMemoryWeyl a b) * unitaryOp (pathMemoryWeyl u v) =
      cis ((∑ i, (a i * v i - b i * u i)) / 2) • unitaryOp (pathMemoryWeyl (a+u) (b+v)) := by
  apply ContinuousLinearMap.ext
  intro w
  change weylCoord 1 (pathCoordinates b) (pathCoordinates a)
      (weylCoord 1 (pathCoordinates v) (pathCoordinates u) w) = _
  rw [weylCoord_mul one_pos, pathCoordinates_inner, pathCoordinates_inner, ← pathCoordinates_add,
    ← pathCoordinates_add]
  change phase 1 ((∑ i, b i * u i) - ∑ i, a i * v i) • pathMemoryWeyl (a+u) (b+v) w = _
  congr 1
  unfold phase cis
  congr 1
  rw [Finset.sum_sub_distrib]
  push_cast
  ring

variable {c : Constants} {l : Layout} {r : ℝ}

private def pathPacketProfile (R : Reset l r c) (y : Coord 4) : ℂ :=
  ∏ i : Fin 4, (R.packet (pathSlotIndex i) (y i) : ℂ)

private theorem pathPacketProfile_memLp (R : Reset l r c) :
    MemLp (pathPacketProfile R) 2 volume := by
  have hc : Continuous (pathPacketProfile R) := by
    apply continuous_finsetProd
    intro i _
    exact Complex.continuous_ofReal.comp (((R.fresh (pathSlotIndex i)).1 1).continuous.comp
      (EuclideanSpace.proj i).continuous)
  let K : Set (Coord 4) := WithLp.toLp 2 '' (univ.pi fun _ : Fin 4 => Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ_pi (fun _ => isCompact_Icc)).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
  have hs : HasCompactSupport (pathPacketProfile R) := HasCompactSupport.intro hK fun y hy => by
    have h : ¬∀ i : Fin 4, y i ∈ Icc (-1 : ℝ) 1 := by
      intro hi
      apply hy
      refine ⟨WithLp.ofLp y, ?_, rfl⟩
      exact mem_univ_pi.mpr hi
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have ht : y i ∉ tsupport (R.packet (pathSlotIndex i)) :=
      fun ht => hi (Ioo_subset_Icc_self ((R.fresh (pathSlotIndex i)).2.1 ht))
    simpa using congrArg Complex.ofReal (image_eq_zero_of_notMem_tsupport ht)
  exact hc.memLp_of_hasCompactSupport hs

def pathPacketVector (R : Reset l r c) : pathMemory.E :=
  (pathPacketProfile_memLp R).toLp _

/-- The normalized compact packet's coefficient on the actual midpoint
Weyl unitary is the product used by the frozen reset formula. -/
theorem pathPacketVector_coefficient (R : Reset l r c) (a b : Paths.Slot → ℝ) :
    ⟪pathPacketVector R, pathMemoryWeyl a b (pathPacketVector R)⟫_ℂ = resetValue R a b := by
  let V : Osc 4 := pathPacketVector R
  let q := pathCoordinates b
  let p := pathCoordinates a
  have hV : ∀ᵐ y ∂volume, V y = pathPacketProfile R y := (pathPacketProfile_memLp R).coeFn_toLp
  have hshift : ∀ᵐ y ∂volume, V (y-q) = pathPacketProfile R (y-q) :=
    Filter.EventuallyEq.comp_tendsto hV (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
  let factor (i : Fin 4) (y : ℝ) := (R.packet (pathSlotIndex i) y : ℂ) *
    cis (a (pathSlotIndex i) * (y - b (pathSlotIndex i) / 2)) *
      (R.packet (pathSlotIndex i) (y - b (pathSlotIndex i)) : ℂ)
  change ⟪V, weylCoord 1 q p V⟫_ℂ = _
  rw [L2.inner_def]
  calc
    _ = ∫ y : Coord 4, ∏ i, factor i (y i) := by
      apply integral_congr_ae
      filter_upwards [hV, hshift, weylCoord_apply 1 q p V] with y hv hs he
      rw [RCLike.inner_apply, hv, he, hs, div_one]
      have hcoord (i : Fin 4) : (y - (2 : ℝ)⁻¹ • q) i =
          y i - b (pathSlotIndex i) / 2 := by
        change y i - (2 : ℝ)⁻¹ * b (pathSlotIndex i) = _
        ring
      have htrans (i : Fin 4) : (y-q) i = y i - b (pathSlotIndex i) := rfl
      have hphase : Complex.exp (Complex.I * (⟪p, y - (2 : ℝ)⁻¹ • q⟫_ℝ : ℝ)) =
          ∏ i : Fin 4, cis (a (pathSlotIndex i) * (y i - b (pathSlotIndex i) / 2)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, hcoord]
        simp only [p, pathCoordinates, WithLp.ofLp_toLp, Function.comp_apply, cis,
          Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, mul_comm]
      rw [hphase]
      simp only [pathPacketProfile, htrans, map_prod, Complex.conj_ofReal]
      unfold factor
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    _ = ∫ y : Fin 4 → ℝ, ∏ i, factor i (y i) := by
      rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).integral_comp']
      rfl
    _ = _ := by
      rw [integral_fintype_prod_volume_eq_prod]
      exact pathSlotIndex.prod_comp (fun i => ∫ y, (R.packet i y : ℂ) *
        cis (a i * (y-b i/2)) * R.packet i (y-b i))

theorem pathPacketVector_norm (R : Reset l r c) : ‖pathPacketVector R‖ = 1 := by
  have h := pathPacketVector_coefficient R 0 0
  rw [pathMemoryWeyl_zero] at h
  change ⟪pathPacketVector R, pathPacketVector R⟫_ℂ = _ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  have h1 : resetValue R 0 0 = 1 := by
    unfold resetValue
    apply Finset.prod_eq_one
    intro i _
    simp only [Pi.zero_apply, zero_mul, zero_div, sub_zero, cis, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, ← pow_two]
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, (R.fresh i).2.2.2, Complex.ofReal_one]
  rw [h1] at h
  have hn : (↑(‖pathPacketVector R‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow]
    exact h
  have h' := congrArg Complex.re hn
  simp only [Complex.ofReal_re, Complex.one_re] at h'
  nlinarith [norm_nonneg (pathPacketVector R)]

def pathPacketState (R : Reset l r c) : State pathMemory :=
  Density.pure (pathPacketVector R) (pathPacketVector_norm R)

theorem pathPacketState_read (R : Reset l r c) (a b : Paths.Slot → ℝ) :
    (pathPacketState R).read (unitaryOp (pathMemoryWeyl a b)) = resetValue R a b := by
  simpa [pathPacketState, Density.pure, Density.read, apply_ite, unitaryOp] using pathPacketVector_coefficient R a b

/-- The four ordinary Schrödinger slots generate every bounded memory operator. -/
theorem pathMemoryWeyl_complete :
    generated {T | ∃ a b, T = unitaryOp (pathMemoryWeyl a b)} = Set.univ := by
  have hcoords : Function.Surjective pathCoordinates := by
    intro u
    refine ⟨fun i => u (pathSlotIndex.symm i), ?_⟩
    ext i
    change u (pathSlotIndex.symm (pathSlotIndex i)) = u i
    rw [Equiv.symm_apply_apply]
  exact weylCoord_generated pathCoordinates pathCoordinates hcoords hcoords

end QG.Scalar.Laboratory
