import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! A scalar comparison on number slices for a square-root occupation price. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

private theorem exists_summable_number_distance :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ,
      Summable (fun j : ℕ => Real.exp (-|(i : ℝ)-j|)) ∧
        (∑' j : ℕ, Real.exp (-|(i : ℝ)-j|)) ≤ K := by
  let F (m : ℤ) := Real.exp (-|(m : ℝ)|)
  have hF : Summable F := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · simpa [F, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using Real.summable_exp_neg_nat
    · simpa [F, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using Real.summable_exp_neg_nat
  refine ⟨∑' m, F m, tsum_nonneg (fun _ => Real.exp_nonneg _), fun i => ?_⟩
  let e (j : ℕ) : ℤ := (i : ℤ)-(j : ℤ)
  have he : Function.Injective e := by
    intro j k h
    dsimp [e] at h
    omega
  have h : Summable (F ∘ e) := hF.comp_injective he
  have hs : (∑' j : ℕ, F (e j)) ≤ ∑' m : ℤ, F m :=
    h.tsum_le_tsum_of_inj e he (fun m _ => show 0 ≤ F m from Real.exp_nonneg _)
      (fun _ => le_rfl) hF
  exact ⟨by simpa only [e, F, Function.comp_def, Int.cast_sub, Int.cast_natCast] using h,
    by simpa only [e, F, Int.cast_sub, Int.cast_natCast] using hs⟩

private def numberBarrier (A β B ε : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Real.exp (β*t) * (B * Real.exp ((t-A)*i) + ε * Real.exp ((1+t)*i))

private theorem numberBarrier_deriv (A β B ε : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (numberBarrier A β B ε i) ((β+i) * numberBarrier A β B ε i t) t := by
  have h₀ := ((hasDerivAt_id t).const_mul β).exp
  have h₁ := (((hasDerivAt_id t).sub_const A).mul_const (i : ℝ)).exp.const_mul B
  have h₂ := (((hasDerivAt_id t).const_add (1 : ℝ)).mul_const (i : ℝ)).exp.const_mul ε
  have h := h₀.mul (h₁.add h₂)
  change HasDerivAt (numberBarrier A β B ε i) _ t at h
  convert h using 1
  simp only [numberBarrier, id_eq, one_mul, mul_one, Pi.add_apply]
  ring

private theorem numberBarrier_ratio {A β B ε t : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (htA : t ≤ A) (i j : ℕ) :
    numberBarrier A β B ε j t ≤
      numberBarrier A β B ε i t * Real.exp ((A+1)*|(i : ℝ)-j|) := by
  let δ := |(i : ℝ)-j|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hp : (i : ℝ)-j ≤ δ := le_abs_self _
  have hm : (j : ℝ)-i ≤ δ := by
    simpa only [neg_sub] using (neg_le_abs ((i : ℝ)-j))
  have bound₁ : Real.exp ((t-A)*j) ≤ Real.exp ((t-A)*i) * Real.exp ((A+1)*δ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr htA)]
  have bound₂ : Real.exp ((1+t)*j) ≤ Real.exp ((1+t)*i) * Real.exp ((A+1)*δ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+t by linarith),
      mul_le_mul_of_nonneg_right htA hδ]
  let E := Real.exp ((A+1)*δ)
  calc
    _ ≤ Real.exp (β*t) *
        (B * (Real.exp ((t-A)*i) * E) + ε * (Real.exp ((1+t)*i) * E)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left bound₁ hB) (mul_le_mul_of_nonneg_left bound₂ hε))
        (Real.exp_nonneg _)
    _ = _ := by unfold numberBarrier; dsimp [E, δ]; ring

private theorem numberBarrier_rhs_le {A C K G : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (i : ℕ) (F : ℕ → ℝ) (hi : F i = G)
    (hbound : ∀ j, F j ≤ G * Real.exp ((A+1)*|(i : ℝ)-j|))
    (hKsum : Summable (fun j : ℕ => Real.exp (-|(i : ℝ)-j|)))
    (hKbound : (∑' j : ℕ, Real.exp (-|(i : ℝ)-j|)) ≤ K) :
    (∑' j : ℕ, C * Real.sqrt ((i : ℝ)+1) * Real.exp (-(A+2)*|(i : ℝ)-j|) *
      Real.sqrt (F i) * Real.sqrt (F j)) ≤ C * K * Real.sqrt ((i : ℝ)+1) * G := by
  let U := C * Real.sqrt ((i : ℝ)+1)
  let P (j : ℕ) := U * Real.exp (-(A+2)*|(i : ℝ)-j|) * Real.sqrt (F i) * Real.sqrt (F j)
  have hP (j : ℕ) : 0 ≤ P j := by dsimp [P, U]; positivity
  have hp (j : ℕ) : P j ≤ (U*G) * Real.exp (-|(i : ℝ)-j|) := by
    let δ := |(i : ℝ)-j|
    let l := (A+1)*δ
    have hl : 0 ≤ l := mul_nonneg (by linarith) (abs_nonneg _)
    have hJ : Real.sqrt (F j) ≤ Real.sqrt G * Real.exp l := by
      have hExp : Real.sqrt (Real.exp l) ≤ Real.exp l := by
        have he : 1 ≤ Real.exp l := Real.one_le_exp hl
        refine Real.sqrt_le_iff.mpr ⟨Real.exp_nonneg _, ?_⟩
        rw [pow_two]
        exact le_mul_of_one_le_right (Real.exp_nonneg _) he
      exact (Real.sqrt_le_sqrt (hbound j)).trans (by
        rw [Real.sqrt_mul hG]
        exact mul_le_mul_of_nonneg_left hExp (Real.sqrt_nonneg _))
    change U * Real.exp (-(A+2)*δ) * Real.sqrt (F i) * Real.sqrt (F j) ≤ _
    rw [hi]
    calc
      _ ≤ U * Real.exp (-(A+2)*δ) * Real.sqrt G * (Real.sqrt G * Real.exp l) :=
        mul_le_mul_of_nonneg_left hJ (by dsimp [U]; positivity)
      _ = U * (Real.sqrt G)^2 * (Real.exp (-(A+2)*δ) * Real.exp l) := by ring
      _ = _ := by rw [Real.sq_sqrt hG, ← Real.exp_add]; congr 2; dsimp [l]; ring
  have hmajor := hKsum.mul_left (U*G)
  change (∑' j, P j) ≤ _
  calc
    _ ≤ ∑' j : ℕ, (U*G) * Real.exp (-|(i : ℝ)-j|) :=
      (hmajor.of_nonneg_of_le hP hp).tsum_le_tsum hp hmajor
    _ = (U*G) * (∑' j : ℕ, Real.exp (-|(i : ℝ)-j|)) := tsum_mul_left
    _ ≤ (U*G) * K := mul_le_mul_of_nonneg_left hKbound (by dsimp [U]; positivity)
    _ = _ := by dsimp [U]; ring

/-- The scalar number-slice differential inequality preserves exponential
decay, with a loss of one unit of exponent per unit time. -/
theorem exists_numberSlice_exponential_envelope {a R C : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hC : 0 ≤ C) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ {B T : ℝ}, 0 ≤ B → 0 ≤ T →
      ∀ (f f' : ℕ → ℝ → ℝ),
      (∀ i t, t ∈ Icc 0 R → 0 ≤ f i t ∧ f i t ≤ T) →
      (∀ i t, t ∈ Icc 0 R → HasDerivAt (f i) (f' i t) t) →
      (∀ i, f i 0 ≤ B * Real.exp (-(a+R)*i)) →
      (∀ i t, t ∈ Icc 0 R → f' i t ≤
        ∑' j : ℕ, C * Real.sqrt ((i : ℝ)+1) * Real.exp (-(a+R+2)*|(i : ℝ)-j|) *
          Real.sqrt (f i t) * Real.sqrt (f j t)) →
      ∀ i t, t ∈ Icc 0 R →
        f i t ≤ Real.exp (β*t) * (B * Real.exp ((t-a-R)*i)) := by
  obtain ⟨K,_,hKdist⟩ := exists_summable_number_distance
  let A := a+R
  let M := C*K
  let β := M^2+1
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβlt (i : ℕ) : M * Real.sqrt ((i : ℝ)+1) < β+i := by
    dsimp [β]
    nlinarith only [sq_nonneg (M-Real.sqrt ((i : ℝ)+1)),
      Real.sq_sqrt (show 0 ≤ (i : ℝ)+1 by positivity), sq_nonneg M, Nat.cast_nonneg (α := ℝ) i]
  refine ⟨β,hβ,?_⟩
  intro B T hB hT f f' hVals hDeriv hInit hDineq i t ht
  have hεbound (ε : ℝ) (hε : 0 < ε) (k : ℕ) (r : ℝ) (hr : r ∈ Icc 0 R) :
      f k r < numberBarrier A β B ε k r := by
    let g := numberBarrier A β B ε
    have hgD (j : ℕ) (s : ℝ) := numberBarrier_deriv A β B ε j s
    have hGpos (j : ℕ) (s : ℝ) : 0 < g j s := by
      dsimp [g, numberBarrier]
      positivity
    have h0 (j : ℕ) : f j 0 < g j 0 := by
      have hεpos : 0 < ε * Real.exp ((j : ℝ)) := mul_pos hε (Real.exp_pos _)
      have hF := hInit j
      change f j 0 ≤ B * Real.exp (-A*j) at hF
      simpa [g, numberBarrier] using hF.trans_lt (lt_add_of_pos_right _ hεpos)
    obtain ⟨N,hN⟩ := exists_nat_gt (T/ε)
    have hlarge (j : ℕ) (hj : N ≤ j) (s : ℝ) (hs : s ∈ Icc 0 R) : f j s < g j s := by
      have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
      have hTj : T < ε * j := by
        rw [mul_comm]
        exact (div_lt_iff₀ hε).mp (hN.trans_le hj')
      have hExp : (j : ℝ) ≤ Real.exp ((1+s)*j) := by
        have hsn : 0 ≤ s := hs.1
        have hprod := mul_nonneg hsn (Nat.cast_nonneg (α := ℝ) j)
        linarith [Real.add_one_le_exp ((1+s)*j)]
      have hE : 1 ≤ Real.exp (β*s) := Real.one_le_exp (mul_nonneg hβ hs.1)
      calc
        f j s ≤ T := (hVals j s hs).2
        _ < ε * j := hTj
        _ ≤ ε * Real.exp ((1+s)*j) := mul_le_mul_of_nonneg_left hExp hε.le
        _ ≤ B * Real.exp ((s-A)*j) + ε * Real.exp ((1+s)*j) :=
          le_add_of_nonneg_left (by positivity)
        _ ≤ g j s := le_mul_of_one_le_left (by positivity) hE
    let bad : Set ℝ := ⋃ j ∈ Finset.range N, {s ∈ Icc 0 R | g j s ≤ f j s}
    have hbad (s : ℝ) : s ∈ bad ↔ ∃ j : ℕ, j < N ∧ s ∈ Icc 0 R ∧ g j s ≤ f j s := by
      simp only [bad, mem_iUnion, Finset.mem_range, mem_ofPred_eq, exists_prop]
    by_contra! hkr
    have hBadNE : bad.Nonempty :=
      ⟨r, (hbad r).mpr ⟨k, lt_of_not_ge fun hk => (hlarge k hk r hr).not_ge hkr, hr, hkr⟩⟩
    have hClosed : IsClosed bad := isClosed_biUnion_finset fun j _ =>
      isClosed_Icc.isClosed_le
        (fun s _ => (hgD j s).continuousAt.continuousWithinAt)
        (fun s hs => (hDeriv j s hs).continuousAt.continuousWithinAt)
    have hSub : bad ⊆ Icc 0 R := fun s hs => ((hbad s).mp hs).choose_spec.2.1
    obtain ⟨s,hs,hle⟩ := (isCompact_Icc.of_isClosed_subset hClosed hSub).exists_isLeast hBadNE
    obtain ⟨j, _, hsI, hcontact⟩ := (hbad s).mp hs
    have hspos : 0 < s :=
      lt_of_le_of_ne hsI.1 fun he => (h0 j).not_ge (he.symm ▸ hcontact)
    have hbefore (m : ℕ) (v : ℝ) (hv : v ∈ Icc 0 R) (hvs : v < s) : f m v < g m v := by
      by_cases hm : N ≤ m
      · exact hlarge m hm v hv
      · exact lt_of_not_ge fun h => hvs.not_ge (hle ((hbad v).mpr ⟨m, lt_of_not_ge hm, hv, h⟩))
    have hleft : ∀ᶠ v in 𝓝[<] s, v ∈ Ioo 0 s := (nhdsLT_basis s).mem_of_mem hspos
    have hall (m : ℕ) : f m s ≤ g m s :=
      le_of_tendsto_of_tendsto
        ((hDeriv m s hsI).continuousAt.mono_left nhdsWithin_le_nhds)
        ((hgD m s).continuousAt.mono_left nhdsWithin_le_nhds)
        (hleft.mono fun v hv => (hbefore m v ⟨hv.1.le, hv.2.le.trans hsI.2⟩ hv.2).le)
    have hEq : f j s = g j s := (hall j).antisymm hcontact
    obtain ⟨hKs,hKb⟩ := hKdist j
    have hRhs := numberBarrier_rhs_le (A := A) (C := C) (K := K)
      (by dsimp [A]; linarith) hC (hGpos j s).le j (fun m => f m s)
      hEq
      (fun m => (hall m).trans (numberBarrier_ratio hB hε.le hsI.1
        (hsI.2.trans (by dsimp [A]; linarith)) j m)) hKs hKb
    have hlt : f' j s < (β+j) * g j s := by
      refine ((hDineq j s hsI).trans hRhs).trans_lt ?_
      exact mul_lt_mul_of_pos_right (hβlt j) (hGpos j s)
    have hSlope := (((hDeriv j s hsI).sub (hgD j s)).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE s)).eventually (eventually_lt_nhds (sub_neg.mpr hlt))
    obtain ⟨v,hv,hneg⟩ := (hleft.and hSlope).exists
    rw [slope_comm] at hneg
    have hneg' := (slope_neg_iff_of_le hv.2.le).mp hneg
    have hlt' := hbefore j v ⟨hv.1.le, hv.2.le.trans hsI.2⟩ hv.2
    simp only [Pi.sub_apply] at hneg'
    linarith
  have hCont : ContinuousAt (fun ε : ℝ => numberBarrier A β B ε i t) 0 := by
    unfold numberBarrier
    fun_prop
  have hLim : Tendsto (fun ε : ℝ => numberBarrier A β B ε i t) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (β*t) * (B * Real.exp ((t-a-R)*i)))) := by
    have he : t-A = t-a-R := by dsimp [A]; ring
    have h : Tendsto (fun ε : ℝ => numberBarrier A β B ε i t) (𝓝[>] (0 : ℝ))
        (𝓝 (numberBarrier A β B 0 i t)) := hCont.continuousWithinAt
    simpa only [numberBarrier, zero_mul, add_zero, he] using h
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    (hpos.mono fun ε hε => (hεbound ε hε i t ht).le)

end QG.Scalar.Scattering
