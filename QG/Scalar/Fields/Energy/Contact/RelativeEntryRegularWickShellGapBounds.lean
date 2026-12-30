import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapOffPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapLeg
import Mathlib.Data.Nat.Choose.Sum

/-! Local differentiation bounds for the momentum-dependent cutoff factors. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

variable {X Y F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem relativeEntry_wickShell_comp_bound {f : X → Y} {g : Y → F} {x : X} {m : ℕ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x)) {C D : ℝ}
    (hC : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x‖ ≤ m.factorial * C * D^m := by
  obtain ⟨t, ht, hft, hgt⟩ := hg.contDiffOn' le_rfl (by simp)
  obtain ⟨s, hs, hx, hfs⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hgt hfs
  have hmem : s ∩ f ⁻¹' t ∈ 𝓝 x :=
    inter_mem (hs.mem_nhds hx) (hf.continuousAt.preimage_mem_nhds (ht.mem_nhds hft))
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp hmem
  have hmaps : MapsTo f u t := fun y hy => (hu hy).2
  have hDiff := norm_iteratedFDerivWithin_comp_le hgt (hfs.mono fun y hy => (hu hy).1)
    le_rfl ht.uniqueDiffOn huo.uniqueDiffOn hmaps hxu
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ht hft]; exact hC i hi)
    (fun i hi him => by rw [iteratedFDerivWithin_of_isOpen i huo hxu]; exact hD i hi him)
  simpa only [iteratedFDerivWithin_of_isOpen m huo hxu] using hDiff

/-- Leibniz bound with a common derivative scale for the two factors.
Real scalar multiplication also covers complex coefficient functions. -/
theorem relativeEntry_wickShell_smul_bound {f : X → ℝ} {g : X → F}
    {x : X} {m : ℕ} (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x)
    {A B L : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (hF : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A * L^i)
    (hG : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ B * L^i) :
    ‖iteratedFDeriv ℝ m (fun y => f y • g y) x‖ ≤ A * B * (2*L)^m := by
  obtain ⟨s, hs, hxs, hfs⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨t, ht, hxt, hgt⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hgt hfs
  have ho : IsOpen (s ∩ t) := hs.inter ht
  have hx : x ∈ s ∩ t := ⟨hxs,hxt⟩
  have h := norm_iteratedFDerivWithin_smul_le (hfs.mono inter_subset_left)
    (hgt.mono inter_subset_right) ho.uniqueDiffOn hx le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * (A * L^i) * (B * L^(m-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := by simpa using hi
      gcongr
      · exact hF i hi'
      · exact hG (m-i) (Nat.sub_le _ _)
    _ = (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)) * (A * B * L^m) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ m := by simpa using hi
      rw [show L^m = L^i * L^(m-i) by rw [← pow_add, Nat.add_sub_of_le hi']]
      ring
    _ = _ := by
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

/-- After cancellation of ℏ, the gap profile has scale ℓ in the
normalized signed gap. The normalized gap and inverse-radius jets enter
as separate geometric inputs. -/
theorem relativeEntry_wickShell_gapComp_bounds (R : WickShellRamp) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ D A : ℝ}, 1 ≤ ℓ → 1 ≤ D → 0 ≤ A →
      ∀ {T U : X → ℝ} {x : X} {m : ℕ}, m ≤ N →
      ContDiffAt ℝ m T x → ContDiffAt ℝ m U x →
      (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i T x‖ ≤ D^i) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i U x‖ ≤ A * D^i) →
      ‖iteratedFDeriv ℝ m (fun y => (ℓ * U y) *
        relativeEntry_wickShellGapProfile R (ℓ * T y)) x‖
        ≤ (ℓ * A) * C * (2 * ℓ * D)^m := by
  obtain ⟨C,hC,hProfile⟩ := relativeEntry_wickShell_gapProfile_bounds R N
  refine ⟨N.factorial * C, by positivity, ?_⟩
  intro ℓ D A hℓ hD hA T U x m hm hT hU hTnorm hUnorm
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hD₀ : 0 ≤ D := by linarith
  let φ := relativeEntry_wickShellGapProfile R
  have hφ := relativeEntry_wickShell_gapProfile_smooth R
  have hInner : ContDiffAt ℝ m (fun y => ℓ * T y) x := contDiffAt_const.mul hT
  have hOuter : ContDiffAt ℝ m (φ ∘ (fun y => ℓ * T y)) x :=
    (hφ.of_le (by simp : (m : ℕ∞ω) ≤ ∞)).contDiffAt.comp x hInner
  have hUn : ContDiffAt ℝ m (fun y => ℓ * U y) x := contDiffAt_const.mul hU
  have hPow (i : ℕ) : D^i ≤ (ℓ*D)^i :=
    pow_le_pow_left₀ hD₀ (le_mul_of_one_le_left hD₀ hℓ) _
  have hF (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (fun y => ℓ * U y) x‖ ≤ (ℓ * A) * (ℓ * D)^i := by
    rw [show (fun y => ℓ * U y) = (fun y => ℓ • U y) by rfl,
      iteratedFDeriv_const_smul_apply' (hU.of_le (Nat.cast_le.mpr hi)), norm_smul,
      Real.norm_of_nonneg hℓ₀, mul_assoc]
    gcongr
    exact (hUnorm i hi).trans (mul_le_mul_of_nonneg_left (hPow i) hA)
  have hG (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (φ ∘ (fun y => ℓ * T y)) x‖ ≤ (N.factorial * C) * (ℓ * D)^i := by
    have hComp := relativeEntry_wickShell_comp_bound
      (hInner.of_le (Nat.cast_le.mpr hi))
      (hφ.of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt
      (C := C) (D := ℓ*D)
      (fun j hj => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hProfile j (hj.trans (hi.trans hm)) _)
      (fun j hj hj' => by
        rw [show (fun y => ℓ * T y) = (fun y => ℓ • T y) by rfl,
          iteratedFDeriv_const_smul_apply' (hT.of_le (Nat.cast_le.mpr (hj'.trans hi))),
          norm_smul, Real.norm_of_nonneg hℓ₀, mul_pow]
        calc
          _ ≤ ℓ * D^j := mul_le_mul_of_nonneg_left (hTnorm j hj (hj'.trans hi)) hℓ₀
          _ ≤ ℓ^j * D^j := by
            gcongr
            simpa only [pow_one] using (pow_le_pow_right₀ hℓ hj))
    exact hComp.trans (by gcongr; exact hi.trans hm)
  simpa only [smul_eq_mul, Function.comp_apply, mul_assoc] using
    relativeEntry_wickShell_smul_bound hUn hOuter (mul_nonneg hℓ₀ hA)
      (by positivity : 0 ≤ (N.factorial : ℝ) * C) (mul_nonneg hℓ₀ hD₀) hF hG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The lower-leg ramp pulled back by a momentum and radius map.
Their joint derivative norm is the only geometric input. -/
theorem relativeEntry_wickShell_legComp_bounds (R : WickShellRamp) {a b : ℝ}
    (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ D : ℝ}, 1 ≤ ℓ → 0 ≤ D →
      ∀ {F : X → E × ℝ} {x : X} {m : ℕ}, m ≤ N →
      ContDiffAt ℝ m F x → (F x).2 ∈ Icc a b →
      (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i F x‖ ≤ D^i) →
      ‖iteratedFDeriv ℝ m (fun y => R.μ (ℓ * ‖(F y).1‖ / (F y).2)) x‖
        ≤ C * (ℓ*D)^m := by
  obtain ⟨C,hC,hLeg⟩ := relativeEntry_wickShell_scaledLeg_bounds (E := E) R (b := b) ha N
  refine ⟨N.factorial * C, by positivity, ?_⟩
  intro ℓ D hℓ hD F x m hm hF hx hFn
  have hPos : 0 < (F x).2 := ha.trans_le hx.1
  let L : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ℓ • ContinuousLinearMap.fst ℝ E ℝ).prod (ContinuousLinearMap.snd ℝ E ℝ)
  have hLegSmooth : ContDiffAt ℝ m (fun y : E × ℝ => R.μ (ℓ * ‖y.1‖ / y.2)) (F x) := by
    have h := (relativeEntry_wickShell_legProfile_smooth R (L (F x)) hPos).comp (F x)
      L.contDiff.contDiffAt
    have hEq : (fun y : E × ℝ => R.μ (ℓ * ‖y.1‖ / y.2)) =
        relativeEntry_wickShellLegProfile R ∘ L := by
      funext y
      change _ = R.μ (‖ℓ • y.1‖ / y.2)
      rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ℓ)]
    rw [hEq]
    exact h.of_le (by simp)
  have hComp := relativeEntry_wickShell_comp_bound hF hLegSmooth (C := C*ℓ^m)
    (fun i hi => (hLeg hℓ i (hi.trans hm) (F x) hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ hi) hC)) hFn
  refine hComp.trans ?_
  rw [mul_pow]
  calc
    _ = ((m.factorial : ℝ) * C) * (ℓ^m * D^m) := by ring
    _ ≤ _ := by gcongr

end QG.Scalar.Fields
