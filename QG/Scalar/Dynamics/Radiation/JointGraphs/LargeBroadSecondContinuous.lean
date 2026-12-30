import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileJet

/-! Continuity and uniform graph bounds for the second coefficient of the two-profile sandwich. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {H : Hilbert} {J : Spectrum H}

local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- Strong continuity on each core vector, with a uniformly bounded loss
of graph orders throughout the time set. -/
def BroadRegular (J : Spectrum H) (I : Set ℝ) (k : ℕ)
    (T : ℝ → Module.End ℂ (movingEnergyCore J)) : Prop :=
  (∀ v : movingEnergyCore J, ContinuousOn (fun s => (T s v).1) I) ∧
    ∀ m, ∃ C ≥ (0 : ℝ), ∀ s ∈ I, movingCoreBound (T s) m (m+k) C

private theorem broad_regular_mono {I : Set ℝ} {k l : ℕ} {T : ℝ → EndJ}
    (hJ : J.nonnegative) (hkl : k ≤ l)
    (hT : BroadRegular J I k T) : BroadRegular J I l T := by
  refine ⟨hT.1, fun m => ?_⟩
  obtain ⟨C, hC, hBound⟩ := hT.2 m
  exact ⟨C, hC, fun s hs => movingCoreBound_mono_input hJ (Nat.add_le_add_left hkl m) hC (hBound s hs)⟩

private theorem broad_regular_add {I : Set ℝ} {k : ℕ} {T U : ℝ → EndJ}
    (hT : BroadRegular J I k T)
    (hU : BroadRegular J I k U) : BroadRegular J I k (fun s => T s + U s) := by
  refine ⟨fun v => ?_, fun m => ?_⟩
  · change ContinuousOn (fun s => (T s v).1 + (U s v).1) I
    exact (hT.1 v).add (hU.1 v)
  · obtain ⟨C, hC, hBoundsT⟩ := hT.2 m
    obtain ⟨D, hD, hBoundsU⟩ := hU.2 m
    exact ⟨C+D, add_nonneg hC hD, fun s hs => movingCoreBound_add (hBoundsT s hs) (hBoundsU s hs)⟩

private theorem broad_regular_smul {I : Set ℝ} {k : ℕ} {T : ℝ → EndJ}
    (hI : IsCompact I) {a : ℝ → ℂ}
    (ha : ContinuousOn a I) (hT : BroadRegular J I k T) :
    BroadRegular J I k (fun s => a s • T s) := by
  obtain ⟨M, hM⟩ := hI.exists_bound_of_continuousOn ha
  refine ⟨fun v => ?_, fun m => ?_⟩
  · change ContinuousOn (fun s => a s • (T s v).1) I
    exact ha.smul (hT.1 v)
  · obtain ⟨C, hC, hBound⟩ := hT.2 m
    refine ⟨(max 0 M)*C, mul_nonneg (le_max_left _ _) hC, fun s hs => ?_⟩
    exact movingCoreBound_mono (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_right _ _)) hC)
      (movingCoreBound_smul (a s) (hBound s hs))

private theorem broad_regular_mul {I : Set ℝ} {k l : ℕ} {T U : ℝ → EndJ}
    (hT : BroadRegular J I k T)
    (hU : BroadRegular J I l U)
    (hUP : ∀ v m, ContinuousOn (fun s => movingCorePower J m (U s v)) I) :
    BroadRegular J I (k+l) (fun s => T s * U s) := by
  refine ⟨fun v => ?_, fun m => ?_⟩
  · obtain ⟨C, _, hBound⟩ := hT.2 0
    have hZero (u : Core) : movingCorePower J 0 u = u.1 :=
      ((powerZero J _ _).mp (by simpa only [Nat.cast_zero] using movingCorePower_graph J 0 u)).symm
    intro t ht
    change ContinuousWithinAt (fun s => (T s (U s v)).1) I t
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hInner := tendsto_iff_dist_tendsto_zero.mp (hUP v k t ht).tendsto
    have hFixed := tendsto_iff_dist_tendsto_zero.mp (hT.1 (U t v) t ht).tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero, add_zero] using (hInner.const_mul C).add hFixed)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hDist : dist (T s (U s v)).1 (T s (U t v)).1 ≤
        C * dist (movingCorePower J k (U s v)) (movingCorePower J k (U t v)) := by
      rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← map_sub, ← hZero]
      simpa only [map_sub, zero_add] using hBound s hs (U s v - U t v)
    exact (dist_triangle _ (T s (U t v)).1 _).trans (add_le_add hDist le_rfl)
  · obtain ⟨C, hC, hBoundsT⟩ := hT.2 m
    obtain ⟨D, hD, hBoundsU⟩ := hU.2 (m+k)
    refine ⟨C*D, mul_nonneg hC hD, fun s hs => ?_⟩
    simpa only [Nat.add_assoc] using movingCoreBound_mul hC (hBoundsT s hs) (hBoundsU s hs)

attribute [local irreducible] BroadRegular

/-- The second coefficient inherits strong continuity and a uniform
three-order graph bound on a compact time set. -/
theorem broad_second_continuous (hJ : J.nonnegative) {I : Set ℝ} (hI : IsCompact I)
    {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hψ : ContDiff ℝ 2 ψ)
    {x z α : ℝ → ℝ} (hx : ContinuousOn x I) (hz : ContinuousOn z I) (hα : ContinuousOn α I)
    (w : ℝ) (A B : EndJ) (R S T Q : ℝ → EndJ)
    (hA : BroadRegular J I 2 (fun _ => A)) (hB : BroadRegular J I 2 (fun _ => B))
    (hR : BroadRegular J I 1 R) (hS : BroadRegular J I 1 S) (hT : BroadRegular J I 1 T)
    (hRP : ∀ v m, ContinuousOn (fun s => movingCorePower J m (R s v)) I)
    (hSP : ∀ v m, ContinuousOn (fun s => movingCorePower J m (S s v)) I)
    (hTP : ∀ v m, ContinuousOn (fun s => movingCorePower J m (T s v)) I)
    (hQ : BroadRegular J I 3 Q) :
    BroadRegular J I 3 (fun s => newtonCubicSecond (χ (x s)*ψ (z s)) (α s)
      (broadProfileFirst χ ψ (x s) (z s) (R s) (S s))
      (broadProfileSecond χ ψ (x s) (z s) A (R s) B (S s)) ((w : ℂ) • T s) (Q s)) := by
  let cχ (s : ℝ) : ℂ := (χ (x s) : ℂ)
  let cψ (s : ℝ) : ℂ := (ψ (z s) : ℂ)
  let dχ (s : ℝ) : ℂ := ((deriv χ (x s) : ℝ) : ℂ)
  let dψ (s : ℝ) : ℂ := ((deriv ψ (z s) : ℝ) : ℂ)
  let eχ (s : ℝ) : ℂ := ((iteratedDeriv 2 χ (x s)/2 : ℝ) : ℂ)
  let eψ (s : ℝ) : ℂ := ((iteratedDeriv 2 ψ (z s)/2 : ℝ) : ℂ)
  have hcχ : ContinuousOn cχ I := (Complex.continuous_ofReal.comp hχ.continuous).comp_continuousOn hx
  have hcψ : ContinuousOn cψ I := (Complex.continuous_ofReal.comp hψ.continuous).comp_continuousOn hz
  have hdχ : ContinuousOn dχ I :=
    (Complex.continuous_ofReal.comp (hχ.continuous_deriv (by norm_num))).comp_continuousOn hx
  have hdψ : ContinuousOn dψ I :=
    (Complex.continuous_ofReal.comp (hψ.continuous_deriv (by norm_num))).comp_continuousOn hz
  have heχ : ContinuousOn eχ I :=
    (Complex.continuous_ofReal.comp ((hχ.continuous_iteratedDeriv' 2).div_const 2)).comp_continuousOn hx
  have heψ : ContinuousOn eψ I :=
    (Complex.continuous_ofReal.comp ((hψ.continuous_iteratedDeriv' 2).div_const 2)).comp_continuousOn hz
  let F (s : ℝ) := broadProfileFirst χ ψ (x s) (z s) (R s) (S s)
  let D (s : ℝ) := broadProfileSecond χ ψ (x s) (z s) A (R s) B (S s)
  let W (s : ℝ) := (w : ℂ) • T s
  let φ (s : ℝ) := χ (x s)*ψ (z s)
  have hφR : ContinuousOn φ I := (hχ.continuous.comp_continuousOn hx).mul (hψ.continuous.comp_continuousOn hz)
  have hφ : ContinuousOn (fun s => (φ s : ℂ)) I := Complex.continuous_ofReal.comp_continuousOn hφR
  have hφ₂ : ContinuousOn (fun s => ((φ s)^2 : ℝ)) I := hφR.pow 2
  have hTwoφ : ContinuousOn (fun s => ((2*φ s : ℝ) : ℂ)) I :=
    Complex.continuous_ofReal.comp_continuousOn (hφR.const_mul 2)
  have hF (s : ℝ) : F s = (cχ s * dψ s) • S s + (dχ s * cψ s) • R s := by
    simp only [F, cχ, cψ, dχ, dψ, broadProfileFirst, newtonProfileConstantCoefficient,
      newtonProfileLinearCoefficient, smul_mul_smul_comm, one_mul, mul_one]
  have hD (s : ℝ) : D s =
      cχ s • (dψ s • B + eψ s • (S s * S s)) + (dχ s * dψ s) • (R s * S s) +
        cψ s • (dχ s • A + eχ s • (R s * R s)) := by
    simp only [D, cχ, cψ, dχ, dψ, eχ, eψ, broadProfileSecond, newtonProfileConstantCoefficient,
      newtonProfileLinearCoefficient, newtonProfileQuadraticCoefficient,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_comm ((deriv χ (x s) : ℝ) : ℂ) ((deriv ψ (z s) : ℝ) : ℂ)]
  have hFReg : BroadRegular J I 1 F := by
    rw [funext hF]
    exact broad_regular_add (broad_regular_smul hI (hcχ.mul hdψ) hS)
      (broad_regular_smul hI (hdχ.mul hcψ) hR)
  have hFP (v : Core) (m : ℕ) : ContinuousOn (fun s => movingCorePower J m (F s v)) I := by
    simp only [hF, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    exact ((hcχ.mul hdψ).smul (hSP v m)).add ((hdχ.mul hcψ).smul (hRP v m))
  have hRR : BroadRegular J I 2 (fun s => R s * R s) := broad_regular_mul hR hR hRP
  have hSS : BroadRegular J I 2 (fun s => S s * S s) := broad_regular_mul hS hS hSP
  have hRS : BroadRegular J I 2 (fun s => R s * S s) := broad_regular_mul hR hS hSP
  have hLeft : BroadRegular J I 2 (fun s => dχ s • A + eχ s • (R s * R s)) :=
    broad_regular_add (broad_regular_smul hI hdχ hA) (broad_regular_smul hI heχ hRR)
  have hRight : BroadRegular J I 2 (fun s => dψ s • B + eψ s • (S s * S s)) :=
    broad_regular_add (broad_regular_smul hI hdψ hB) (broad_regular_smul hI heψ hSS)
  have hDReg : BroadRegular J I 2 D := by
    rw [funext hD]
    have hTerms := broad_regular_add (broad_regular_smul hI hcχ hRight)
      (broad_regular_smul hI (hdχ.mul hdψ) hRS)
    exact broad_regular_add hTerms (broad_regular_smul hI hcψ hLeft)
  have hWReg : BroadRegular J I 1 W := broad_regular_smul hI continuousOn_const hT
  have hWP (v : Core) (m : ℕ) : ContinuousOn (fun s => movingCorePower J m (W s v)) I := by
    simp only [W, LinearMap.smul_apply, map_smul]
    exact continuousOn_const.smul (hTP v m)
  have hFW : BroadRegular J I 2 (fun s => F s * W s) := broad_regular_mul hFReg hWReg hWP
  have hWF : BroadRegular J I 2 (fun s => W s * F s) := broad_regular_mul hWReg hFReg hFP
  have hFF : BroadRegular J I 2 (fun s => F s * F s) := broad_regular_mul hFReg hFReg hFP
  have hMixed : BroadRegular J I 2 (fun s => (φ s : ℂ) • (F s * W s + W s * F s)) :=
    broad_regular_smul hI hφ (broad_regular_add hFW hWF)
  have hQuadratic : BroadRegular J I 2 (fun s => F s * F s + ((2*φ s : ℝ) : ℂ) • D s) :=
    broad_regular_add hFF (broad_regular_smul hI hTwoφ hDReg)
  have hScaledQ : BroadRegular J I 3 (fun s => ((φ s ^ 2 : ℝ) : ℂ) • Q s) :=
    broad_regular_smul hI (Complex.continuous_ofReal.comp_continuousOn hφ₂) hQ
  have hScaledQuadratic : BroadRegular J I 2 (fun s =>
      (α s : ℂ) • (F s * F s + ((2*φ s : ℝ) : ℂ) • D s)) :=
    broad_regular_smul hI (Complex.continuous_ofReal.comp_continuousOn hα) hQuadratic
  change BroadRegular J I 3 (fun s => newtonCubicSecond (φ s) (α s) (F s) (D s) (W s) (Q s))
  unfold newtonCubicSecond
  exact broad_regular_add
    (broad_regular_add hScaledQ (broad_regular_mono hJ (by decide : 2 ≤ 3) hMixed))
    (broad_regular_mono hJ (by decide : 2 ≤ 3) hScaledQuadratic)

end QG.Scalar.Dynamics.Radiation
