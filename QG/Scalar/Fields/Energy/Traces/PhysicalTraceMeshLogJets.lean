import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowMoment
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! All fixed base-two log derivatives of the actual translated scalar window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel

open private logMeshWindow_translate logMeshWindow_zero_compactSupport
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowDerivatives

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

/-- The continued derivative chain supplied by the physical profile gives
the genuine iterated derivative, including at order zero. -/
theorem physicalTrace_logChain_iteratedDeriv {D : ℕ → ℝ → ℂ}
    (hD : ∀ p u, HasDerivAt (D p) (D (p+1) u) u) (p : ℕ) :
    iteratedDeriv p (D 0) = D p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun u => (hD p u).deriv

theorem physicalTrace_logChain_contDiff {D : ℕ → ℝ → ℂ}
    (hD : ∀ p u, HasDerivAt (D p) (D (p+1) u) u) : ContDiff ℝ ∞ (D 0) := by
  refine contDiff_iff_iteratedDeriv.mpr ⟨fun p _ => ?_, fun p _ u => ?_⟩
  · rw [physicalTrace_logChain_iteratedDeriv hD]
    exact continuous_iff_continuousAt.mpr fun u => (hD p u).continuousAt
  · rw [physicalTrace_logChain_iteratedDeriv hD]
    exact (hD p u).differentiableAt

private theorem logMeshWindow_iteratedDeriv_compact (p : ℕ) :
    HasCompactSupport (iteratedDeriv p (logMeshWindow 0)) := by
  induction p with
  | zero => exact logMeshWindow_zero_compactSupport
  | succ p ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem logMeshWindow_iteratedDeriv_bound (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ m u, ‖iteratedDeriv p (logMeshWindow m) u‖ ≤ C := by
  have hc := (logMeshWindow_smooth 0).continuous_iteratedDeriv (m := p) (by simp)
  obtain ⟨B, hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport (logMeshWindow_iteratedDeriv_compact p).norm
  refine ⟨max B 0, le_max_right _ _, fun m u => ?_⟩
  rw [show logMeshWindow m = fun x => logMeshWindow 0 (x - (m : ℝ) / 2) from
    funext (logMeshWindow_translate m), iteratedDeriv_comp_sub_const]
  exact (hB (mem_range_self _)).trans (le_max_left _ _)

private theorem radialMeshRadius_iteratedDeriv_norm (p : ℕ) (u : ℝ) :
    ‖iteratedDeriv p radialMeshRadius u‖ ≤ radialMeshRadius u := by
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLog₁ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold radialMeshRadius
  rw [iteratedDeriv_exp_const_mul, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hLog _), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ hLog hLog₁)

private theorem physicalTrace_cis_iteratedDeriv (p : ℕ) :
    iteratedDeriv p cis = fun x => Complex.I ^ p * cis x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hd : HasDerivAt cis (cis x * Complex.I) x := by
      unfold cis
      simpa only [Function.comp_apply, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul Complex.I).cexp
    rw [(hd.const_mul (Complex.I ^ p)).deriv, pow_succ]
    ring

private theorem physicalTrace_placedPhase_iteratedDeriv (p : ℕ) (a : Space3) (x : Angle)
    (u : ℝ) {S : ℝ} (hS : 1 ≤ S) (hScale : radialMeshRadius u * ‖a‖ ≤ S) :
    ‖iteratedDeriv p (radialMeshPlacedProfile a x) u‖ ≤ (p.factorial : ℝ) * S ^ p := by
  let phase (u : ℝ) := -⟪a, x.val⟫_ℝ * radialMeshRadius u
  have hPhase : ContDiff ℝ ∞ phase := by unfold phase radialMeshRadius; fun_prop
  have hCis : ContDiff ℝ ∞ cis := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hC (i : ℕ) (_ : i ≤ p) : ‖iteratedFDeriv ℝ i cis (phase u)‖ ≤ (1 : ℝ) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, physicalTrace_cis_iteratedDeriv,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact (Complex.norm_exp_I_mul_ofReal _).le
  have hD (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ p) :
      ‖iteratedFDeriv ℝ i phase u‖ ≤ S ^ i := by
    have hx := mem_sphere_zero_iff_norm.mp x.property
    have ha : |⟪a, x.val⟫_ℝ| ≤ ‖a‖ := by
      simpa only [hx, mul_one] using abs_real_inner_le_norm a x.val
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv i (fun y => -⟪a, x.val⟫_ℝ * radialMeshRadius y) u‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, norm_neg, Real.norm_eq_abs]
    have hPow : S ≤ S ^ i := by
      simpa only [pow_one] using pow_le_pow_right₀ hS hi
    calc
      _ ≤ ‖a‖ * radialMeshRadius u :=
        mul_le_mul ha (radialMeshRadius_iteratedDeriv_norm i u) (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact hScale.trans hPow
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (norm_iteratedFDeriv_comp_le hCis hPhase (by simp : (p : ℕ∞ω) ≤ ∞) u hC hD).trans_eq
    (by rw [mul_one])

/-- The original unwrapped translated window, before the period lift. -/
def physicalTrace_placedWindowProfile (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3)
    (x : Angle) (u : ℝ) : ℂ :=
  radialMeshNormalizedProfile m L F u * radialMeshPlacedProfile a x u

private theorem physicalTrace_jointLogDerivative_smooth {G : Space3 × ℝ → ℂ}
    (hG : ContDiff ℝ ∞ G) (p : ℕ) :
    ContDiff ℝ ∞ (fun z : Space3 × ℝ => iteratedDeriv p (fun u => G (z.1,u)) z.2) := by
  induction p with
  | zero => simpa only [iteratedDeriv_zero, Prod.mk.eta] using hG
  | succ p ih =>
    let H (z : Space3 × ℝ) := iteratedDeriv p (fun u => G (z.1,u)) z.2
    have hH : ContDiff ℝ ∞ H := ih
    have hs : ContDiff ℝ ∞ (fun z : Space3 × ℝ => fderiv ℝ H z (0,1)) :=
      (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    convert hs using 1
    funext z
    have hd : HasDerivAt (fun u : ℝ => (z.1,u)) (0,1) z.2 := by
      simpa only [id_eq] using (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    rw [iteratedDeriv_succ]
    exact ((hH.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 hd).deriv

theorem physicalTrace_placedWindow_log_continuous (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3)
    {D : ℕ → ℝ → ℂ} (hZero : ∀ u, D 0 u = F (L * radialMeshRadius u))
    (hDiff : ∀ p u, HasDerivAt (D p) (D (p+1) u) u) (p : ℕ) :
    Continuous (fun z : Angle × ℝ => iteratedDeriv p (physicalTrace_placedWindowProfile m L F a z.1) z.2) := by
  have hr : ContDiff ℝ ∞ radialMeshRadius := by unfold radialMeshRadius; fun_prop
  have hW : ContDiff ℝ ∞ (radialMeshNormalizedProfile m L F) := by
    have he : (fun u => (logMeshWindow m u * radialMeshRadius u) • D 0 u) =
        radialMeshNormalizedProfile m L F := by
      funext u
      rw [hZero]
      rfl
    exact he ▸ ((logMeshWindow_smooth m).mul hr).smul (physicalTrace_logChain_contDiff hDiff)
  let G (z : Space3 × ℝ) := radialMeshNormalizedProfile m L F z.2 *
    cis (-⟪a, z.1⟫_ℝ * radialMeshRadius z.2)
  have hArg : ContDiff ℝ ∞ (fun z : Space3 × ℝ => -⟪a, z.1⟫_ℝ * radialMeshRadius z.2) :=
    (((innerSL ℝ a).contDiff.comp contDiff_fst).neg).mul (hr.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ G := (hW.comp contDiff_snd).mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hArg)).cexp
  have hComp : Continuous (fun z : Angle × ℝ => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have he (x : Angle) : (fun u => G (x.val,u)) = physicalTrace_placedWindowProfile m L F a x := by
    funext u
    rfl
  have h := (physicalTrace_jointLogDerivative_smooth hG p).continuous.comp hComp
  simpa only [Function.comp_def, he] using h

/-- Every log derivative vanishes in the exterior of the same window,
in particular at the endpoints of the installed period. -/
theorem physicalTrace_placedWindow_log_zero {m : ℤ} {L : ℝ} {F : ℝ → ℂ} {a : Space3}
    {x : Angle} {u : ℝ} (hu : 3 / 8 < |u - (m : ℝ) / 2|) (p : ℕ) :
    iteratedDeriv p (physicalTrace_placedWindowProfile m L F a x) u = 0 := by
  have hO : IsOpen {y : ℝ | 3 / 8 < |y - (m : ℝ) / 2|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have he : physicalTrace_placedWindowProfile m L F a x =ᶠ[𝓝 u] (fun _ => (0 : ℂ)) := by
    filter_upwards [hO.mem_nhds hu] with y hy
    simp only [physicalTrace_placedWindowProfile, radialMeshNormalizedProfile,
      logMeshWindow_zero (le_of_lt hy), zero_mul, zero_smul]
  simp only [he.iteratedDeriv_eq p, iteratedDeriv_const, ite_self]

/-- Uniform fixed-order log derivative price on every translated window.
The radial factor can be any family with the checked compact derivative
envelopes, including the actual native Fourier representative. -/
theorem physicalTrace_placedWindow_log_bound {ι : Type*} {I : Set ι}
    {F : ι → ℝ → ℂ} {L : ι → ℝ} {D : ι → ℕ → ℝ → ℂ}
    (hZero : ∀ t ∈ I, ∀ u, D t 0 u = F t (L t * radialMeshRadius u))
    (hDiff : ∀ t ∈ I, ∀ p u, HasDerivAt (D t p) (D t (p+1) u) u)
    (hD : ∀ p, ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ u, ‖D t p u‖ ≤ C) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ (m : ℤ) (a : Space3) (x : Angle) (u S : ℝ),
      1 ≤ S → logMeshWindowRadius m * ‖a‖ ≤ S →
      ‖iteratedDeriv p (physicalTrace_placedWindowProfile m (L t) (F t) a x) u‖ ≤
        C * logMeshWindowRadius m * S ^ p := by
  choose K hK hχ using logMeshWindow_iteratedDeriv_bound
  choose B hB hBound using hD
  let U (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * K i
  let V (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * U i * B (n-i)
  have hU (n : ℕ) : 0 ≤ U n := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hK i)
  have hV (n : ℕ) : 0 ≤ V n :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hU i)) (hB _)
  let C := ∑ i ∈ Finset.range (p+1), (p.choose i : ℝ) * V i * ((p-i).factorial : ℝ)
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hV i)) (Nat.cast_nonneg _)
  refine ⟨C, hC, fun t ht m a x u S hS hPlace => ?_⟩
  by_cases hu : |u - (m : ℝ) / 2| ≤ 3 / 8
  · set R := logMeshWindowRadius m
    have hR := logMeshWindowRadius_pos m
    have hRU : radialMeshRadius u ≤ R := radialMeshRadius_le_windowRadius hu
    have hSS : radialMeshRadius u * ‖a‖ ≤ S :=
      (mul_le_mul_of_nonneg_right hRU (norm_nonneg _)).trans hPlace
    let W (y : ℝ) := logMeshWindow m y * radialMeshRadius y
    have hRad : ContDiff ℝ ∞ radialMeshRadius := by unfold radialMeshRadius; fun_prop
    have hW : ContDiff ℝ ∞ W := (logMeshWindow_smooth m).mul hRad
    have hWB (n : ℕ) : ‖iteratedDeriv n W u‖ ≤ U n * R := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le (logMeshWindow_smooth m) hRad u
        (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
      dsimp only [U]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ i m u) (Nat.cast_nonneg _))
        ((radialMeshRadius_iteratedDeriv_norm _ u).trans hRU) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hK _))
    have hF : ContDiff ℝ ∞ (D t 0) := physicalTrace_logChain_contDiff (hDiff t ht)
    have hEq : radialMeshNormalizedProfile m (L t) (F t) = fun y => W y • D t 0 y := by
      funext y
      rw [hZero t ht]
      rfl
    have hN : ContDiff ℝ ∞ (radialMeshNormalizedProfile m (L t) (F t)) := hEq ▸ hW.smul hF
    have hNB (n : ℕ) : ‖iteratedDeriv n (radialMeshNormalizedProfile m (L t) (F t)) u‖ ≤ V n * R := by
      rw [hEq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_smul_le hW hF u (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
      dsimp only [V]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, physicalTrace_logChain_iteratedDeriv (hDiff t ht)]
      calc
        _ ≤ (n.choose i : ℝ) * (U i * R) * B (n-i) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hWB i) (Nat.cast_nonneg _))
            (hBound _ t ht u) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hU _) hR.le))
        _ = _ := by ring
    have hP : ContDiff ℝ ∞ (radialMeshPlacedProfile a x) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hRad))).cexp
    change ‖iteratedDeriv p (fun y => radialMeshNormalizedProfile m (L t) (F t) y *
      radialMeshPlacedProfile a x y) u‖ ≤ _
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le hN hP u (by simp : (p : ℕ∞ω) ≤ ∞)).trans ?_
    dsimp only [C]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ p := by simpa using hi
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc
      _ ≤ (p.choose i : ℝ) * (V i * R) * (((p-i).factorial : ℝ) * S ^ (p-i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hNB i) (Nat.cast_nonneg _))
          (physicalTrace_placedPhase_iteratedDeriv _ a x u hS hSS) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hV _) hR.le))
      _ ≤ _ := by
        rw [show (p.choose i : ℝ) * (V i * R) * ((p-i).factorial * S ^ (p-i)) =
          ((p.choose i : ℝ) * V i * (p-i).factorial) * R * S ^ (p-i) by ring]
        apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (Nat.sub_le _ _))
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hV _)) (Nat.cast_nonneg _)) hR.le
  · rw [physicalTrace_placedWindow_log_zero (lt_of_not_ge hu), norm_zero]
    exact mul_nonneg (mul_nonneg hC (logMeshWindowRadius_pos _).le) (pow_nonneg (by linarith) _)

end QG.Scalar.Geometry
