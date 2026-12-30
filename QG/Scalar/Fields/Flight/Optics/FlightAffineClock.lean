import QG.Scalar.Measurements.NullFaces.Flux.StationProbeRegular
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Pull the first and sixth derivatives of a radial probe to the affine cut. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open private lowCut_integral_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra
open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

set_option autoImplicit false

/-- The smooth inverse of the signed clock supplies one derivative bound
on the closed affine interval, uniform over the input radial probes. -/
theorem flight_affine_clock {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∃ K ≥ (0:ℝ), ∀ {g : ℝ → ℝ} {A : ℝ}, 0 ≤ A →
      (∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 g r ∧
        ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m g r| ≤ A) →
        ∃ f : ℝ → ℝ, (∀ r ∈ Icc 0 D.rim, f (D.affine r) = g r) ∧
          ∀ t ∈ Icc 0 D.B, ContDiffAt ℝ 6 f t ∧
            |deriv f t| ≤ K*A ∧ |iteratedDeriv 5 (deriv f) t| ≤ K*A := by
  intro D
  obtain ⟨l, hl, u, hu, hStrip⟩ := seedUpper_signedInterval P.open_s P.rim_pos P.arc
  let I := Ioo l u
  have hCore : Icc 0 D.rim ⊆ I := fun _ hr => ⟨hl.trans_le hr.1, hr.2.trans_lt hu⟩
  have hK : ContDiffOn ℝ ∞ (fun r => D.k (0,r)) P.S :=
    P.fields.smooth.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨P.zero_u, hr⟩)
  have hD (r : ℝ) (hr : r ∈ I) : HasDerivAt D.affine (D.k (0,r)) r :=
    (seedDiamond_integralClock P.open_s P.convex_s P.zero_u P.rim_pos P.arc
      P.fields.smooth.1 P.fields.k_pos).2.2.2 r (hStrip hr)
  have hKpos (r : ℝ) (hr : r ∈ I) : 0 < D.k (0,r) :=
    P.fields.k_pos (0,r) ⟨P.zero_u, hStrip hr⟩
  have hAff (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 6 D.affine r :=
    ((lowCut_integral_smooth P.rim_pos
      (fun s hs => hK.contDiffAt (P.open_s.mem_nhds (P.arc hs))) r hr).1).of_le (by simp)
  have hMono : StrictMonoOn D.affine I := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo l u)
      (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
    intro r hr
    rw [(hD r (interior_subset hr)).deriv]
    exact hKpos r (interior_subset hr)
  let ρ := Function.invFunOn D.affine I
  have hLeft : LeftInvOn ρ D.affine I := hMono.injOn.leftInvOn_invFunOn
  have hSix : (6 : ℕ∞ω) ≠ 0 := by decide
  have hInv (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 6 ρ (D.affine r) := by
    let B := ((hAff r hr).hasStrictDerivAt' (hD r (hCore hr)) hSix).hasStrictFDerivAt_equiv
      (hKpos r (hCore hr)).ne'
    have hNear : ∀ᶠ s in 𝓝 r, ρ (D.affine s) = s :=
      (isOpen_Ioo.eventually_mem (hCore hr)).mono fun _ hs => hLeft hs
    have hSame : ρ =ᶠ[𝓝 (D.affine r)] (hAff r hr).localInverse B.hasFDerivAt hSix :=
      B.localInverse_unique hNear
    exact ((hAff r hr).to_localInverse B.hasFDerivAt hSix).congr_of_eventuallyEq hSame
  have hρ (t : ℝ) (ht : t ∈ Icc 0 D.B) : ContDiffAt ℝ 6 ρ t := by
    obtain ⟨r, hr, rfl⟩ := (faceAffine_image D).symm ▸ ht
    exact hInv r hr
  have hMap : MapsTo ρ (Icc 0 D.B) (Icc 0 D.rim) := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := (faceAffine_image D).symm ▸ ht
    rw [hLeft (hCore hr)]
    exact hr
  have hρOn : ContDiffOn ℝ 6 ρ (Icc 0 D.B) := fun t ht => (hρ t ht).contDiffWithinAt
  have hDiffR : UniqueDiffOn ℝ (Icc 0 D.rim) := uniqueDiffOn_Icc P.rim_pos
  have hDiffB := uniqueDiffOn_Icc D.regular.2.2.2.2.2.2.1
  have hContinuous (i : Fin 7) :
      ContinuousOn (iteratedFDerivWithin ℝ i.val ρ (Icc 0 D.B)) (Icc 0 D.B) :=
    hρOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hDiffB
  choose B hBound using fun i => isCompact_Icc.exists_bound_of_continuousOn (hContinuous i)
  let M : ℝ := 1 + ∑ i : Fin 7, max 0 (B i)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hInner (t : ℝ) (ht : t ∈ Icc 0 D.B) (m : ℕ) (hm₀ : 1 ≤ m) (hm : m ≤ 6) :
      ‖iteratedFDerivWithin ℝ m ρ (Icc 0 D.B) t‖ ≤ M ^ m := by
    let i : Fin 7 := ⟨m, Nat.lt_succ_of_le hm⟩
    calc
      _ ≤ B i := hBound i t ht
      _ ≤ max 0 (B i) := le_max_right _ _
      _ ≤ ∑ j : Fin 7, max 0 (B j) :=
        Finset.single_le_sum (fun j _ => le_max_left (0:ℝ) (B j)) (Finset.mem_univ i)
      _ ≤ M := le_add_of_nonneg_left zero_le_one
      _ ≤ M ^ m := le_self_pow₀ hM (by omega)
  let K : ℝ := (6 ! : ℝ) * M ^ 6
  refine ⟨K, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _), ?_⟩
  intro g A hA hg
  let f := g ∘ ρ
  have hgOn : ContDiffOn ℝ 6 g (Icc 0 D.rim) := fun r hr => (hg r hr).1.contDiffWithinAt
  have hf (t : ℝ) (ht : t ∈ Icc 0 D.B) : ContDiffAt ℝ 6 f t :=
    (hg _ (hMap ht)).1.comp t (hρ t ht)
  have hJet (m : ℕ) (hm : m ≤ 6) (t : ℝ) (ht : t ∈ Icc 0 D.B) :
      |iteratedDeriv m f t| ≤ K * A := by
    have hOuter (j : ℕ) (hj : j ≤ m) :
        ‖iteratedFDerivWithin ℝ j g (Icc 0 D.rim) (ρ t)‖ ≤ A := by
      have hj6 := hj.trans hm
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hDiffR
        ((hg _ (hMap ht)).1.of_le (by exact_mod_cast hj6)) (hMap ht),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (hg _ (hMap ht)).2 j hj6
    have hComp := norm_iteratedFDerivWithin_comp_le hgOn hρOn (n := m) (by exact_mod_cast hm)
      hDiffR hDiffB hMap ht hOuter (fun j hj₀ hj => hInner t ht j hj₀ (hj.trans hm))
    change ‖iteratedFDerivWithin ℝ m f (Icc 0 D.B) t‖ ≤ _ at hComp
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hDiffB ((hf t ht).of_le (by exact_mod_cast hm)) ht,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hComp
    refine hComp.trans ?_
    calc
      _ ≤ (6 ! : ℝ) * A * M ^ 6 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hm) hA)
          (pow_le_pow_right₀ hM hm) (pow_nonneg hM0 _) (mul_nonneg (Nat.cast_nonneg _) hA)
      _ = _ := by dsimp only [K]; ring
  refine ⟨f, ?_, fun t ht => ⟨hf t ht, ?_, ?_⟩⟩
  · intro r hr
    change g (ρ (D.affine r)) = g r
    rw [hLeft (hCore hr)]
  · simpa only [iteratedDeriv_one] using hJet 1 (by decide) t ht
  · rw [← iteratedDeriv_succ']
    exact hJet 6 le_rfl t ht

end QG.Scalar.Fields
