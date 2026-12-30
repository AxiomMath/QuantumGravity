import QG.Scalar.Dynamics.Radiation.Counting.FittedReturn
import QG.Scalar.Fields.Returns.Laws.ReturnSecondVariation
import QG.Scalar.Geometry.Flow.TangentAmplitude

/-! Compare the fitted endpoint jet with the canonical closing history. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (freeSpace x_sub)
open QG.Canonical.BH.RegularFlow (coordinates)
open private freeEndpoint freeEndpoint_smooth freeEndpoint_toEnergy
  from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private normAmp_ae_eq amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private endpoint_weighted_sub from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History} {r : Amp}

private theorem second_bound_on_signed_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {b C : ℝ}
    (hC : 0 ≤ C) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0)
    (hf : ∀ t ∈ uIcc 0 b, DifferentiableAt ℝ f t)
    (hdf : ∀ t ∈ uIcc 0 b, DifferentiableAt ℝ (deriv f) t)
    (h₂ : ∀ t ∈ uIcc 0 b, ‖deriv (deriv f) t‖ ≤ C) :
    ‖f b‖ ≤ b ^ 2 * C := by
  have hconv := convex_uIcc (𝕜 := ℝ) (0 : ℝ) b
  have hD (t : ℝ) (ht : t ∈ uIcc 0 b) : ‖deriv f t‖ ≤ C * ‖b‖ := by
    have h := hconv.norm_image_sub_le_of_norm_deriv_le hdf h₂ (left_mem_uIcc (a := 0)) ht
    rw [h₁,sub_zero,sub_zero] at h
    have ht' : t ∈ segment ℝ 0 b := by rwa [segment_eq_uIcc]
    have hNorm : ‖t‖ ≤ ‖b‖ := by simpa only [sub_zero] using norm_sub_le_of_mem_segment ht'
    exact h.trans (mul_le_mul_of_nonneg_left hNorm hC)
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hf hD left_mem_uIcc right_mem_uIcc
  calc
    ‖f b‖ ≤ C * ‖b‖ * ‖b‖ := by simpa only [h₀,sub_zero] using h
    _ = b ^ 2 * C := by rw [mul_assoc,← pow_two,Real.norm_eq_abs,sq_abs,mul_comm]

private theorem centre_bound_congr {u v : Amp} (m : ℕ) {R : ℝ} (huv : u =ᵐ[volume] v)
    (h : Amplitude (toAmp c u) ∧ X m u ∧ normAmp (toAmp c u) + xNorm m u ≤ R) :
    Amplitude (toAmp c v) ∧ X m v ∧ normAmp (toAmp c v) + xNorm m v ≤ R := by
  have ha : toAmp c u =ᵐ[volume] toAmp c v := huv.mono fun k hk => by simp only [toAmp,weightedAmp,hk]
  have he : xWeight m u =ᵐ[volume] xWeight m v :=
    huv.mono fun k hk => by simp only [xWeight,weightedAmp,hk]
  exact ⟨amplitude_of_ae_eq h.1 ha, amplitude_of_ae_eq h.2.1 he, by
    simpa only [xNorm, ← normAmp_ae_eq ha, ← normAmp_ae_eq he] using h.2.2⟩

/-- The canonical cubic estimate also holds at zero strength. -/
theorem closing_canonical_remainder (hr : Canonical.ReturnWave e d r) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
      let δ := Canonical.follow e (scaled t d) - t ^ 2 • toEnergy c r
      Amplitude (toAmp c δ) ∧ X m δ ∧ normAmp (toAmp c δ) + xNorm m δ ≤ C * |t| ^ 3 := by
  obtain ⟨C,hC⟩ := hr.2.2 m
  obtain ⟨_,_,_,_,hZero⟩ := scaled_history_smooth e d
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hC] with t ht
  by_cases h : t = 0
  · subst t
    have hZero' : (0 : Amp) =ᵐ[volume]
        Canonical.follow e (scaled 0 d) - (0 : ℝ)^2 • toEnergy c r := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_smul,sub_zero] using hZero.symm
    apply centre_bound_congr (c := c) m hZero'
    simp only [toAmp_zero,normAmp_zero,xNorm_zero,add_zero,abs_zero,zero_pow
      (by decide : (3 : ℕ) ≠ 0),mul_zero,le_refl]
    exact ⟨zero_amplitude,x_zero m,trivial⟩
  · obtain ⟨_,ha,he,hR⟩ := ht h
    exact ⟨ha,he,hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

private theorem centre_sub_bound (m : ℕ) {u v : Amp} {A B : ℝ}
    (hu : Amplitude (toAmp c u) ∧ X m u ∧ normAmp (toAmp c u) + xNorm m u ≤ A)
    (hv : Amplitude (toAmp c v) ∧ X m v ∧ normAmp (toAmp c v) + xNorm m v ≤ B) :
    Amplitude (toAmp c (u-v)) ∧ X m (u-v) ∧
      normAmp (toAmp c (u-v)) + xNorm m (u-v) ≤ A+B := by
  rw [toAmp_sub_eq]
  have ha := amplitude_sub hu.1 hv.1
  have he := x_sub hu.2.1 hv.2.1
  refine ⟨ha, he, ?_⟩
  have hA := norm_sub_le (ampLp (toAmp c u)) (ampLp (toAmp c v))
  rw [← ampLp_sub hu.1 hv.1, ampLp_norm ha, ampLp_norm hu.1, ampLp_norm hv.1] at hA
  have hE := norm_sub_le (ampLp (xWeight m u)) (ampLp (xWeight m v))
  have hWeight : xWeight m (u-v) = xWeight m u - xWeight m v := endpoint_weighted_sub _ _ _
  rw [← ampLp_sub hu.2.1 hv.2.1, ← hWeight, ampLp_norm he, ampLp_norm hu.2.1,
    ampLp_norm hv.2.1] at hE
  change xNorm m (u-v) ≤ xNorm m u + xNorm m v at hE
  linarith [hu.2.2,hv.2.2]

/-- A closing list has zero linear output. Its physical fitted endpoint has the
canonical quadratic coefficient when the segment derivative estimate or the
broad two-jet expansion holds in the amplitude and weighted energy norms. -/
theorem fittedReturn_of_closing_jets
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    {G : Canonical.BH.RegularFlow.Phase → Canonical.BH.RegularFlow.Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (out : ℕ → ℝ → Amp) (small : Set ℕ)
    (q : Amp) (hq : SmoothEnergy q)
    (hCoeff : coordinates 0 q = (2 : ℝ)⁻¹ • followSecondVariation G c d 0 0)
    (frame : ℕ → Canonical.BH.RegularFlow.Phase → Amp) (hFrame : ∀ n, frame n 0 = 0)
    (hSmooth : ∀ n, SmoothEnergy (out n (b n)))
    (hSmall : ∀ m : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      n ∈ small →
        let δ (t : ℝ) := out n t - t ^ 2 • q
        let V (t : ℝ) := (ampLp (toAmp c (δ t)), ampLp (xWeight m (δ t)))
        V 0 = 0 ∧ deriv V 0 = 0 ∧ ∀ t ∈ uIcc 0 (b n),
          Amplitude (toAmp c (δ t)) ∧ X m (δ t) ∧
          DifferentiableAt ℝ V t ∧ DifferentiableAt ℝ (deriv V) t ∧
          ‖deriv (deriv V) t‖ ≤ ε n)
    (hBroad : ∀ m : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      n ∉ small →
        let z := ((dated d).map (fun a => freeFlight a.2 (energyData c a.1))).sum
        let δ := out n (b n) - (b n • z + b n ^ 2 • (q + frame n (coordinates 0 z)))
        Amplitude (toAmp c δ) ∧ X m δ ∧ normAmp (toAmp c δ) + xNorm m δ ≤ b n ^ 2 * ε n) :
    FittedReturn e d b (fun n => out n (b n)) := by
  have hqEq : q =ᵐ[volume] toEnergy c r := by
    apply Canonical.SmallBranch.ae_eq_of_coordinates_eq (hq 0) (hr.2.1 0)
    rw [hCoeff, closing_returnWave_coefficient e hd hr,
      scaled_history_second_variation e hG hGeq hGid]
  have hFree : freeEndpoint c d =ᵐ[volume] 0 := by
    rw [freeEndpoint_toEnergy]
    filter_upwards [hd.2] with k hk
    simp [toEnergy,weightedAmp,hk]
  have hFreeCoord : coordinates 0 (freeEndpoint c d) = 0 := by
    rw [Canonical.SmallBranch.coordinates_congr (freeEndpoint_smooth c d 0) (x_zero 0) hFree,
      coordinates_zero]
  refine ⟨hSmooth, fun m => ?_⟩
  obtain ⟨εS,hεS,hSmall⟩ := hSmall m
  obtain ⟨εB,hεB,hBroad⟩ := hBroad m
  obtain ⟨C,_,hCanonical⟩ := closing_canonical_remainder hr m
  refine ⟨fun n => 2 * |εS n| + |εB n| + C * |b n|, ?_, ?_⟩
  · simpa only [abs_zero,mul_zero,add_zero] using
      (((hεS.abs.const_mul 2).add hεB.abs).add (hb.abs.const_mul C))
  filter_upwards [hSmall,hBroad,hb.eventually hCanonical] with n hSmall hBroad hCan
  let u := out n (b n) - b n ^ 2 • toEnergy c r
  let v := Canonical.follow e (scaled (b n) d) - b n ^ 2 • toEnergy c r
  have hU : Amplitude (toAmp c u) ∧ X m u ∧
      normAmp (toAmp c u) + xNorm m u ≤ b n ^ 2 * (2 * |εS n| + |εB n|) := by
    by_cases hn : n ∈ small
    · obtain ⟨h₀,h₁,hD⟩ := hSmall hn
      have hV := second_bound_on_signed_segment (abs_nonneg (εS n)) h₀ h₁
        (fun t ht => (hD t ht).2.2.1) (fun t ht => (hD t ht).2.2.2.1)
        (fun t ht => (hD t ht).2.2.2.2.trans (le_abs_self _))
      obtain ⟨ha,he,_,_,_⟩ := hD (b n) right_mem_uIcc
      have hA := (norm_fst_le _).trans hV
      have hE := (norm_snd_le _).trans hV
      rw [ampLp_norm ha] at hA
      rw [ampLp_norm he] at hE
      have hδ : out n (b n) - b n ^ 2 • q =ᵐ[volume] u :=
        hqEq.mono fun k hk => by simp only [u, Pi.sub_apply, Pi.smul_apply, hk]
      refine centre_bound_congr m hδ ⟨ha,he,?_⟩
      change normAmp (toAmp c (out n (b n) - b n ^ 2 • q)) +
        normAmp (xWeight m (out n (b n) - b n ^ 2 • q)) ≤ _
      calc
        _ ≤ b n ^ 2 * |εS n| + b n ^ 2 * |εS n| := add_le_add hA hE
        _ ≤ _ := by
          rw [mul_add, two_mul, mul_add]
          exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    · obtain ⟨ha,he,hR⟩ := hBroad hn
      let z := freeEndpoint c d
      have hδ : out n (b n) - (b n • z + b n ^ 2 • (q + frame n (coordinates 0 z)))
          =ᵐ[volume] u := by
        rw [show coordinates 0 z = 0 from hFreeCoord,hFrame,add_zero]
        filter_upwards [hFree,hqEq] with k hz hqk
        simp only [u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hqk, show z k = 0 from hz,
          smul_zero,zero_add]
      exact centre_bound_congr m hδ ⟨ha,he,hR.trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (le_add_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _)))) (sq_nonneg _))⟩
  have hCan' : Amplitude (toAmp c v) ∧ X m v ∧
      normAmp (toAmp c v) + xNorm m v ≤ b n ^ 2 * (C * |b n|) := by
    refine ⟨hCan.1,hCan.2.1,hCan.2.2.trans_eq ?_⟩
    rw [pow_succ,sq_abs]
    ring
  have hBound := centre_sub_bound m hU hCan'
  have hDiff : u - v = out n (b n) - Canonical.follow e (scaled (b n) d) := by
    dsimp only [u,v]
    abel
  rw [hDiff, ← mul_add] at hBound
  exact hBound

end QG.Scalar.Dynamics.Radiation
