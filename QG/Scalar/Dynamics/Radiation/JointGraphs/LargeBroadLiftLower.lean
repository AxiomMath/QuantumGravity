import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSplit

/-! A band annihilator on the completed field with arbitrary spectators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private split_exp from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A mode supported in the band has a bounded band lift which agrees
with the physical annihilator on the input cut and the adjacent output cut. -/
theorem broad_lift_lower (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {f : Amp} (hf : Amplitude f) (hs : ∀ᵐ k ∂volume, k ∉ V → f k = 0) (n : ℕ) :
    ∃ K : Op (bandSpace c V),
      bandLift c hV K * newtonHitQ n = newtonHitLower n hf ∧
      newtonHitQ n * bandLift c hV K = newtonHitLower (n + 1) hf := by
  let U := bandInclusion c V
  let A := newtonHitLower (n + 1) hf
  let K : Op (bandSpace c V) := U.adjoint.comp (A.comp U)
  let T := bandLift c hV K
  let N := relativeEntry_countBandNumber V hV
  let B := (N.spectral completedSectors).P (Iic (n : ℝ))
  have hPair (g : Amp) : pairAmp f (V.indicator g) = pairAmp f g := by
    apply integral_congr_ae
    filter_upwards [hs] with k hk
    by_cases h : k ∈ V
    · rw [indicator_of_mem h]
    · simp [hk h]
  have hCoherent {g : Amp} (hg : Amplitude g) :
      T (completedSectors.expVec g) = pairAmp f g • B (completedSectors.expVec g) := by
    obtain ⟨ho, hi, hSplit⟩ := split_exp c hV hg
    let z := K (right hV hi)
    have hz : InRegion (base c) V (U z) :=
      InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl z.property) (by simp)
    have hLift : T (join hV ho hi) = join hV ho hz :=
      (split (x := base c) hV).second K (left hV ho) (right hV hi)
    let hy := inRegion_project hi ShellObservable.number (measurableSet_Iic (a := (n : ℝ)))
    have hJoin : B (join hV ho hi) = join hV ho hy :=
      newton_hit_count_join hV ho hi measurableSet_Iic
    change T ((base c).F.expVec g) = _ • B ((base c).F.expVec g)
    rw [hSplit, hLift, hJoin]
    apply eq_of_coherent (x := base c)
    intro a ha
    obtain ⟨hao, hai, hSplitA⟩ := split_exp c hV ha
    have hInner : ⟪(base c).F.expVec (V.indicator a), U z⟫_ℂ =
        ⟪(base c).F.expVec (V.indicator a), A ((base c).F.expVec (V.indicator g))⟫_ℂ := by
      change ⟪right hV hai, U.adjoint (A (U (right hV hi)))⟫_ℂ = _
      exact U.adjoint_inner_right (right hV hai) (A (U (right hV hi)))
    have hgV : Amplitude (V.indicator g) := by
      simpa only [compl_compl] using amplitude_offBand hV.compl hg
    have hAct : A ((base c).F.expVec (V.indicator g)) =
        pairAmp f (V.indicator g) • newtonHitQ n ((base c).F.expVec (V.indicator g)) :=
      newtonHitLower_coherent n hf hgV
    have hInnerAct : ⟪(base c).F.expVec (V.indicator a), U z⟫_ℂ =
        pairAmp f g * ⟪(base c).F.expVec (V.indicator a),
          newtonHitQ n ((base c).F.expVec (V.indicator g))⟫_ℂ := by
      refine hInner.trans ?_
      change ⟪completedSectors.expVec (V.indicator a), A ((base c).F.expVec (V.indicator g))⟫_ℂ =
        pairAmp f g * ⟪completedSectors.expVec (V.indicator a),
          newtonHitQ n ((base c).F.expVec (V.indicator g))⟫_ℂ
      rw [hAct, inner_smul_right, hPair]
    rw [hSplitA]
    refine (join_inner hV hao hai ho hz).trans ?_
    refine (congrArg₂ (· * ·) rfl hInnerAct).trans ?_
    exact (mul_left_comm _ _ _).trans
      ((congrArg (fun w : ℂ => pairAmp f g * w) (join_inner hV hao hai ho hy).symm).trans
        (inner_smul_right _ _ _).symm)
  have hMask (k : ℕ) (v : completedHilbert.E) :
      ∀ᵐ x ∂volume, completedSectors.wave k (B v) x =
        if N.value k x ≤ (n : ℝ) then completedSectors.wave k v x else 0 :=
    N.spectral_event completedSectors _ measurableSet_Iic k v
  have hComm (k : ℕ) : newtonHitQ k * B = B * newtonHitQ k := by
    ext v
    change newtonHitQ k (B v) = B (newtonHitQ k v)
    apply completedSectors.ext
    intro m
    filter_upwards [particleCut_wave completedSectors k m (B v),
      particleCut_wave completedSectors k m v, hMask m (newtonHitQ k v), hMask m v]
      with x hQB hQ hBQ hB
    change completedSectors.wave m (newtonHitQ k (B v)) x = _ at hQB
    change completedSectors.wave m (newtonHitQ k v) x = _ at hQ
    by_cases hm : m ≤ k
    · rw [ite_eq_left hm] at hQB hQ
      rw [hQB, hBQ, hQ, hB]
    · rw [ite_eq_right hm] at hQB hQ
      simp only [hQB, hBQ, hQ, Pi.zero_apply, ite_self]
  have hBQ : B * newtonHitQ n = newtonHitQ n := by
    ext v
    change B (newtonHitQ n v) = newtonHitQ n v
    apply completedSectors.ext
    intro m
    filter_upwards [hMask m (newtonHitQ n v), particleCut_wave completedSectors n m v]
      with x hB hQ
    change completedSectors.wave m (newtonHitQ n v) x = _ at hQ
    rw [hB]
    by_cases hm : m ≤ n
    · have hCount : N.value m x ≤ (m : ℝ) := calc
        _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
          change (∑ i : Fin m, if x i ∈ V then (1 : ℝ) else 0) ≤ _
          apply Finset.sum_le_sum
          intro i _
          change (if x i ∈ V then (1 : ℝ) else 0) ≤ 1
          split <;> norm_num
        _ = _ := by simp
      exact ite_eq_left (hCount.trans (Nat.cast_le.mpr hm))
    · rw [ite_eq_right hm] at hQ
      simp only [hQ, Pi.zero_apply, ite_self]
  have hLocal (k : ℕ) : newtonHitQ k * T = B * newtonHitLower (k + 1) hf := by
    apply onTotal completedSectors.total
    rintro ⟨g, hg⟩
    change newtonHitQ k (T (completedSectors.expVec g)) =
      B (newtonHitLower (k + 1) hf (completedSectors.expVec g))
    rw [hCoherent hg, newtonHitLower_coherent k hf hg, map_smul, map_smul]
    exact congrArg (fun w : completedHilbert.E => pairAmp f g • w)
      (DFunLike.congr_fun (hComm k) _)
  have hLowerCut (k : ℕ) (hk : n ≤ k) :
      newtonHitQ k * newtonHitLower n hf = newtonHitLower n hf := by
    have hRight := newtonHitLower_right (Nat.le_succ_of_le hk) hf
    calc
      _ = newtonHitQ k * (newtonHitLower (k + 1) hf * newtonHitQ n) := by rw [hRight]
      _ = newtonHitLower (k + 1) hf * newtonHitQ n := by
        rw [← mul_assoc, newtonHitLower_left (Nat.lt_succ_self k) hf]
      _ = _ := hRight
  have hBL : B * newtonHitLower n hf = newtonHitLower n hf := calc
    _ = B * (newtonHitQ n * newtonHitLower n hf) := by rw [hLowerCut n le_rfl]
    _ = _ := by rw [← mul_assoc, hBQ, hLowerCut n le_rfl]
  have hInput (k : ℕ) (hk : n ≤ k) :
      newtonHitQ k * (T * newtonHitQ n) = newtonHitQ k * newtonHitLower n hf := by
    rw [← mul_assoc, hLocal k, mul_assoc,
      newtonHitLower_right (Nat.le_succ_of_le hk) hf, hBL, hLowerCut k hk]
  refine ⟨K, ?_, ?_⟩
  · ext v
    change T (newtonHitQ n v) = newtonHitLower n hf v
    apply completedSectors.ext
    intro m
    let k := max n m
    have h := DFunLike.congr_fun (hInput k (le_max_left n m)) v
    change newtonHitQ k (T (newtonHitQ n v)) = newtonHitQ k (newtonHitLower n hf v) at h
    filter_upwards [particleCut_wave completedSectors k m (T (newtonHitQ n v)),
      particleCut_wave completedSectors k m (newtonHitLower n hf v)] with x h₁ h₂
    change completedSectors.wave m (newtonHitQ k (T (newtonHitQ n v))) x = _ at h₁
    change completedSectors.wave m (newtonHitQ k (newtonHitLower n hf v)) x = _ at h₂
    have hx := congrFun (congrArg (completedSectors.wave m) h) x
    have hmk : m ≤ k := le_max_right n m
    rw [ite_eq_left hmk] at h₁ h₂
    simpa only [h₁, h₂] using hx
  · change newtonHitQ n * T = A
    calc
      _ = B * A := hLocal n
      _ = B * (newtonHitQ n * A) := by
        rw [show newtonHitQ n * A = A from newtonHitLower_left (Nat.lt_succ_self n) hf]
      _ = _ := by
        rw [← mul_assoc, hBQ, show newtonHitQ n * A = A from
          newtonHitLower_left (Nat.lt_succ_self n) hf]

end QG.Scalar.Dynamics.Radiation
