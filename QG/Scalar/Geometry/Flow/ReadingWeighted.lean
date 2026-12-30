import QG.Scalar.Geometry.Flow.Duhamel
import QG.Scalar.Geometry.Flow.ReadingCommutator
import QG.Scalar.Geometry.Flow.ReadingVolterra

/-! Weighted homogeneous propagation on the same signed slab as Duhamel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def spatialWordMap : {n : ℕ} → (Fin n → Axis) → Phase →L[ℝ] Phase
  | 0, _ => ContinuousLinearMap.id ℝ Phase
  | _+1, a => scaleAxis (a 0) ∘L spatialWordMap (Fin.tail a)

private theorem spatialWordMap_coordinates {n : ℕ} (a : Fin n → Axis) (m : ℕ)
    {y : Amp} (hy : SmoothEnergy y) :
    spatialWordMap a (coordinates (m+n) y) = coordinates m (spatialWord a y) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change scaleAxis (a 0) (spatialWordMap (Fin.tail a) (coordinates (m+(n+1)) y)) = _
    rw [show m+(n+1) = m+1+n by omega, ih (Fin.tail a) (m+1)]
    exact (coordinates_spatialAxis (smooth_spatialWord hy (Fin.tail a) (m+1)) (a 0)).symm

private theorem spatialWord_continuousOn {P : Type} [TopologicalSpace P] {S : Set P}
    {v : P → Amp} {n : ℕ} (a : Fin n → Axis) (m : ℕ)
    (hv : ∀ p ∈ S, SmoothEnergy (v p))
    (hc : ContinuousOn (coordinates (m+n) ∘ v) S) :
    ContinuousOn (fun p => coordinates m (spatialWord a (v p))) S :=
  ((spatialWordMap a).continuous.comp_continuousOn hc).congr
    (fun p hp => (spatialWordMap_coordinates a m (hv p hp)).symm)

private theorem spatialWord_hasDerivAt {v : ℝ → Amp} {w : Amp} {t : ℝ}
    (hv : ∀ᶠ s in 𝓝 t, SmoothEnergy (v s)) (hw : SmoothEnergy w)
    {n : ℕ} (a : Fin n → Axis) (m : ℕ)
    (hd : HasDerivAt (coordinates (m+n) ∘ v) (coordinates (m+n) w) t) :
    HasDerivAt (fun s => coordinates m (spatialWord a (v s)))
      (coordinates m (spatialWord a w)) t := by
  have h := (spatialWordMap a).hasFDerivAt.comp_hasDerivAt t hd
  rw [spatialWordMap_coordinates a m hw] at h
  exact h.congr_of_eventuallyEq (hv.mono fun _ hs => (spatialWordMap_coordinates a m hs).symm)

private theorem smooth_vectorField {y : Amp} (hy : SmoothEnergy y) :
    SmoothEnergy (vectorField y) :=
  fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hy (m+1))).1)).1

private theorem vectorField_sub_reading (u v : Amp) :
    vectorField (u-v) = vectorField u - vectorField v := by
  funext k i
  simp only [vectorField, Pi.sub_apply, mul_sub]

end QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

variable {c : Constants} {F : EinsteinFlow c} {d K δ T : ℝ} {x : Amp}

def weightedGrowth (m : ℕ) (K C T : ℝ) : ℝ :=
  let D := Real.sqrt (Fintype.card Component)
  let A := 4 ^ m * D * K
  A * Real.exp (A * D * C * T)

/-- A no-loss spatial commutator bound yields weighted propagation for
the actual homogeneous tangent on the common signed slab. -/
theorem weighted_bound_of_commutator (W : F.TangentWindow d K)
    (hδ : δ ∈ Ioc 0 d) (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ)
    (hT : 4*T < F.time / δ) (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hcom : ∀ s, |s| < T → ∀ {v : Amp}, SmoothEnergy v →
      ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
      normAmp (vectorField (F.gradient.linearizedWordRemainder a (F.flow x s) v)) ≤
        C * xNorm n v) :
    ∀ {w : Amp}, SmoothEnergy w → ∀ t, |t| < T →
      xNorm m (F.tangent x w t) ≤ weightedGrowth m K C T * xNorm m w := by
  let D := Real.sqrt (Fintype.card Component)
  let A := 4 ^ m * D * K
  let E := A * D * C
  have hK : 0 ≤ K := zero_le_one.trans W.bound
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) hD) hK
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hA hD) hC
  intro w hw t ht
  let O := Ioo (-T) T
  let v := F.tangent x w
  let f (s : ℝ) := xNorm m (v s)
  have hT₀ : 0 < T := (abs_nonneg t).trans_lt ht
  have hTime : T < F.time / δ := by linarith
  have htime (s : ℝ) (hs : s ∈ O) : |s| ≤ F.time / δ :=
    ((abs_lt.mpr hs).trans hTime).le
  have hi := W.interval hδ hx hb
  have hv (s : ℝ) (hs : s ∈ O) := hi.equation w hw s (htime s hs)
  have hy (s : ℝ) (hs : s ∈ O) : inBall F.gradient.radius (F.flow x s) ∧ SmoothEnergy (F.flow x s) := by
    obtain ⟨hh, hs, _⟩ := hi.solved.2 s (abs_le.mp (htime s hs))
    exact ⟨⟨hh.1, hh.2.trans_le F.subset⟩, hs⟩
  have cv (j : ℕ) : ContinuousOn (coordinates j ∘ v) O :=
    fun s hs => ((hv s hs).2 j).continuousAt.continuousWithinAt
  have cy (j : ℕ) : ContinuousOn (coordinates j ∘ F.flow x) O :=
    fun s hs => (solves_coordinates_hasDerivAt hi.solved j s
      (abs_le.mp (htime s hs))).continuousAt.continuousWithinAt
  have hf : ContinuousOn f O := by
    have key (s : ℝ) (hs : s ∈ O) : phaseXTwo (coordinates m (v s)) = f s := by
      rw [phaseXTwo, ← xNorm_sq ((hv s hs).1 m), Real.sqrt_sq (xNorm_nonneg _ _)]
    exact (phaseXTwo_continuous.comp_continuousOn (cv m)).congr (fun s hs => (key s hs).symm)
  have hVol (r : ℝ) (hr : r ∈ O) : f r ≤ A * xNorm m w + E * |∫ s in (0:ℝ)..r, f s| := by
    have h0 : (0 : ℝ) ∈ O := abs_lt.mp (abs_zero.le.trans_lt hT₀)
    have hsub : uIcc 0 r ⊆ O := ordConnected_Ioo.uIcc_subset h0 hr
    have hword (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :
        X 0 (spatialWord a (v r)) ∧ normAmp (spatialWord a (v r)) ≤
          D * (K * xNorm m w + K * D * C * |∫ s in (0:ℝ)..r, f s|) := by
      let V (s : ℝ) := spatialWord a (v s)
      let B (s : ℝ) := vectorField (F.gradient.linearizedWordRemainder a (F.flow x s) (v s))
      let vel (s : ℝ) := vectorField (F.gradient.linearization (F.flow x s) (v s))
      let velV (s : ℝ) := vectorField (F.gradient.linearization (F.flow x s) (V s))
      have hvS (s : ℝ) (hs : s ∈ O) : SmoothEnergy (V s) := smooth_spatialWord (hv s hs).1 a
      have hBS (s : ℝ) (hs : s ∈ O) : SmoothEnergy (B s) :=
        smooth_vectorField (F.gradient.linearizedWordRemainder_smooth a (hy s hs).1 (hy s hs).2 (hv s hs).1)
      have hvelS (s : ℝ) (hs : s ∈ O) : SmoothEnergy (vel s) :=
        smooth_vectorField (F.gradient.linearization_smoothEnergy (hy s hs).1 (hy s hs).2 (hv s hs).1)
      have hvelVS (s : ℝ) (hs : s ∈ O) : SmoothEnergy (velV s) :=
        smooth_vectorField (F.gradient.linearization_smoothEnergy (hy s hs).1 (hy s hs).2 (hvS s hs))
      have hsplit (s : ℝ) : B s = spatialWord a (vel s) - velV s := by
        simp only [B, vel, velV, V, PhaseGradient.linearizedWordRemainder, vectorField_sub_reading,
          spatialWord_vectorField]
      have cV (j : ℕ) : ContinuousOn (coordinates j ∘ V) O :=
        spatialWord_continuousOn a j (fun s hs => (hv s hs).1) (cv (j+n))
      have cvel (j : ℕ) : ContinuousOn (coordinates j ∘ vel) O :=
        (F.gradient.contDiffOn_linearized_velocity (l := 0) hy (fun s hs => (hv s hs).1)
          (fun k => contDiffOn_zero.mpr (cy k)) (fun k => contDiffOn_zero.mpr (cv k)) j).continuousOn
      have cvelV (j : ℕ) : ContinuousOn (coordinates j ∘ velV) O :=
        (F.gradient.contDiffOn_linearized_velocity (l := 0) hy hvS
          (fun k => contDiffOn_zero.mpr (cy k)) (fun k => contDiffOn_zero.mpr (cV k)) j).continuousOn
      have cB (j : ℕ) : ContinuousOn (coordinates j ∘ B) O := by
        apply ((spatialWord_continuousOn a j hvelS (cvel (j+n))).sub (cvelV j)).congr
        intro s hs
        change coordinates j (B s) = coordinates j (spatialWord a (vel s)) - coordinates j (velV s)
        rw [hsplit, coordinates_sub (smooth_spatialWord (hvelS s hs) a j) (hvelVS s hs j)]
      have hd (s : ℝ) (hs : |s| < T) (j : ℕ) : HasDerivAt (coordinates j ∘ V)
          (coordinates j (velV s) + coordinates j (B s)) s := by
        have hsO : s ∈ O := abs_lt.mp hs
        have hnbr : ∀ᶠ q in 𝓝 s, SmoothEnergy (v q) :=
          have hN : ∀ᶠ q in 𝓝 s, q ∈ O := isOpen_Ioo.mem_nhds hsO
          hN.mono fun q hq => (hv q hq).1
        have h' := spatialWord_hasDerivAt hnbr (hvelS s hsO) a j ((hv s hsO).2 (j+n))
        have he : coordinates j (velV s) + coordinates j (B s) =
            coordinates j (spatialWord a (vel s)) := by
          rw [hsplit, coordinates_sub (smooth_spatialWord (hvelS s hsO) a j) (hvelVS s hsO j)]
          abel
        rw [he]
        exact h'
      have hEq := W.duhamel hδ hx hb hT hg (abs_lt.mpr hr)
        (fun s hs => hvS s (abs_lt.mp hs)) (fun s hs => hBS s (abs_lt.mp hs)) cB hd 0
      have hInit := spatialWord_ae_congr a (hi.initial w hw)
      have hV0 := hvS 0 h0
      have hInitB : ‖coordinates 0 (F.tangent x (V 0) r)‖ ≤ K * xNorm m w := by
        have hh := hi.equation (V 0) hV0 r (htime r hr)
        refine (coordinates_norm_le_xNorm (hh.1 0)).trans ?_
        rw [xNorm_zero_eq_normAmp]
        refine (hi.bound (V 0) hV0 r (htime r hr)).trans ?_
        apply mul_le_mul_of_nonneg_left _ hK
        rw [normAmp_ae_congr hInit]
        exact spatialWord_norm_le hw hn a
      have hI : IntervalIntegrable (fun s => (K * D * C) * f s) volume 0 r :=
        ((continuousOn_const.mul hf).mono hsub).intervalIntegrable
      have hBd : ∀ᵐ s ∂volume.restrict (uIoc 0 r),
          ‖coordinates 0 (F.tangent (F.flow x s) (B s) (r-s))‖ ≤ (K * D * C) * f s := by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        have hsO := hsub (uIoc_subset_uIcc hs)
        have hsT : |s| < T := abs_lt.mpr hsO
        have H := W.at_date hδ hx hb hT hg hsT.le
        have hrs : |r-s| ≤ F.time / δ :=
          (abs_sub _ _).trans (by linarith only [abs_lt.mpr hr, hsT, hT, hT₀])
        have hSm := hBS s hsO
        refine (coordinates_norm_le_xNorm ((H.equation _ hSm _ hrs).1 0)).trans ?_
        rw [xNorm_zero_eq_normAmp]
        have hB' := hcom s hsT (hv s hsO).1 hn a
        have hF : xNorm n (v s) ≤ f s := (lower_X hn ((hv s hsO).1 m)).2
        calc
          _ ≤ K * normAmp (B s) := H.bound _ hSm _ hrs
          _ ≤ K * (C * f s) := mul_le_mul_of_nonneg_left
            (hB'.trans (mul_le_mul_of_nonneg_left hF hC)) hK
          _ ≤ (K * D * C) * f s := by
            have hD₁ : 1 ≤ D := by
              apply Real.one_le_sqrt.mpr
              exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card Component))
            have hp : 0 ≤ K * C * f s := mul_nonneg (mul_nonneg hK hC) (xNorm_nonneg _ _)
            calc
              _ = 1 * (K * C * f s) := by ring
              _ ≤ D * (K * C * f s) := mul_le_mul_of_nonneg_right hD₁ hp
              _ = _ := by ring
      have hInt := intervalIntegral.norm_integral_le_abs_of_norm_le hBd hI
      rw [intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg hK hD) hC)] at hInt
      refine ⟨hvS r hr 0, ?_⟩
      rw [← xNorm_zero_eq_normAmp]
      refine (xNorm_le_coordinates (hvS r hr 0)).trans ?_
      change D * ‖coordinates 0 (V r)‖ ≤ _
      rw [hEq]
      exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hInitB hInt)) hD
    have hfB := (xNorm_bound_of_spatialWord m hword).2
    change f r ≤ _ at hfB
    exact hfB.trans_eq (by dsimp only [A, E]; ring)
  have hV := volterra_bound_signed
    (mul_nonneg hA (xNorm_nonneg m w)) hE (fun s _ => xNorm_nonneg _ _) hf hVol ht
  change f t ≤ _
  calc
    _ ≤ (A * xNorm m w) * Real.exp (E * |t|) := hV
    _ ≤ (A * xNorm m w) * Real.exp (E * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hE))
        (mul_nonneg hA (xNorm_nonneg _ _))
    _ = _ := by change _ = A * Real.exp (E * T) * xNorm m w; ring

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
