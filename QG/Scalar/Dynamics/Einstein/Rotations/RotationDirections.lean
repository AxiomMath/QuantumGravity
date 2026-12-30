import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTangent

/-! Strong identity limits on the moving particle directions. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (TangentBound tangentComp)
open QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)

set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem amplitude_dist {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    dist (ampLp u) (ampLp v) = normAmp (u - v) := by
  rw [dist_eq_norm, ← ampLp_sub hu hv, ampLp_norm (amplitude_sub hu hv)]

private theorem tangent_direct_dist {R : Tangent} {K : ℝ} (hR : TangentBound K R)
    {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    dist (ampLp (R.direct u)) (ampLp (R.direct v)) ≤ K * dist (ampLp u) (ampLp v) := by
  rw [amplitude_dist (mapValid R.continuous.1 hu) (mapValid R.continuous.1 hv),
    amplitude_dist hu hv, ← normCongr (mapSub R.continuous.1 hu hv)]
  exact (hR.2 _ (amplitude_sub hu hv)).1

/-- A finite net extends the fixed-label identity limit to every moving
sequence with totally bounded amplitude range. -/
theorem RotationLimit.moving {R : ℕ → Tangent} (h : RotationLimit R)
    {u : ℕ → Amp} (hu : ∀ n, Amplitude (u n))
    (hCompact : TotallyBounded (Set.range fun n => ampLp (u n))) :
    Tendsto (fun n => normAmp ((R n).direct (u n) - u n)) atTop (𝓝 0) := by
  obtain ⟨⟨K,hK⟩,hStrong⟩ := h
  obtain ⟨_,hK₁⟩ := hK.exists
  have hPos : 0 < K + 1 := by linarith only [hK₁.1]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (K + 1)
  obtain ⟨J,hSubset,hFinite,hCover⟩ :=
    Metric.finite_approx_of_totallyBounded hCompact δ (div_pos (half_pos hε) hPos)
  let : Finite J := hFinite
  choose j hj using fun v : J => hSubset v.property
  have hCentres : ∀ᶠ n in atTop, ∀ v : J,
      normAmp ((R n).direct (u (j v)) - u (j v)) < ε / 2 :=
    eventually_all.mpr fun v => (hStrong _ (hu (j v))).eventually_lt_const (half_pos hε)
  filter_upwards [hK,hCentres] with n hBound hCentres
  obtain ⟨v,hv,hNear⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_range_self n))
  let m := j ⟨v,hv⟩
  have hRep : ampLp (u m) = v := hj ⟨v,hv⟩
  have hDist : dist (ampLp (u n)) (ampLp (u m)) < δ := by
    rw [hRep]
    exact Metric.mem_ball.mp hNear
  have hWeighted : (K + 1) * dist (ampLp (u n)) (ampLp (u m)) < ε / 2 := calc
    _ < (K + 1) * δ := mul_lt_mul_of_pos_left hDist hPos
    _ = _ := by
      change (K + 1) * ((ε / 2) / (K + 1)) = _
      rw [mul_comm (K + 1), div_mul_cancel₀ _ hPos.ne']
  have hLipschitz := tangent_direct_dist hBound (hu n) (hu m)
  have hTriangle := dist_triangle4_right (ampLp ((R n).direct (u n))) (ampLp (u n))
    (ampLp ((R n).direct (u m))) (ampLp (u m))
  have hCentre : normAmp ((R n).direct (u m) - u m) < ε / 2 := hCentres ⟨v,hv⟩
  rw [amplitude_dist (mapValid (R n).continuous.1 (hu m)) (hu m)] at hTriangle
  have hNonneg : 0 ≤ normAmp ((R n).direct (u n) - u n) := Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg,
    ← amplitude_dist (mapValid (R n).continuous.1 (hu n)) (hu n)]
  linarith only [hTriangle,hLipschitz,hCentre,hWeighted]

/-- Rotations converging to the identity can be inserted on either
side of the forward particle comparison on the precompact directions. -/
theorem ParticleDirections.rotation {c : Constants} {T : History → Tangent} {k : ℕ → History}
    {i : ℕ} {A W B R V : ℕ → Tangent} (h : ParticleDirections c T k i A W B)
    (hR : RotationLimit R) (hV : RotationLimit V)
    (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    (hCompact : ∀ f, Probe c f →
      TotallyBounded (Set.range (fun n => ampLp ((A n).direct (suffixLabel T k i n f)))) ∧
      TotallyBounded (Set.range (fun n => ampLp ((B n).direct (suffixLabel T k (i+1) n f))))) :
    ParticleDirections c T k i (fun n => tangentComp (A n) (R n)) W
      (fun n => tangentComp (B n) (V n)) := by
  intro f hf
  let u (n : ℕ) := (A n).direct (suffixLabel T k i n f)
  let v (n : ℕ) := (B n).direct (suffixLabel T k (i+1) n f)
  have hSuffix (j n : ℕ) : Amplitude (suffixLabel T k j n f) :=
    mapValid (T ((k n).take j)).continuous.1 (mapValid (T (k n)).continuous.2 hf.1)
  have hu (n : ℕ) : Amplitude (u n) := mapValid (A n).continuous.1 (hSuffix i n)
  have hv (n : ℕ) : Amplitude (v n) := mapValid (B n).continuous.1 (hSuffix (i+1) n)
  have hStep : Tendsto (fun n => normAmp ((W n).direct (u n) - v n)) atTop (𝓝 0) := h f hf
  obtain ⟨K,hK⟩ := hW
  have hUpper : Tendsto (fun n => K * normAmp ((R n).direct (u n) - u n) +
      normAmp ((W n).direct (u n) - v n) + normAmp ((V n).direct (v n) - v n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((hR.moving hu (hCompact f hf).1).const_mul K).add hStep).add (hV.moving hv (hCompact f hf).2)
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
  filter_upwards [hK] with n hn
  have hr := mapValid (R n).continuous.1 (hu n)
  have hw := mapValid (W n).continuous.1 (hu n)
  have hwr := mapValid (W n).continuous.1 hr
  have hv' := mapValid (V n).continuous.1 (hv n)
  have hLip := tangent_direct_dist hn hr (hu n)
  rw [amplitude_dist hr (hu n)] at hLip
  have hTriangle := dist_triangle4_right
    (ampLp ((W n).direct ((R n).direct (u n)))) (ampLp ((V n).direct (v n)))
    (ampLp ((W n).direct (u n))) (ampLp (v n))
  rw [amplitude_dist hwr hv', amplitude_dist hv' (hv n), amplitude_dist hw (hv n)] at hTriangle
  exact hTriangle.trans (by linarith only [hLip])

end QG.Scalar.Dynamics.Einstein
