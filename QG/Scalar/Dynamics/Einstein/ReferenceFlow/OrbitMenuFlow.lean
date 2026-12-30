import QG.Approximation.Symbols.MetricTests
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuStability

/-! Total boundedness of endpoints of a family of signed finite flows. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.BH.RegularFlow
open private weakHilbert
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The endpoint range of signed curves of one finite Hamiltonian is totally
bounded whenever the entrance range is, with uniform bounds on the arcs. -/
theorem orbit_menu_flow {ι : Type} {r d D V τ : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hV : 0 ≤ V) (hτ : 0 ≤ τ)
    {f : ↥freeSpace → ℝ} (jets : OrbitTrackingJets r D f)
    {y : ι → ℝ → Amp} {T s : ι → ℝ}
    (hDate : ∀ i, |s i| ≤ T i) (hTime : ∀ i, T i ≤ τ)
    (hArc : ∀ i t, |t| ≤ T i → SmoothEnergy (y i t) ∧ xNorm 6 (y i t) ≤ r/2 ∧
      ∃ g : Amp, SmoothEnergy g ∧
        newtonPoint g = newtonPoint (y i t) + newtonGradient f (newtonPoint (y i t)) ∧
        HasDerivAt (newtonPoint ∘ y i) (newtonPoint (vectorField g)) t)
    (hFloor : ∀ i t, |t| ≤ T i → d ≤ normAmp (y i t))
    (hSpeed : ∀ i t, |t| ≤ T i → ‖deriv (newtonPoint ∘ y i) t‖ ≤ V)
    (hEntrance : TotallyBounded (range fun i => ampLp (y i 0))) :
    TotallyBounded (range fun i => ampLp (y i (s i))) := by
  let paired (i : ι) := (ampLp (y i 0), s i)
  let endpoint (i : ι) := ampLp (y i (s i))
  let C := ‖weakHilbert‖ * V
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg weakHilbert) hV
  have hZero (i : ι) : |(0 : ℝ)| ≤ T i := abs_zero.le.trans ((abs_nonneg _).trans (hDate i))
  have lpDist (i j : ι) {a b : ℝ} (ha : |a| ≤ T i) (hb : |b| ≤ T j) :
      dist (ampLp (y i a)) (ampLp (y j b)) = normAmp (y i a - y j b) := by
    have hi := (amplitude_norm_of_X ((hArc i a ha).1 2)).1
    have hj := (amplitude_norm_of_X ((hArc j b hb).1 2)).1
    rw [dist_eq_norm, ← ampLp_sub hi hj, ampLp_norm (amplitude_sub hi hj)]
  have timeBound (i : ι) {a b : ℝ} (ha : |a| ≤ T i) (hb : |b| ≤ T i) :
      dist (ampLp (y i a)) (ampLp (y i b)) ≤ C * dist a b := by
    let p := newtonPoint ∘ y i
    have hDiff (t : ℝ) (ht : t ∈ Icc (-T i) (T i)) : DifferentiableAt ℝ p t := by
      obtain ⟨_, _, g, _, _, hg⟩ := hArc i t (abs_le.mpr ht)
      exact hg.differentiableAt
    have hMean := Convex.norm_image_sub_le_of_norm_deriv_le hDiff
      (fun t ht => hSpeed i t (abs_le.mpr ht)) (convex_Icc _ _)
      (abs_le.mp hb) (abs_le.mp ha)
    rw [lpDist i i ha hb, ← newton_point_distance ((hArc i a ha).1 2) ((hArc i b hb).1 2)]
    change ‖weakHilbert (p a - p b)‖ ≤ C * dist a b
    calc
      _ ≤ ‖weakHilbert‖ * ‖p a - p b‖ := weakHilbert.le_opNorm _
      _ ≤ ‖weakHilbert‖ * (V * ‖a - b‖) :=
        mul_le_mul_of_nonneg_left hMean (norm_nonneg weakHilbert)
      _ = C * dist a b := by rw [dist_eq_norm, mul_assoc]
  have hDates : TotallyBounded (range s) := isCompact_Icc.totallyBounded.subset <| by
    rintro _ ⟨i, rfl⟩
    exact abs_le.mp ((hDate i).trans (hTime i))
  have hPaired : TotallyBounded (paired '' (univ : Set ι)) := by
    apply Approximation.tb_pair
    · simpa only [paired, image_univ] using hEntrance
    · simpa only [paired, image_univ] using hDates
  suffices hImage : TotallyBounded (endpoint '' (univ : Set ι)) by
    simpa only [endpoint, image_univ] using hImage
  apply Approximation.tb_factor hPaired
  intro ε hε
  obtain ⟨η, hη, stable⟩ := orbit_menu_stability hr hd hD hSmall hV hτ (half_pos hε)
  have hC₁ : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := min η (ε / 2 / (C + 1))
  refine ⟨δ, lt_min hη (div_pos (half_pos hε) hC₁), ?_⟩
  have compare (i j : ι) (hOrder : |s i| ≤ |s j|) (hNear : dist (paired i) (paired j) ≤ δ) :
      dist (endpoint i) (endpoint j) ≤ ε := by
    simp only [paired, Prod.dist_eq, max_le_iff] at hNear
    have hCommon : |s i| ≤ min (T i) (T j) := le_min (hDate i) (hOrder.trans (hDate j))
    have hInitial : normAmp (y i 0 - y j 0) ≤ η :=
      (lpDist i j (hZero i) (hZero j)).symm.trans_le (hNear.1.trans (min_le_left _ _))
    have hTrack := stable ((abs_nonneg _).trans hCommon) ((min_le_left _ _).trans (hTime i)) jets
      (fun t ht => hArc i t (ht.trans (min_le_left _ _)))
      (fun t ht => hArc j t (ht.trans (min_le_right _ _)))
      (fun t ht => hFloor j t (ht.trans (min_le_right _ _)))
      (fun t ht => hSpeed j t (ht.trans (min_le_right _ _))) hInitial (s i) hCommon
    have hInJ := hOrder.trans (hDate j)
    have hErr : C * dist (s i) (s j) ≤ ε / 2 := calc
      _ ≤ (C + 1) * dist (s i) (s j) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ ≤ ε / 2 := (le_div_iff₀' hC₁).mp (hNear.2.trans (min_le_right _ _))
    calc
      _ ≤ dist (endpoint i) (ampLp (y j (s i))) + dist (ampLp (y j (s i))) (endpoint j) :=
        dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add
        ((lpDist i j (hDate i) hInJ).trans_le hTrack)
        ((timeBound j hInJ (hDate j)).trans hErr)
      _ = ε := add_halves ε
  intro i _ j _ hNear
  rcases le_total |s i| |s j| with hOrder | hOrder
  · exact compare i j hOrder hNear
  · rw [dist_comm]
    exact compare j i hOrder (by rwa [dist_comm])

end QG.Scalar.Dynamics.Einstein
