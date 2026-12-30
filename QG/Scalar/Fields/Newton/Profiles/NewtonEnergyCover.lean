import QG.Boson.AmpSpace
import QG.ScalarModel.Amplitudes

/-! Uniform eventual energy neighborhoods on a compact amplitude image. -/

noncomputable section

open Filter Metric Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- A finite cover by half-radius balls gives one positive energy
neighborhood size and a common eventual bound for all centers. -/
theorem newton_energy_cover (c : Constants) {P : Set Amp}
    (hP : ∀ p ∈ P, Amplitude p) (hK : IsCompact (ampLp '' P)) (Q : ℝ → Amp → Prop)
    (hQ : ∀ p ∈ P, ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r → Q L f) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r → Q L f := by
  classical
  have hCenters (p : P) := hQ p.val p.property
  choose radius hRadius hLocal using hCenters
  let U (p : P) := ball (ampLp p.val) (radius p / 2)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) (by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (half_pos (hRadius ⟨p, hp⟩))⟩)
  have hSmall : ∃ r > (0 : ℝ), ∀ p ∈ F, r ≤ radius p / 2 := by
    by_cases hNonempty : F.Nonempty
    · refine ⟨F.inf' hNonempty (fun p => radius p / 2), ?_, ?_⟩
      · exact (Finset.lt_inf'_iff _).mpr (fun p _ => half_pos (hRadius p))
      · exact fun p hp => Finset.inf'_le (fun p => radius p / 2) hp
    · exact ⟨1, zero_lt_one, fun p hp => (hNonempty ⟨p, hp⟩).elim⟩
  obtain ⟨r, hr, hSmall⟩ := hSmall
  refine ⟨r, hr, ((eventually_all_finset F).mpr (fun p _ => hLocal p)).mono ?_⟩
  intro L hL p hp f hf hNear
  have hDist (g k : Amp) (hg : Amplitude g) (hk : Amplitude k) :
      dist (ampLp g) (ampLp k) = normAmp (g - k) := by
    rw [dist_eq_norm, ← ampLp_sub hg hk, ampLp_norm (amplitude_sub hg hk)]
  obtain ⟨p₀, hMem⟩ := mem_iUnion.mp (hF (mem_image_of_mem ampLp hp))
  obtain ⟨hp₀, hBall⟩ := mem_iUnion.mp hMem
  have hNearInput : dist (ampLp (toEnergy c f)) (ampLp p) ≤ r :=
    (hDist _ _ hf (hP p hp)).trans_le hNear
  have hNearCenter : dist (ampLp p) (ampLp p₀.val) ≤ radius p₀ / 2 :=
    (mem_ball.mp hBall).le
  apply hL p₀ hp₀ hf
  calc
    normAmp (toEnergy c f - p₀.val) = dist (ampLp (toEnergy c f)) (ampLp p₀.val) :=
      (hDist _ _ hf (hP p₀.val p₀.property)).symm
    _ ≤ dist (ampLp (toEnergy c f)) (ampLp p) + dist (ampLp p) (ampLp p₀.val) :=
      dist_triangle _ _ _
    _ ≤ r + radius p₀ / 2 := add_le_add hNearInput hNearCenter
    _ ≤ radius p₀ / 2 + radius p₀ / 2 := add_le_add (hSmall p₀ hp₀) le_rfl
    _ = radius p₀ := add_halves _

end QG.Scalar.Fields
