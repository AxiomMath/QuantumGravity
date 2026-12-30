import QG.Scalar.Scattering.DatedPackets.DatedGapLimit
import QG.Scalar.Scattering.DatedPackets.DatedGapPlane
import QG.Scalar.Scattering.Clustering.ClusterPowerDense

/-! The scheduled two-colour generator has the spectator identity on
every fixed count, uniformly on sufficiently low powers. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {i : Fin 2} {U : ℕ → Op x.H} {G : Spectrum x.H}

open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice

theorem datedGap_physical (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C (ramp c) (profile c) S U)
    (hLimit : w.DatedLimit x S i U G) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ f g, Amplitude f → Amplitude g →
      (∀ k : Space3, 1/L < ‖k‖ → f k = 0) →
      (∀ k : Space3, 1/L < ‖k‖ → g k = 0) →
      ⟪datedGapPower S (2+m) f, datedColourApply G (datedGapPower S (1+m) g)⟫_ℂ =
        ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ *
          ⟪datedGapPower S 2 f, datedColourApply G (datedGapPower S 1 g)⟫_ℂ := by
  have he := datedGap_limit h hF hU hLimit m (by
    intro n hplateau f g hf hg
    have hD : 0 ≤ (2*w.C₁+1)*((1 : ℕ)+1 : ℝ) :=
      mul_nonneg (by linarith [w.energy,c.quantum]) (by positivity)
    exact datedGap_plane C c (ramp c) (profile_spec c).1 (profile_edges c).1
      (profile_edges c).2 (by positivity)
      (colour_length (w.stage n).1 (w.stage n).2).1 (w.I n)
      (w.meets n) (w.covers n) S m (w.cap n) (w.F n) (w.bounded n) (w.cutoff n)
      hplateau w.energy w.square hD (U n) (hU n) hf hg)
  let M := ((2+m : ℕ) : ℝ)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [tendsto_id.atTop_div_const hM |>.eventually he,
    eventually_gt_atTop (0 : ℝ)] with L hL hpos f g hf hg hb hc
  have hp {a : Amp} (ha : Amplitude a) (hs : ∀ k : Space3, 1/L < ‖k‖ → a k = 0)
      {k : ℕ} (hk : k ≤ 2+m) :
      boundedEnergy x (c.hbar * (1/(L/M))) (datedGapPower S k a) := by
    refine boundedEnergy_mono ?_ (clusterPower_boundedEnergy S hF ha hs)
    calc
      _ ≤ M * (c.hbar * (1/L)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity [c.quantum])
      _ = _ := by rw [one_div_div]; ring
  exact hL f g hf hg (hp hf hb le_rfl) (hp hg hc (by omega))
    (hp hf hb (by omega)) (hp hg hc (by omega))

end QG.Scalar.Scattering
