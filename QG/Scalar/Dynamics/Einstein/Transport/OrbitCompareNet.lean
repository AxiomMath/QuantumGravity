import QG.Scalar.Dynamics.Einstein.Transport.OrbitProbeNet

/-! A finite annular net extends a direct tangent comparison to moving probes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (TangentBound)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private amplitude_dist tangent_direct_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false

/-- Two uniformly bounded direct tangent maps that agree asymptotically on
every fixed annular amplitude also agree on a moving totally bounded family. -/
theorem orbit_compare_net {P Q : ℕ → Tangent}
    (hP : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (P n))
    (hQ : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (Q n))
    (hFixed : ∀ g, Annular g →
      Tendsto (fun n => normAmp ((P n).direct g - (Q n).direct g)) atTop (𝓝 0))
    {v : ℕ → Amp} (hv : ∀ n, Amplitude (v n))
    (hCompact : TotallyBounded (Set.range fun n => ampLp (v n))) :
    Tendsto (fun n => normAmp ((P n).direct (v n) - (Q n).direct (v n))) atTop (𝓝 0) := by
  obtain ⟨Kp, hP⟩ := hP
  obtain ⟨Kq, hQ⟩ := hQ
  obtain ⟨_, hp, hq⟩ := (hP.and hQ).exists
  have hK : 0 < Kp + Kq := by linarith only [hp.1, hq.1]
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n => ha.trans_le (Real.sqrt_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨S, hFinite, hAnnular, hCover⟩ :=
    orbit_probe_net hv hCompact (div_pos (half_pos hε) hK)
  let : Finite S := hFinite
  have hCentres : ∀ᶠ n in atTop, ∀ g : S,
      normAmp ((P n).direct g.val - (Q n).direct g.val) < ε / 2 :=
    eventually_all.mpr fun g => (hFixed g.val (hAnnular g.val g.property)).eventually_lt_const (half_pos hε)
  filter_upwards [hP, hQ, hCentres] with n hP hQ hCentres
  obtain ⟨g, hg, hNear⟩ := hCover n
  have hgAmp := (hAnnular g hg).1
  have hDist := (amplitude_dist (hv n) hgAmp).trans_le hNear
  have hWeighted : (Kp + Kq) * dist (ampLp (v n)) (ampLp g) ≤ ε / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp hDist
  rw [add_mul] at hWeighted
  have hLeft := tangent_direct_dist hP (hv n) hgAmp
  have hRight := tangent_direct_dist hQ (hv n) hgAmp
  have hTriangle := dist_triangle4_right (ampLp ((P n).direct (v n))) (ampLp ((Q n).direct (v n)))
    (ampLp ((P n).direct g)) (ampLp ((Q n).direct g))
  rw [amplitude_dist (mapValid (P n).continuous.1 hgAmp) (mapValid (Q n).continuous.1 hgAmp)] at hTriangle
  rw [← amplitude_dist (mapValid (P n).continuous.1 (hv n)) (mapValid (Q n).continuous.1 (hv n))]
  exact lt_of_le_of_lt hTriangle (by linarith only [hLeft, hRight, hWeighted, hCentres ⟨g, hg⟩])

end QG.Scalar.Dynamics.Einstein
