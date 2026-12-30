import QG.Scalar.Scattering.Products.PoleGraphLimit
import QG.Scalar.Scattering.Products.ResidueInverse
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! A bound on annular one-particle inputs extends to all physical amplitudes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

/-- A uniform annular bound for a Stone generator holds on all physical singles. -/
theorem poleGraph_all {c : Constants} {x : Realized c} (p : Packets x)
    {G : Spectrum x.H} {U : ℝ → Unitary x.H x.H} (h : Stone G U) {K : ℝ} (_hK : 0 ≤ K)
    (hb : ∀ (a b : ℝ), 0 < a → a < b → ∀ g, Amplitude g → inBand a b g →
      ∃ w, Graph G.operator (p.single g) w ∧ ‖w‖ ≤ K * normAmp g) :
    ∀ g, Amplitude g → ∃ w, Graph G.operator (p.single g) w ∧ ‖w‖ ≤ K * normAmp g := by
  intro g hg
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose f hf hclose using fun n => annular_approx_amp hg (hδ n)
  have hconv : Tendsto (fun n => p.single (f n)) atTop (𝓝 (p.single g)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm, dist_eq_norm, ← single_sub p hg (hf n).1, single_norm p (amplitude_sub hg (hf n).1)]
    exact (hclose n).le
  have hnorm : Tendsto (fun n => normAmp (f n)) atTop (𝓝 (normAmp g)) := by
    simpa only [single_norm p hg, single_norm p (hf _).1] using hconv.norm
  refine poleGraphLimit_of_tendsto h (hnorm.const_mul K) hconv ?_
  intro n
  obtain ⟨a, b, ha, hab, hband⟩ := (hf n).2.2
  exact hb a b ha hab (f n) (hf n).1 (Eventually.of_forall hband)

end QG.Scalar.Scattering
