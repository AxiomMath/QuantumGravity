import QG.Scalar.Geometry.MassVariation.MassRayEnvelope
import QG.Scalar.Geometry.MassVariation.MassRayAuxJets

/-! The actual auxiliary gradient envelope with its mixed-derivative supplier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

/-- Once the chosen spatial jet commutes with parameter differentiation,
the selected chart's existing slice bounds supply its (L^2) envelope.
Joint measurability refers to the actual differentiated fields. -/
theorem onBranch_spatial_jet_envelope {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {l r t₀ : ℝ} (ht₀ : t₀ ∈ Icc l r)
    (hnear : ∀ t ∈ Icc l r, xNorm 6 (y + t • v - y) < d)
    (k : ℕ) (q : SmallBranch.AuxCoordinate)
    (hmeas : ∀ j ∈ ({k, k+1} : Set ℕ),
      AEStronglyMeasurable (fun p : ℝ × Space3 =>
        SmallBranch.derivative (parameterJetAux (fun s => solve (y + s • v)) j p.1) q p.2)
        ((volume.restrict (Icc l r)).prod volume))
    (hmixed : ∀ᵐ x ∂volume, ∀ t ∈ Icc l r,
      HasDerivAt (fun s =>
        SmallBranch.derivative (parameterJetAux (fun u => solve (y + u • v)) k s) q x)
        (SmallBranch.derivative (parameterJetAux (fun u => solve (y + u • v)) (k+1) t) q x) t) :
    ∃ G : Space3 → ℝ, MemLp G 2 volume ∧
      ∀ᵐ x ∂volume, ∀ t ∈ Icc l r,
        ‖SmallBranch.derivative (parameterJetAux (fun s => solve (y + s • v)) k t) q x‖ ≤ G x := by
  let S (j : ℕ) (t : ℝ) :=
    SmallBranch.derivative (parameterJetAux (fun s => solve (y + s • v)) j t) q
  have hslice (j : ℕ) (t : ℝ) (ht : t ∈ Icc l r) :
      MemLp (S j t) 2 volume ∧ eLpNorm (S j t) 2 volume ≤ ENNReal.ofReal (B j) :=
    onBranch_parameterJet_spatial_memLp h hy hv hn (hnear t ht) j q
  have hprod (j : ℕ) (hj : j ∈ ({k, k+1} : Set ℕ)) :
      MemLp (fun p : ℝ × Space3 => S j p.1 p.2) 2 ((volume.restrict (Icc l r)).prod volume) :=
    memLp_two_prod_of_uniform_slice ENNReal.ofReal_lt_top (hmeas j hj) (hslice j)
  exact exists_l2_envelope_of_interval_jet ht₀ (hslice k t₀ ht₀).1
    (hprod k (by simp)) (hprod (k+1) (by simp)) hmixed


end QG.Scalar.Geometry.Dirichlet
