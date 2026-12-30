import QG.Scalar.Scattering.AnnularFrames.CellContinuationPhysicalFactors
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestAction

/-! The inverse reference boost on the compact Fock lists of Volume I. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Boson Canonical.CellFrame

open private continuationBoost_eq from QG.Scalar.Scattering.AnnularFrames.CellContinuationPhysicalFactors
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

private theorem rotationlessBoost_matrix : Continuous (boostMatrix ∘ rotationlessBoost) := by
  apply continuous_clm_apply.mpr
  intro q
  change Continuous (fun u : Space3 => boostTo (velocityFour u) q)
  simp only [boostTo, invariantMass_velocityFour, div_one]
  change Continuous (fun u : Space3 =>
    (Real.sqrt (1 + ‖u‖ ^ 2) * q.1 + ⟪u, q.2⟫_ℝ,
      q.2 + (q.1 + ⟪u, q.2⟫_ℝ / (Real.sqrt (1 + ‖u‖ ^ 2) + 1)) • u))
  have ht : Continuous (fun u : Space3 => Real.sqrt (1 + ‖u‖ ^ 2)) := by fun_prop
  have hi : Continuous (fun u : Space3 => ⟪u, q.2⟫_ℝ) := continuous_id.inner continuous_const
  have hd (u : Space3) : Real.sqrt (1 + ‖u‖ ^ 2) + 1 ≠ 0 := ne_of_gt (by positivity)
  exact ((ht.mul continuous_const).add hi).prodMk
    (continuous_const.add ((continuous_const.add (hi.div (ht.add continuous_const) hd)).smul continuous_id))

private theorem rotationlessBoost_zero : rotationlessBoost (0 : Space3) = identityBoost := by
  have he : (rotationlessBoost (0 : Space3)).L = identityBoost.L := by
    apply LinearEquiv.ext
    intro q
    change boostTo (velocityFour 0) q = q
    simp only [boostTo, invariantMass_velocityFour, div_one]
    simp [velocityFour]
  generalize rotationlessBoost (0 : Space3) = A at he ⊢
  generalize identityBoost = B at he ⊢
  cases A
  cases B
  cases he
  rfl

private theorem orbit_uniform {X E : Type*} [MetricSpace X] [MetricSpace E]
    (U : X → E → E) (hU : ∀ u, Isometry (U u)) (o : X)
    (hzero : ∀ v, U o v = v) (hcont : ∀ v, ContinuousAt (fun u => U u v) o)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u, dist u o < r → ∀ v ∈ K, dist (U u v) v < ε := by
  let good := {p : X × E | dist (U p.1 p.2) p.2 < ε}
  have hgood : good ∈ (𝓝 o) ×ˢ (𝓝ˢ K) := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro v _
    have hu : {u | dist (U u v) v < ε / 3} ∈ 𝓝 o := by
      have hm := (hcont v).preimage_mem_nhds (Metric.ball_mem_nhds (U o v) (by positivity : 0 < ε / 3))
      rw [hzero] at hm
      exact hm
    refine mem_prod_iff.mpr ⟨_, hu, Metric.ball v (ε / 3),
      Metric.ball_mem_nhds _ (by positivity), ?_⟩
    rintro ⟨u,w⟩ ⟨hu',hw⟩
    change dist (U u w) w < ε
    have hw' : dist w v < ε / 3 := hw
    have hu'' : dist (U u v) v < ε / 3 := hu'
    have ht := dist_triangle4 (U u w) (U u v) v w
    rw [(hU u).dist_eq, dist_comm v w] at ht
    linarith
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp hgood
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, fun u hu v hv => ?_⟩
  have hut : u ∈ s := hrs hu
  have hvt : v ∈ t := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp ht v hv)
  exact hst (show (u,v) ∈ s ×ˢ t from ⟨hut, hvt⟩)

/-- At a fixed resolution one annular radius works over the entire compact
list, in the original Fock norm and for the adjoint of the reference boost. -/
theorem continuationReferenceInverseBoost_uniform {c : Constants} {x : Realized c}
    (Y : Unitary x.H x.H) {K : Set x.H.E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u : Space3, ‖u‖ < r → ∀ v ∈ K,
      ‖((Y.trans (x.F.boost (rotationlessBoost u))).trans Y.symm).symm v - v‖ < ε := by
  let U (u : Space3) : Unitary x.H x.H := (Y.trans (x.F.boost (rotationlessBoost u))).trans Y.symm
  have hzero (v : x.H.E) : U 0 v = v := by
    change Y.symm (x.F.boost (rotationlessBoost 0) (Y v)) = v
    rw [rotationlessBoost_zero, continuationBoost_eq, Sectors.boost_identity, Y.symm_apply_apply]
  have hc (v : x.H.E) : ContinuousAt (fun u : Space3 => U u v) 0 :=
    (continuationReferenceBoost_strong Y rotationlessBoost_matrix v).continuousAt
  obtain ⟨r, hr, hclose⟩ := orbit_uniform (fun u v => U u v) (fun u => (U u).isometry)
    0 hzero hc hK hε
  refine ⟨r, hr, fun u hu v hv => ?_⟩
  have hu' : dist u 0 < r := by simpa only [dist_zero_right] using hu
  change ‖(U u).symm v - v‖ < ε
  calc
    _ = dist ((U u).symm v) v := (dist_eq_norm _ _).symm
    _ = dist v (U u v) := by
      rw [← (U u).isometry.dist_eq ((U u).symm v) v, (U u).apply_symm_apply]
    _ = dist (U u v) v := dist_comm _ _
    _ < ε := hclose u hu' v hv

end QG.Scalar.Scattering.AnnularFrame
