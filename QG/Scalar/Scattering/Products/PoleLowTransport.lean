import QG.Scalar.Scattering.Radial.RadialSingleWaves
import QG.Canonical.FactorBounds
import QG.Scalar.Scattering.Products.ResidueInverse

/-! The assigned spectral product on the first three count sectors. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialGroup

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
variable {A : CollisionData} {full : Bool}

/-- The exact order of the surviving factors under low-count placement protection. -/
theorem spectralProduct_low (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (v : x.H.E) (hv : finiteCount x 2 v) :
    x.energyMap (x.J v) = f.radial (f.regular v) := by
  have hCount : x.F.number.P (Set.Iic 2) v = v := hv
  have hStopped : f.finalMap v = f.stopped v := by
    simpa only [hCount] using hs.agree v
  have hOccupied : f.occupied v = v := by
    simpa only [hCount] using hs f.occupied (by simp) v
  have hBinding : f.binding v = v := by
    simpa only [hCount] using hs f.binding (by simp) v
  rw [ha.1, ha.2.1, hStopped]
  simp only [Factors.stopped, LinearIsometryEquiv.trans_apply, hOccupied, hBinding, hpl v hv,
    LinearIsometryEquiv.symm_apply_apply]

/-- On a single particle the radial factor is an isometry fixing the reference column. -/
theorem pole_regular_single (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hgen : GeneratorLaw p A full) (he : RadialEnds f) {g : Amp} (hg : Amplitude g) :
    ‖x.energyMap (x.J (p.single g)) - p.single g‖ = ‖f.regular (p.single g) - p.single g‖ := by
  have hSingle := single_count p hg
  have hTwo := finiteCount_mono (by decide : (1 : ℕ) ≤ 2) hSingle
  have hRadial := radial_low hgen he hSingle
  rw [spectralProduct_low ha hs hpl (p.single g) hTwo]
  calc
    _ = ‖f.radial (f.regular (p.single g) - p.single g)‖ := by rw [map_sub, hRadial]
    _ = _ := f.radial.norm_map _

/-- An outer regular factor fixing count one leaves the norm of the inner defect unchanged. -/
theorem pole_colour_single (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hgen : GeneratorLaw p A full) (he : RadialEnds f) {V Q : Unitary x.H x.H}
    (hV : f.regular = V.trans Q) (hQ : ∀ v, finiteCount x 1 v → Q v = v)
    {g : Amp} (hg : Amplitude g) :
    ‖x.energyMap (x.J (p.single g)) - p.single g‖ = ‖V (p.single g) - p.single g‖ := by
  rw [pole_regular_single ha hs hpl hgen he hg, hV, LinearIsometryEquiv.trans_apply]
  calc
    _ = ‖Q (V (p.single g) - p.single g)‖ := by rw [map_sub, hQ _ (single_count p hg)]
    _ = _ := Q.norm_map _

end QG.Scalar.Scattering
