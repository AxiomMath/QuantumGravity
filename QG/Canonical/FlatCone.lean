import QG.Canonical.AreaSource

/-! Volume III · Identify the whole-cone inverse by probing it with independent free scalar
and transverse-traceless waves at the physical Cauchy mark. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.FlatCone
open ScalarModel ScalarModel.Null

def wave (c : Constants) (z : Amp) (a t : ℝ) : Amp :=
  a • freeFlight t (toEnergy c z)

def metric (c : Constants) (z : Amp) (a : ℝ) : Metric4 :=
  metricPath c (fun _ => 0) (wave c z a)

/-- Only the first variation is used. The linear TT metric has unit lapse
and zero shift. Each finite truncation has a signed geodesic germ. -/
def RaysAt (c : Constants) (I : Band) (z : Amp) (U : ℝ → Rays) : Prop :=
  let tip : Four := (2*I.center,0)
  (∀ n t, U 0 n t = tip + t • ((-1:ℝ),n)) ∧
  AreaSource.MatchedSky (metric c z) tip U ∧
  ∀ b > (0:ℝ), ∀ᶠ a in 𝓝 (0:ℝ), ∀ n : Space3, ‖n‖ = 1 →
    geodesic (metric c z a) (U a n) (Set.Icc 0 b)

/-- Both angular strains have the Volterra primitive from the vertex.
The scalar entry is radius times the free field. -/
def profile (c : Constants) (H : Harmonics) (z : Amp) (U : ℝ → Rays) : Profile :=
  transformShape fun j t =>
    variationTrace c H (metric c z) (fun a => scalarPath (wave c z a)) U t j

def Duality (c : Constants) (H : Harmonics) (I : Band) (inverse : Profile → Amp) : Prop :=
  ∀ z, Annular z → ∃ U, RaysAt c I z U ∧ ∀ Y, smoothList Y I.range →
    let g := transformShape Y
    let integrand := fun j t => deriv (profile c H z U j) t * g j t
    (∀ j, IntegrableOn (integrand j) (Set.Ioi 0)) ∧
    HasSum (fun j => ∫ t in Set.Ioi 0, integrand j t) (c.hbar * (pairAmp z (inverse g)).im)

def monopole (Y : Profile) : Prop :=
  ∀ j, Y j ≠ 0 → j.type = .scalar ∧ j.degree = 0

end QG.Canonical.FlatCone
