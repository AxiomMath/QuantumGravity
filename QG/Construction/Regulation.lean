import QG.ScalarModel.WordFit

/-! Volume I, chart, germs, interpolate, wall and fit. A single plan fixes
the geometric data and all site spaces before any removal or wall choice. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Construction
open ScalarModel

variable {c : Constants}

/-- Use the small branch and restricted germs, with one protected correction series and one
shaped family for every box. -/
structure Plan (c : Constants) where
  chart : Chart c
  flow : ShapeFlow
  original : Modes
  series : Series
  H : Site → Hilbert
  basis : ∀ a : Site, Resolution a.g a.s
  coordinates : ∀ a : Site, (H a).E ≃ₗᵢ[ℂ] Osc (a.g + a.s)
  shapes : ∀ a, Shaped flow a original (basis a).modes
  analytic : ∀ a, AnalyticData chart series (basis a)
  pairing : ∀ bg bs z w,
    Tendsto (fun i : Setting bg bs series.threshold => (basis (site i)).skew z w)
      (Setting.removal bg bs series.threshold) (𝓝 (sigma z w))
  projection : ∀ bg bs (K : Set Slice), IsCompact K → ∀ ε > (0 : ℝ),
    ∃ N, ∀ i : Setting bg bs series.threshold, N ≤ i.g → N ≤ i.s →
      ∀ v ∈ K, resolutionLoss (basis (site i)) v < ε

/-- The finite operators have true spectral bottoms across all occupations. The
infinite-degree operator uses the same L² coordinates. -/
structure SiteOperators (p : Plan c) where
  law : ∀ a : Site, Level → Oscillator (p.H a) c.hbar a.g a.s
  axes : ∀ a l, (law a l).B = p.basis a
  sameSpace : ∀ a l, (law a l).coord = p.coordinates a
  finite : ∀ a d, Even d → p.series.threshold a.g a.s ≤ d →
    ∀ strength, FiniteLaw p.chart p.series d strength (law a (some (d, strength)))

variable {p : Plan c}

def SiteOperators.regulator (O : SiteOperators p) : Regulator c where
  chart := p.chart
  flow := p.flow
  original := p.original
  series := p.series
  H := p.H
  basis := p.basis
  coordinates := p.coordinates
  law := O.law
  shapes := p.shapes
  analytic := p.analytic
  axes := O.axes
  sameSpace := O.sameSpace
  prescribed := O.finite
  pairing := p.pairing

theorem SiteOperators.controls (O : SiteOperators p) : ProjectionControl O.regulator :=
  fun bg bs K hK ε hε => Setting.eventually_removal.mpr (p.projection bg bs K hK ε hε)

/-- Fixed-site estimates before count removal. Convergence of the oriented columns is
required at every site, including sites outside the growing boxes. -/
structure DegreeEstimates (r : Regulator c) : Prop where
  symbols : ∃ F, Intrinsic r F ∧ ∀ a, EntireSymbol r a (F a)
  compact : ∀ a, IsCompactOperator (resolvent (r.law a none))
  resolvents : ∀ a v, Tendsto (fun m => resolvent (r.law a (some m)) v)
    (degreeTail a r.series) (𝓝 (resolvent (r.law a none) v))
  bottoms : ∀ a, Tendsto (fun m => (r.law a (some m)).bottom)
    (degreeTail a r.series) (𝓝 (r.law a none).bottom)
  oriented : ∀ a, UniformColumns (F := fun _ => r.H a) (degreeTail a r.series)
    (fun m => (r.law a (some m)).dyn) (r.law a none).dyn
    (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E)

/-- Estimates on actual words. Both count inequalities must hold, with wall, allowed
degree, and both independent shapes still arbitrary. -/
structure Rectangle (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C)
    (bg bs : ℕ) (level : Setting bg bs r.series.threshold → Level) : Prop where
  simple : ∃ N, ∀ i : Setting bg bs r.series.threshold, N ≤ i.g → N ≤ i.s →
    (r.law (site i) (level i)).dyn.simple
  columns : ∀ n (w w' : Pattern n) (d d' : List (Fin n)) (K : Set (Params n × (Fin n → ℝ))),
    IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i : Setting bg bs r.series.threshold,
      N ≤ i.g → N ≤ i.s → ∀ z ∈ K, ColumnClose (r.law (site i) (level i)).dyn
        C.D (U (site i)) w w' d d' z.1 z.2 ε

end QG.Construction
