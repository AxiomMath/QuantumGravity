import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalContraction
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingPhysicalRadiusChart

/-! The physical radius chart consumes the original optical expansion law. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

/-- The classical development supplies the Ricci term at each point of the
original affine ray whose spacetime date lies in its certified evolution. -/
theorem canonicalAffineRicci_eq_scalar_deriv_sq {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ : ℝ} (hy : SmoothEnergy y)
    (hδ : xNorm 6 y ≤ δ) (hCap : δ ∈ Ioc 0 e.small)
    {u : ℝ → Four} {v : Four} {t : ℝ}
    (hDate : |(u t).1| ≤ e.time / δ)
    (hu : HasDerivAt u v t) :
    let g := metricPath c e.lift (e.flow y)
    let φ := scalarPath (e.flow y)
    IsUnit (g (u t)).det → (g (u t)).IsSymm → DifferentiableAt ℝ φ (u t) →
      metricPair (ricci g (u t)) v v = 8 * Real.pi * c.G * (deriv (φ ∘ u) t)^2 := by
  intro g φ hInv hSym hφ
  have hEq : fieldEq c g φ (u t) = 0 :=
    ((e.evolution y δ hy hδ hCap).2.2 (u t).1 hDate).2.2.2 (u t).2
  exact affineRicci_eq_scalar_deriv_sq hInv hSym hEq hφ hu

set_option maxHeartbeats 600000 in
/-- Use the supplied smooth physical radius chart and its inverse uniqueness
on the original affine slab. The local geometric optical equation is the
remaining premise for the cone's exact nonlinear focusing identity. -/
theorem focusing_of_physicalRadius_chart {c : Constants} {g : ℝ → Metric4} {φ : ℝ → Function4}
    {U : ℝ → Rays} {A : Set ℝ} {M : Set Space3} {B d : ℝ} (_hB : 0 < B) (hd : 0 < d)
    (hSphere : sphere (0 : Space3) 1 ⊆ M)
    {R τ : ((ℝ × Space3) × ℝ) → ℝ}
    (hR : ContDiffOn ℝ 3 R ((A ×ˢ M) ×ˢ Ioo (-d) (B+d)))
    (hu : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioc 0 B, DifferentiableAt ℝ (U a n) t)
    (hPhysical : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioo (-d) (B+d), 0 ≤ t →
      R ((a,n),t) = Real.sqrt (radiusSq (g a) (U a) t n))
    (hτ0 : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, τ ((a,n),0) = 0)
    (hUnique : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioo (-d) (B+d),
      R ((a,n),t) = 0 → τ ((a,n),0) = t)
    (hR0 : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, Real.sqrt (radiusSq (g a) (U a) 0 n) = 0)
    (hRDer0 : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1,
      HasDerivWithinAt (fun t => Real.sqrt (radiusSq (g a) (U a) t n)) 1 (Icc 0 B) 0)
    (hField : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioc 0 B,
      IsUnit (g a (U a n t)).det ∧ (g a (U a n t)).IsSymm ∧
      fieldEq c (g a) (φ a) (U a n t) = 0 ∧ DifferentiableAt ℝ (φ a) (U a n t))
    (hOpt : ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Ioc 0 B,
      OriginalOpticalExpansion (g a) (U a) n t) :
    ∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1,
      let ρ := fun t => Real.sqrt (radiusSq (g a) (U a) t n)
      let F := rayFocusingDensity c (g a) (φ a) (U a) n
      ContDiffOn ℝ 2 ρ (Icc 0 B) ∧ ρ 0 = 0 ∧
      HasDerivWithinAt ρ 1 (Icc 0 B) 0 ∧
      ∀ t ∈ Ioc 0 B, 0 < ρ t ∧ iteratedDeriv 2 ρ t = -4 * Real.pi * c.G * ρ t * F t := by
  intro a ha n hn ρ F
  let R' (t : ℝ) := R ((a,n),t)
  have hI (t : ℝ) (ht : t ∈ Icc 0 B) : t ∈ Ioo (-d) (B+d) :=
    ⟨(neg_lt_zero.mpr hd).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hd)⟩
  have hRs : ContDiffOn ℝ 3 R' (Ioo (-d) (B+d)) :=
    hR.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun _ ht => ⟨⟨ha,hSphere hn⟩,ht⟩)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 B) : ρ t = R' t := (hPhysical a ha n hn t (hI t ht) ht.1).symm
  refine ⟨((hRs.mono hI).of_le (by decide)).congr hEq,hR0 a ha n hn,hRDer0 a ha n hn,?_⟩
  intro t ht
  have htI := hI t ⟨ht.1.le,ht.2⟩
  have hNR : ρ t ≠ 0 := by
    intro hz
    have hτ := hUnique a ha n hn t htI ((hEq t ⟨ht.1.le,ht.2⟩).symm.trans hz)
    exact ht.1.ne' (hτ.symm.trans (hτ0 a ha n hn))
  have hPos : 0 < ρ t := lt_of_le_of_ne (Real.sqrt_nonneg _) hNR.symm
  have hLocal : ρ =ᶠ[𝓝 t] R' := by
    filter_upwards [isOpen_Ioo.mem_nhds htI,isOpen_Ioi.mem_nhds ht.1] with s hs hs₀
    exact (hPhysical a ha n hn s hs (le_of_lt hs₀)).symm
  have hρ : DifferentiableAt ℝ ρ t :=
    ((hRs.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt (by decide)).congr_of_eventuallyEq hLocal
  obtain ⟨hInv,hSym,hE,hφ⟩ := hField a ha n hn t ht
  exact ⟨hPos,originalFocusing_of_opticalExpansion hInv hSym hE hφ (hu a ha n hn t ht) hρ hPos
    (hOpt a ha n hn t ht)⟩

end QG.Scalar.Laboratory
