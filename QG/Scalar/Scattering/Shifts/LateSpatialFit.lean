import QG.Scalar.Scattering.Shifts.LateSpatialInput
import QG.Scalar.Scattering.Shifts.LateSpatialChart

/-! A Cartesian kernel for a fixed-spatial-total chart. Both energy
inequalities are imposed on the same support, so that adjunction
requires no new estimates. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {m l n : ℕ} {c : Constants} {d : FieldChart μ m} {f : FieldChart ν l}
    {H : (Shell n × Space3) × Y × X → ℂ} {A : ℝ}

def LateSpatialFit (c : Constants) (d : FieldChart μ m) (f : FieldChart ν l)
    (H : (Shell n × Space3) × Y × X → ℂ) (A : ℝ) : Prop :=
  (∀ b y z, H (b,y,z) ≠ 0 → (b.2,z) ∈ d.domain ∧ (b.2,y) ∈ f.domain) ∧
  ∃ K : Shell (2+l) → Shell (2+m) → ℂ,
    Measurable (Function.uncurry K) ∧ LateSpatialBound K A ∧
    (∀ q p, (∑ i, p i) = ∑ i, q i → K q p ≠ 0 → (∑ i, ‖p i‖) ≤ 2 * ∑ i, ‖q i‖) ∧
    ∀ b y z, (b.2,z) ∈ d.domain → (b.2,y) ∈ f.domain →
      H (b,y,z) = (jac c (f.point (b.2,y)) : ℂ) * (jac c (d.point (b.2,z)) : ℂ) *
        K (c.hbar⁻¹ • f.point (b.2,y)) (c.hbar⁻¹ • d.point (b.2,z))

theorem LateSpatialFit.transpose (h : LateSpatialFit c d f H A) :
    LateSpatialFit c f d (fun p => conj (H (p.1,p.2.2,p.2.1))) A := by
  obtain ⟨hs,K,hm,hb,he,hf⟩ := h
  refine ⟨fun b z y hn => (hs b y z (fun hz => hn ((congrArg (starRingEnd ℂ) hz).trans (map_zero _)))).symm,
    fun p q => conj (K q p),Complex.continuous_conj.measurable.comp (hm.comp measurable_swap),
    ⟨?_,?_,?_⟩,?_,?_⟩
  · intro p q hq
    rw [Complex.norm_conj]
    exact hb.size q p hq.symm
  · intro p q p' q' hq hq'
    rw [← map_sub,Complex.norm_conj,max_comm]
    exact hb.lip q p q' p' hq.symm hq'.symm
  · exact fun p q hq hn => he q p hq.symm (fun hz => hn ((congrArg (starRingEnd ℂ) hz).trans (map_zero _)))
  · exact fun p q hq hn => hb.energy q p hq.symm (fun hz => hn ((congrArg (starRingEnd ℂ) hz).trans (map_zero _)))
  intro b z y hy hz
  dsimp only
  rw [hf b y z hz hy,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,mul_comm
    (jac c (f.point (b.2,y)) : ℂ)]

end QG.Scalar.Scattering
