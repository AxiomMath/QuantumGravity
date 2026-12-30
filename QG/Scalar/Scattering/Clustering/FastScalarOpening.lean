import QG.Scalar.Scattering.Clustering.FastCubicTrial
import QG.Scalar.Scattering.Clustering.FastScalarFock
import QG.Scalar.Scattering.Clustering.FastScalarSupport

/-! The split at the scalar-pair end of the conversion test. The
permutations and spin weights are fixed before the sequence of
packets. Only the emitted tensor is restricted to the spectator annulus. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields

variable {c : Constants} {x : Realized c} {cut : ShearCut} {D : RareGapCut}
    {δ R : ℝ} {a t : ℕ → ℝ}

open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject

/-- Comoving occupation-three column after division by the dilation parameter. -/
def FastScalarOpening (x : Realized c) (cut : ShearCut) (D : RareGapCut)
    (δ R : ℝ) (a t : ℕ → ℝ) (u : ℕ → Sector 2) (U : ℕ → x.H.E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (σ : ι → Equiv.Perm (Fin 3)) (π : ι → Equiv.Perm (Fin 2))
    (α β : ι → Spins 3 → ℂ) (i j : ι → Spins 3 → Axis),
    (∀ d s, α d s ≠ 0 ∨ β d s ≠ 0 → spinTensorCount s = 1) ∧
    ∀ l, ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 (U l) k s =
      ∑ d, cis (a l * t l * rareSplitGap (k (σ d 0), k (σ d 1))) *
        fastScalarBranch c cut D δ R (α d s) (β d s) (i d s) (j d s) (a l)⁻¹
          (fastCubicTrial c (π d) (u l)) (k ∘ σ d)

theorem FastScalarOpening.limit {P : Set (Shell 2)} {F : Set (Sector 2)}
    (hc : IsCompact P) (hF : SmoothPackets c F P) (hδ : 0 < δ) (hR : 0 < R)
    (hp : ∀ p ∈ P, ∀ j, ‖p j‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * R))
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun l => a l * t l) atTop (times out))
    {u : ℕ → Sector 2} (hu : ∀ l, u l ∈ F)
    {U : ℕ → x.H.E} (hn : ∀ l, x.F.number.P {3} (U l) = U l)
    (ho : FastScalarOpening x cut D δ R a t u U) :
    (∀ l, boundedEnergy x (4 * c.hbar * R) (U l) ∧ fastTwoScalars x (U l) = U l) ∧
      ∀ v, Tendsto (fun l => ⟪v,U l⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨ι,fi,σ,π,α,β,i,j,hs,hw⟩ := ho
  obtain ⟨B,_,hg⟩ := fastCubic_trial hc hF hδ hp u hu
  let g (d : ι) (l : ℕ) := fastCubicTrial c (π d) (u l)
  have hsupport := fun d => (hg (π d)).2.2.1
  constructor
  · exact fun l => fastScalar_support x _ (hn l) (a l * t l) cut D hR (a l)⁻¹
      (fun d => g d l) (fun d => hsupport d l) σ α β i j hs (hw l)
  · exact fastScalar_fock x U hn out _ ht cut D hδ hR (fun l => (a l)⁻¹)
      (tendsto_inv_nhdsGT_zero.comp ha) g (fun d => (hg (π d)).1) (B := fun _ => B)
      (fun d => (hg (π d)).2.1) hsupport (fun d => (hg (π d)).2.2.2) σ α β i j hw

end QG.Scalar.Scattering
