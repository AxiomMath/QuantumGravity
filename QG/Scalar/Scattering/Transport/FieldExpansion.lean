import QG.Scalar.Scattering.Transport.FieldOpposite
import QG.Scalar.Scattering.Transport.FieldRadialPair
import QG.Scalar.Scattering.Clustering.FieldSplitPair
import QG.Scalar.Scattering.Products.FieldApproximation
import QG.Scalar.Scattering.Products.FieldLimits

/-! The full radial and split output test for physical columns. The two
ends can use different profiles, occupations, splits, and precision. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Boson
open private error_product_bound from QG.Scalar.Scattering.Products.FieldLimits

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
  {z : Residues p f w} {M : Ends z} {S : Sectors x.H} {T : Op x.H}

/-- Finite sums of the two types of remainder after free inversion. -/
inductive FieldOutput (x : Realized c) (ϑ : Cutoff) : (ℝ → x.H.E) → Prop where
  | split {u} : SplitOutput x u → FieldOutput x ϑ u
  | radial {u} : RadialOutput x ϑ u → FieldOutput x ϑ u
  | add {u v} : FieldOutput x ϑ u → FieldOutput x ϑ v → FieldOutput x ϑ (u + v)

variable {ϑ : Cutoff} {u v : ℝ → x.H.E}

theorem FieldOutput.weak (hu : FieldOutput x ϑ u) (out : Bool) (a : x.H.E) :
    Tendsto (fun t => ⟪a, u t⟫_ℂ) (times out) (𝓝 0) := by
  induction hu with
  | split h => exact h.weak out a
  | radial h => exact h.weak out a
  | add _ _ h₁ h₂ => simpa only [Pi.add_apply, inner_add_right, add_zero] using h₁.add h₂

theorem FieldOutput.pair (hu : FieldOutput x ϑ u) (hv : FieldOutput x ϑ v)
    {A : Four → ℂ} (hA : IsBoundedBorel A) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, x.F.charge.bounded A (u t.1)⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  induction hu with
  | split h =>
    induction hv with
    | split h' => exact (h.charge hA).pair h'
    | radial h' => exact h.pair_radial h' hA
    | add _ _ h₁ h₂ => simpa only [Pi.add_apply, inner_add_left, add_zero] using h₁.add h₂
  | radial h =>
    induction hv with
    | split h' => exact h.pair_split h' hA
    | radial h' => exact h.pair h' hA
    | add _ _ h₁ h₂ => simpa only [Pi.add_apply, inner_add_left, add_zero] using h₁.add h₂
  | add _ _ h₁ h₂ => simpa only [Pi.add_apply, map_add, inner_add_right, add_zero] using h₁.add h₂

/-- Volume I, output before the final cut change, with the extra
placements included in the eventual norm error. -/
def FieldExpansion (M : Ends z) (ϑ : Cutoff) : Prop :=
  ∀ n (j : Fin n → MarkKind) (out : Bool) (g : Fin n → Amp), (∀ i, Annular (g i)) →
    FieldApproximation x (FieldOutput x ϑ) out
      (fun t => fieldError M (some j) out t (invariant c (productLabel g)))

theorem FieldExpansion.limits (h : FieldExpansion M ϑ) (hm : OrderedColumns S T M) :
    AnnularFieldLimits M := by
  constructor
  · intro n j out g hg
    exact (h n j out g hg).weak (fun _ hu => hu.weak out)
  · intro r s i j g k hg hk A hA
    exact (h r i false g hg).pair (h s j true k hk) (x.F.charge.bounded A)
      (error_product_bound hm _ _ hg) (error_product_bound hm _ _ hk)
      (fun _ _ hu hv => hu.pair hv hA)

theorem FieldExpansion.waves (h : FieldExpansion M ϑ) (hm : OrderedColumns S T M)
    {D : CollisionData} {full : Bool} (hD : GeneratorLaw p D full)
    (hw : CompleteWaves p f) : FieldWaves M :=
  hm.field_waves hD hw (h.limits hm)

end QG.Scalar.Scattering
