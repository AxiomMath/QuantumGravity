import QG.Scalar.Scattering.Products.FieldGroupLeading
import QG.Scalar.Scattering.Products.FieldPhaseProduct
import QG.Scalar.Scattering.Transport.FieldExpansion

/-! Subtraction of the measured singleton term on a grouped product, before
the outer and radial comparisons. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar) {n r : ℕ} {v : Fin n → x.H.E}

def fieldNormalized (S : Sectors x.H) (r : ℕ) (v : Fin n → x.H.E) (t : ℝ) : x.H.E :=
  (Real.sqrt (n.factorial : ℝ))⁻¹ • fieldGroup (x := x) S r v t

include hF in
theorem fieldGroup_split (hv : ∀ i, v i ∈ orderedLow S r)
    (h₀ : ∀ i, orderedCount S 0 (v i) = 0)
    {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i))
    (h₁ : ∀ i, orderedCount S 1 (v i) = p.single (g i)) :
    SplitOutput x (fun t => x.F.free (-t)
      (fieldNormalized (x := x) S r v t - x.F.free t (p.inject n (invariant c (productLabel g))))) := by
  let u := fieldGroup (x := x) S r v
  let a := Real.sqrt (n.factorial : ℝ)
  have ha : a ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hN (t : ℝ) : u t ∈ orderedLow S (r*n) := by
    simpa only [u, fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_low S r (fun i => fieldFlight x t (v i)) Finset.univ
  have hp (k : ℕ) : FieldPhase c n (fun t => x.F.wave k (u t)) := by
    simpa only [u, fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_phase S hF hv (fun i => (field_count_wave S hF 0).mp (h₀ i)) Finset.univ k
  have hsplit := fieldPhase_above S hF hN (n := n)
    (fun k hk t => fieldGroup_low S hF r hv h₀ t k hk) (fun k _ => hp k) a⁻¹
  convert hsplit using 1
  funext t
  dsimp only [fieldNormalized, u, a]
  rw [smul_sub, fieldGroup_leading p S hF hv h₀ hg h₁, inv_smul_smul₀ ha]

end QG.Scalar.Scattering
