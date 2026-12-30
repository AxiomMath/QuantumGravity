import QG.Approximation.Regulators.Bands
import QG.Approximation.Regulators.RaisedReference
import QG.Oscillator.MatrixFit

/-! Use the full reference with one and the same positive gap on every shape box. Fit tolerances and graph constants are free to change at later refits. -/

noncomputable section
open Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {A : Counts} {a b : ℕ}

namespace Bands
variable (L : Bands)

def slope (A : Counts) := bandSlope (L.input A).r (L.δ A)
def κ (A : Counts) := bandEnergy (L.input A).r (L.δ A)
def Δ (A : Counts) := bandGap (L.input A).r (L.δ A)
def K (A : Counts) (θ : Box a b) := raisedMatrix (L.input A).r (L.δ A)
  ((L.input A).matrix (boxParameters θ)) ((L.input A).f (boxParameters θ))
def f (A : Counts) (θ : Box a b) := (L.input A).f (boxParameters θ)

theorem top (A : Counts) :
    L.κ A + L.Δ A = L.slope A * (((L.input A).r : ℝ)+1) :=
  bandEnergy_add_gap ..

theorem family (A : Counts) (a b : ℕ) :
    BandFamily (X := Box a b) (scalarSigns A.g A.s) (L.input A).r (fun _ => L.slope A)
      (fun _ => L.κ A) (L.K A) (L.f A) (L.Δ A) := by
  have hh (θ : Box a b) := (L.input A).valid (boxParameters θ)
  have hd : 0 < L.Δ A := bandGap_pos _ (L.pos A)
  refine ⟨continuous_const,fun _ => bandSlope_pos _ (L.pos A),continuous_const,
    fun i j => (raised_continuous (L.input A).entries (L.input A).vector
      (L.input A).r (L.δ A) i j).comp (continuous_box _ _),
    fun θ => (hh θ).raised (scalarSigns_sq _ _) _,fun θ => (hh θ).raised_nonneg (L.pos A),
    hd,fun θ => ?_,fun _ => (lt_add_of_pos_right _ hd).trans_eq (L.top A)⟩
  exact ⟨(hh θ).unit,(hh θ).reference_eigen _,(hh θ).reference_lower (L.pos A)⟩

end Bands
end QG.Approximation
