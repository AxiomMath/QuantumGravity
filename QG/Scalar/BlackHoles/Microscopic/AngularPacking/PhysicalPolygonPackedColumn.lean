import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonColumn

/-! Installation of the literal two-branch polygon coefficients as a
linear isometry in the original Fock realization. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonPackedColumn

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding

open private shiftedSectors_summable shiftedSectors_tsum mass_add_disjoint symmetric_add
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape) {c : Constants} (x : Realized c)
  (z : QG.ScalarModel.BH.IdleLaw.Slot) {K : Hilbert}
  (v : K.E → PhysicalPolygonRead.Base → x.H.E)

def rowMass (odd : Bool) (n : ℕ) (u : K.E) : ℝ :=
  ∑ σ, (∫⁻ p, ENNReal.ofReal (‖polygonCoefficient A c odd n z (v u) σ p‖^2)
    ∂rowProduct A odd n).toReal

def branch (odd : Bool) (u : K.E) (n : ℕ) : Sector (16 + scalarCount odd + n) :=
  polygonSector A c odd n (polygonCoefficient A c odd n z (v u))

def total (N : ℕ) (u : K.E) : Sector N :=
  shiftedSectors (branch A x z v false u) N + shiftedSectors (branch A x z v true u) N

variable
  (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
  (hOrdered : ∀ odd n u, OrderedCarrier (admitted odd n)
    (fun q σ => orderedRaw A c odd n (polygonCoefficient A c odd n z (v u) σ) q))
  (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
  (hM : ∀ odd n u σ,
    AEMeasurable (polygonCoefficient A c odd n z (v u) σ) (rowProduct A odd n))
  (hApart : ∀ u N, ∀ᵐ p ∂volume, ∀ σ,
    shiftedSectors (branch A x z v false u) N p σ = 0 ∨
      shiftedSectors (branch A x z v true u) N p σ = 0)

include hOrdered

private theorem branch_valid (odd : Bool) (u : K.E) (n : ℕ) :
    SymmetricSector (branch A x z v odd u n) :=
  symmetricCarrier_valid (hOrdered odd n u)

private theorem total_valid (N : ℕ) (u : K.E) :
    SymmetricSector (total A x z v N u) := by
  exact symmetric_add
    (shiftedSectors_valid (branch_valid A x z v admitted hOrdered false u) N)
    (shiftedSectors_valid (branch_valid A x z v admitted hOrdered true u) N)

include hJ hM

private theorem branch_mass (odd : Bool) (u : K.E) (n : ℕ) :
    (sectorInner (branch A x z v odd u n) (branch A x z v odd u n)).re =
      rowMass A x z v odd n u :=
  polygonSector_mass A c odd n (hOrdered odd n u) (hJ odd) (hM odd n u)

variable
  (hNorm : ∀ u, HasSum (fun n => rowMass A x z v false n u + rowMass A x z v true n u) (‖u‖^2))

include hApart hNorm

private theorem total_mass (u : K.E) :
    HasSum (fun N => (sectorInner (total A x z v N u) (total A x z v N u)).re) (‖u‖^2) := by
  let f := branch A x z v false u
  let g := branch A x z v true u
  have hf : ∀ n, SymmetricSector (f n) := branch_valid A x z v admitted hOrdered false u
  have hg : ∀ n, SymmetricSector (g n) := branch_valid A x z v admitted hOrdered true u
  have hf₀ : Summable fun n => rowMass A x z v false n u :=
    (hNorm u).summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun _ => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have hg₀ : Summable fun n => rowMass A x z v true n u :=
    (hNorm u).summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun _ => le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have hsf : Summable fun n => (sectorInner (f n) (f n)).re :=
    hf₀.congr fun n => (branch_mass A x z v admitted hOrdered hJ hM false u n).symm
  have hsg : Summable fun n => (sectorInner (g n) (g n)).re :=
    hg₀.congr fun n => (branch_mass A x z v admitted hOrdered hJ hM true u n).symm
  have hN N := mass_add_disjoint (shiftedSectors_valid hf N) (shiftedSectors_valid hg N) (hApart u N)
  have hsum := ((shiftedSectors_summable hsf).add (shiftedSectors_summable hsg)).hasSum
  have hvalue : (∑' N, ((sectorInner (shiftedSectors f N) (shiftedSectors f N)).re +
      (sectorInner (shiftedSectors g N) (shiftedSectors g N)).re)) = ‖u‖^2 := by
    rw [(shiftedSectors_summable hsf).tsum_add (shiftedSectors_summable hsg),
      shiftedSectors_tsum hsf, shiftedSectors_tsum hsg]
    simp_rw [f, g, branch_mass A x z v admitted hOrdered hJ hM]
    rw [← hf₀.tsum_add hg₀, (hNorm u).tsum_eq]
  rw [← hvalue]
  exact hsum.congr_fun (fun N => hN N)

variable
  (hAdd : ∀ N u w, total A x z v N (u+w) =ᵐ[volume] total A x z v N u + total A x z v N w)
  (hSmul : ∀ N (a : ℂ) u, total A x z v N (a • u) =ᵐ[volume] a • total A x z v N u)

/-- Install the actual polygon coefficient in both particle counts, with
the packed input norm proved from the two row masses. -/
def put : K.E →ₗᵢ[ℂ] x.H.E :=
  packedInsertion x (total A x z v) (total_valid A x z v admitted hOrdered)
    (total_mass A x z v admitted hOrdered hJ hM hApart hNorm) hAdd hSmul

theorem put_wave (N : ℕ) (u : K.E) :
    x.F.wave N (put A x z v admitted hOrdered hJ hM hApart hNorm hAdd hSmul u)
      =ᵐ[volume] total A x z v N u :=
  packedInsertion_wave x (total A x z v) _ _ hAdd hSmul N u

end QG.Scalar.Microscopic.PhysicalPolygonPackedColumn
