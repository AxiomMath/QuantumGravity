import QG.Scalar.Fields.Flight.Corrections.FlightFrameHighMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientParameter
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

open Metric QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ

variable {ι : Type} [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem flight_frame_entry_slope (hI : IsOpen I) {i j : ι → Component}
    {p : ι → E → Function3} (hp : ∀ n, FlightFrameCoefficient I (p n))
    {a : ι → Space3 → ℂ} {F : E → Space3 → Space3 → Mat}
    (he : ∀ t ∈ I, ∀ x k, ∀ w, (F t x k).mulVec w =
      flightFrameEntrySum i j a (fun n => p n t x) k w) :
    ∀ t ∈ I, ∀ v x k w,
      fderiv ℝ (fun s => (F s x k).mulVec w) t v =
        flightFrameEntrySum i j a (fun n => fderiv ℝ (fun s => p n s x) t v) k w := by
  intro t ht v x k w
  let L (n : ι) : ℝ →L[ℝ] Fibre :=
    (((ContinuousLinearMap.id ℂ ℂ).smulRight
      (Pi.single (i n) (conj (a n (-k)) * w (j n)) : Fibre)).restrictScalars ℝ).comp
        Complex.ofRealCLM
  have hL (n : ι) (z : ℝ) :
      L n z = Pi.single (i n) ((z : ℂ) * conj (a n (-k)) * w (j n)) := by
    change (z : ℂ) • Pi.single (i n) (conj (a n (-k)) * w (j n)) = _
    rw [← Pi.single_smul', smul_eq_mul, mul_assoc]
  have hP (n : ι) : ContDiffOn ℝ ∞ (fun s => p n s x) I :=
    (hp n).smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun s hs => ⟨hs, mem_univ x⟩)
  have hTerm (n : ι) : HasFDerivAt (fun s => L n (p n s x))
      ((L n).comp (fderiv ℝ (fun s => p n s x) t)) t :=
    (L n).hasFDerivAt.comp t
      (((hP n).contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
  have hNear : (fun s => (F s x k).mulVec w) =ᶠ[𝓝 t] (fun s => ∑ n, L n (p n s x)) :=
    mem_of_superset (hI.mem_nhds ht) fun s hs => by
      change (F s x k).mulVec w = ∑ n, L n (p n s x)
      simpa only [flightFrameEntrySum, hL] using he s hs x k w
  rw [hNear.fderiv_eq, fderiv_fun_sum (u := Finset.univ)
    (fun n _ => (hTerm n).differentiableAt), sum_apply]
  simp only [flightFrameEntrySum, ← hL]
  exact Finset.sum_congr rfl fun n _ => DFunLike.congr_fun (hTerm n).fderiv v

end QG.Scalar.Fields
