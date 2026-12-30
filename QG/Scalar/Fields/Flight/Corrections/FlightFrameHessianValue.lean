import QG.Scalar.Fields.Flight.Corrections.FlightFrameHessianCoefficient
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierRows

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

open private hessian_sum hessianTerm from QG.Scalar.Fields.Flight.Corrections.FlightFrameHessianCoefficient in
theorem flight_frame_hessian_value {c : Constants} (B : StationaryEnergy c)
    (u v : Jet) (hv : v.2 = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      ∀ {K : Set E}, IsCompact K → K ⊆ I →
      (∀ i : RateIndex, ∃ C ≥ (0:ℝ), ∀ t ∈ K,
        let p := fun x => (baseDensityRates c (y t) (B.lift (y t)) x).entry i
        MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C) →
      ∃ C ≥ (0:ℝ), ∀ t ∈ K,
        let p := fun x => fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
          (flightFrameBase c (y t) (B.lift (y t)) x) u v
        MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C := by
  filter_upwards [flight_frame_graph_entries (E := E) B u.1 v.1,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds B.positive)] with r hEntry hr
  intro I y hI hy hcoord K hK hKI hRates
  let p (t : E) := flightFrameBase c (y t) (B.lift (y t))
  have hB (t : E) (ht : t ∈ I) : inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).1 2, (hy t ht).2.trans_lt hr⟩, (hy t ht).1⟩
  have hD (t : E) (ht : t ∈ I) (x : Space3) : 0 < (DensityValues.ofCoords (p t x).1).metric.det :=
    ((B.constrained (y t) (hB t ht).1 (hB t ht).2).1.margins x).1.det_pos
  let Uniform (f : E → Function3) : Prop :=
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, MemLp (f t) 2 volume ∧ lpNorm (f t) 2 volume ≤ C
  have hRate (i : RateIndex) : Uniform (fun t x => (p t x).2 i) := hRates i
  have hR (i : RateIndex) : FlightFrameAtInfinity I (fun t x => (p t x).2 i) 0 :=
    .vanishing (flight_frame_rate_coefficient B hI hB hcoord i)
  have hMul {f g : E → Function3} {a : ℝ} (hf : FlightFrameAtInfinity I f a) (hg : Uniform g) :
      Uniform (fun t x => f t x * g t x) := by
    obtain ⟨A, hA, hF⟩ := hf.multiplier hI hK hKI
    obtain ⟨C, hC, hG⟩ := hg
    refine ⟨A * C, mul_nonneg hA hC, ?_⟩
    intro t ht
    obtain ⟨hSmooth, _, hBound, _⟩ := hF t ht
    obtain ⟨hgMem, hgBound⟩ := hG t ht
    let major : Function3 := A • (fun x => ‖g t x‖)
    have hMajor : MemLp major 2 volume := hgMem.norm.const_smul A
    have hDom (x : Space3) : ‖f t x * g t x‖ ≤ major x := by
      have hfBound : ‖f t x‖ ≤ A := (Complex.norm_real (f t x)).symm.trans_le (hBound x)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hfBound (norm_nonneg _)
    refine ⟨hMajor.mono' (hSmooth.continuous.aestronglyMeasurable.mul hgMem.aestronglyMeasurable)
      (Eventually.of_forall hDom), ?_⟩
    calc
      _ ≤ lpNorm major 2 volume := lpNorm_mono_real hMajor hDom
      _ = A * lpNorm (g t) 2 volume := by
        change lpNorm (A • (fun x => ‖g t x‖)) 2 volume = A * lpNorm (g t) 2 volume
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hA,
          lpNorm_norm hgMem.aestronglyMeasurable]
      _ ≤ A * C := mul_le_mul_of_nonneg_left hgBound hA
  have hAdd {f g : E → Function3} (hf : Uniform f) (hg : Uniform g) :
      Uniform (fun t x => f t x + g t x) := by
    obtain ⟨C, hC, hF⟩ := hf
    obtain ⟨D, hD, hG⟩ := hg
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    intro t ht
    obtain ⟨hfMem, hfBound⟩ := hF t ht
    obtain ⟨hgMem, hgBound⟩ := hG t ht
    exact ⟨hfMem.add hgMem, (lpNorm_add_le hfMem (by norm_num)).trans (add_le_add hfBound hgBound)⟩
  have hSum {ι : Type} [Fintype ι] (F : ι → E → Function3) (hF : ∀ i, Uniform (F i)) :
      Uniform (fun t x => ∑ i, F i t x) := by
    choose C hC hBound using hF
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
    intro t ht
    refine ⟨memLp_finsetSum _ (fun i _ => (hBound i t ht).1), ?_⟩
    change lpNorm (fun x => ∑ i, F i t x) 2 volume ≤ ∑ i, C i
    rw [show (fun x => ∑ i, F i t x) = ∑ i, F i t from funext fun x =>
      (Finset.sum_apply x _ _).symm]
    exact (lpNorm_sum_le (fun i _ => (hBound i t ht).1) (by norm_num)).trans
      (Finset.sum_le_sum fun i _ => (hBound i t ht).2)
  have hTerm (i j : RateIndex) : Uniform (fun t x => hessianTerm c u v (p t x) i j) := by
    obtain ⟨_, _, hV, hUV⟩ := hEntry hy hcoord i j
    have h₁ := hMul (hUV.mul (hR i)) (hRate j)
    have h₂ := hMul (hV.mul (FlightFrameAtInfinity.const (u.2 i))) (hRate j)
    have h₃ := hMul (hV.mul (FlightFrameAtInfinity.const (u.2 j))) (hRate i)
    let D (z : ValueCoordinates) := rateEntry c (DensityValues.ofCoords z) i j
    have he (t : E) (x : Space3) : hessianTerm c u v (p t x) i j =
        fderiv ℝ (fderiv ℝ D) (p t x).1 u.1 v.1 * (p t x).2 i * (p t x).2 j +
          fderiv ℝ D (p t x).1 v.1 * u.2 i * (p t x).2 j +
          fderiv ℝ D (p t x).1 v.1 * u.2 j * (p t x).2 i := by
      simp only [hessianTerm, hv, Pi.zero_apply, zero_mul, mul_zero, add_zero, D]
      ring
    simp_rw [he]
    exact hAdd (hAdd h₁ h₂) h₃
  obtain ⟨C, hC, hBound⟩ := hSum (fun i t x => ∑ j, hessianTerm c u v (p t x) i j)
    (fun i => hSum (fun j t x => hessianTerm c u v (p t x) i j) (hTerm i))
  refine ⟨C, hC, ?_⟩
  intro t ht
  have he : (fun x => fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (p t x) u v) =
      fun x => ∑ i, ∑ j, hessianTerm c u v (p t x) i j :=
    funext fun x => hessian_sum c u v (p t x) (hD t (hKI ht) x)
  exact he.symm ▸ hBound t ht

end QG.Scalar.Fields
