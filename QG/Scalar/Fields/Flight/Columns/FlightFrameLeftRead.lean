import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftForm
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftSpectrum
import QG.Scalar.Fields.Flight.Columns.FlightFrameRowBounds

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Phase" => Space3 × Space3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

theorem flight_frame_left_read (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {A : Component → E → ℝ → Op} (h : ∀ j, FlightFrameLeftForm I K (A j)) :
    ∃ T : ℕ → ℝ, (∀ r, 0 ≤ T r) ∧ ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l → ∀ y p : Space3,
    ∃ R : Component → Phase → ℂ,
      (∀ j d k, PilotGrazingSymbolBounds l d k 0 0 T (R j)) ∧
      ∀ (f : Component → Env) (D : Env),
      (∀ x, D x = pilotGrazingLeftRow l y p R f x) →
        ⇑(∑ j, A j t l ((faceFlatComplexFourier (f j)).toLp 2 volume)) =ᵐ[volume]
          ⇑(faceFlatComplexFourier D) := by
  classical
  choose ι hι q c a b hq ha hc hb hRead using h
  let rowFintype (j : Component) : Fintype (ι j) := hι j
  choose T hT0 hT using fun j => flight_frame_row_bounds hI hK hKI (hq j) (ha j) (hc j)
  let S (r : ℕ) : ℝ := ∑ j, T j r
  have hS (j : Component) (r : ℕ) : T j r ≤ S r :=
    Finset.single_le_sum (fun i _ => hT0 i r) (Finset.mem_univ j)
  refine ⟨S, fun r => Finset.sum_nonneg (fun j _ => hT0 j r), ?_⟩
  intro t ht l hl y p
  let R (j : Component) (z : Phase) :=
    ∑ i, (q j i t (y + z.1) : ℂ) * (b j i l * a j i (p + z.2))
  refine ⟨R, ?_, ?_⟩
  · intro j d k
    obtain ⟨hs, hInner, hOuter⟩ :=
      hT j (fun i => b j i l) (fun i => hb j i l hl) t ht (y,p) l d k
    refine ⟨hs, fun r z hz => (hInner r z hz).trans (hS j r), fun r z hz => ?_⟩
    exact (hOuter r z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hS j r) (by simp)) (by positivity))
  intro f D hD
  have hCoeff (j : Component) (i : ι j) :
      ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
        ∀ x, (c j i : ℂ) + radialAngularInverse d x = (q j i t x : ℂ) := by
    have hDiff : FlightFrameCoefficient I (fun t x => q j i t x - c j i) := hq j i
    obtain ⟨_, _, hPrice⟩ := hDiff.moments hI hK hKI 0
    obtain ⟨d, hd, hi, he, _⟩ := hPrice t ht
    refine ⟨d, hd, hi, fun x => ?_⟩
    rw [he, Complex.ofReal_sub]
    ring
  choose d hd hdi he using hCoeff
  let F (j : Component) := faceFlatComplexFourier (f j)
  let u (j : Component) : FourierLp := (F j).toLp 2 volume
  let aScale (j : Component) (i : ι j) (k : Space3) := a j i ((l^2)⁻¹ • k)
  let aWeighted (j : Component) (i : ι j) (k : Space3) := b j i l * aScale j i k
  let P (j : Component) (i : ι j) := flightFramePositionOp (fun x => (q j i t x : ℂ))
  let Q (j : Component) (i : ι j) : Op :=
    b j i l • (P j i ∘L flightFrameMomentumOp (aScale j i))
  let v (j : Component) (i : ι j) (k : Space3) := aWeighted j i k * F j k
  let W (j : Component) (i : ι j) := flightFrameSpatialProduct (c j i : ℂ) (d j i) (v j i)
  have hTerm (j : Component) (i : ι j) : ⇑(Q j i (u j)) =ᵐ[volume] W j i := by
    obtain ⟨C, _, hScaled⟩ := flight_frame_scaled_multiplier (ha j i) (hc j i)
    obtain ⟨hMeas, hBound, _, hRep⟩ := hScaled ((l^2)⁻¹)
    have hWeightedMeas : Measurable (aWeighted j i) := measurable_const.mul hMeas
    have hWeightedBound (k : Space3) : ‖aWeighted j i k‖ ≤ C := by
      dsimp only [aWeighted]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb j i l hl)).trans (hBound k)
    obtain ⟨_, hWeighted⟩ := flight_frame_momentum_op hWeightedMeas hWeightedBound
    have hPush :
        b j i l • flightFrameMomentumOp (aScale j i) (u j) =
          flightFrameMomentumOp (aWeighted j i) (u j) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (b j i l) (flightFrameMomentumOp (aScale j i) (u j)),
        hRep (u j), hWeighted (u j)] with k hSmul hEval hWeightedEval
      change flightFrameMomentumOp (aScale j i) (u j) k = aScale j i k * u j k at hEval
      simp only [hSmul, Pi.smul_apply, hEval, hWeightedEval, aWeighted, smul_eq_mul, mul_assoc]
    have hInput :
        ⇑(flightFrameMomentumOp (aWeighted j i) (u j)) =ᵐ[volume] v j i :=
      (hWeighted (u j)).trans (((F j).coeFn_toLp 2 volume).mono fun k hk => by
        change aWeighted j i k * u j k = aWeighted j i k * F j k
        rw [hk])
    obtain ⟨_, _, hMultiplier⟩ := (hq j i).multiplier hI hK hKI
    obtain ⟨_, hSpatialMeas, hSpatialBound, _⟩ := hMultiplier t ht
    change ⇑(b j i l • P j i (flightFrameMomentumOp (aScale j i) (u j))) =ᵐ[volume] W j i
    rw [← map_smul, hPush]
    exact flight_frame_position_action hSpatialMeas hSpatialBound (hd j i) (hdi j i) (he j i) hInput
  have hRow (j : Component) : ⇑(A j t l (u j)) =ᵐ[volume] fun k => ∑ i, W j i k := by
    rw [hRead j t ht l hl]
    exact flight_frame_op_sum Finset.univ (fun i _ => hTerm j i)
  have hEval : ⇑(∑ j, A j t l (u j)) =ᵐ[volume] fun k => ∑ j, ∑ i, W j i k := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => A j t l (u j)), ae_all_iff.mpr hRow]
      with k hSum hRows
    rw [hSum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => hRows j)
  have hGrowth (j : Component) (i : ι j) : (aWeighted j i).HasTemperateGrowth := by
    have hScale : (fun k : Space3 => (l^2)⁻¹ • k).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const (l^2)⁻¹).fun_smul Function.HasTemperateGrowth.id'
    exact (Function.HasTemperateGrowth.const (b j i l)).fun_mul
      (((hc j i).hasTemperateGrowth (ha j i)).comp hScale)
  have hSymbol (j : Component) (x k : Space3) :
      R j (x-y,(l^2)⁻¹ • k-p) =
        ∑ i, ((c j i : ℂ) + radialAngularInverse (d j i) x) * aWeighted j i k := by
    simp only [R, aWeighted, aScale, he, show y + (x-y) = x by abel,
      show p + ((l^2)⁻¹ • k-p) = (l^2)⁻¹ • k by abel]
  have hSpectrum := flight_frame_left_spectrum hD aWeighted d (fun j i => (c j i : ℂ))
    hGrowth (fun j i => ⟨hd j i, hdi j i⟩) hSymbol
  exact hEval.trans hSpectrum.symm

end QG.Scalar.Fields
