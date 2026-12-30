import QG.Scalar.Fields.Flight.Columns.FlightFrameCompositionError
import QG.Scalar.Fields.Flight.Columns.FlightFrameWordSpectrum

/-! The finite left composition formula in `sp:III:frame-endcalc`, with the complete
angular normalization, for a spectral coefficient and a compact momentum multiplier. At s =
l⁻² the error gains two inverse powers of l per omitted derivative. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open private cartesian_mul_integrable_ae from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

def flightFrameComposition (a d u : Space3 → ℂ) (N : ℕ) (s : ℝ) (k : Space3) : ℂ :=
  ∑ j ∈ Finset.range (N+1), ∑ v : Fin j → Axis,
    (s:ℂ)^j * radialAngularProductSpectrum (flightFrameWordSpectrum d j v)
      (fun r => flightFrameMomentumJet a j v (s • r) * u r) k

private theorem flight_frame_composition_eq {a d u : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hd : Measurable d) (hu : Measurable u) (hu₂ : MemLp u 2 volume)
    {N : ℕ} (hi : Integrable (fun q : Space3 => (1+‖q‖)^(N+1) * ‖d q‖)) (s : ℝ) :
    (fun k => a (s • k) * radialAngularProductSpectrum d u k - flightFrameComposition a d u N s k)
      =ᵐ[volume] (fun k => (radialAngularFactor:ℂ) * ∫ q,
        flightFrameCompositionError a N s k q * d q * u (k-q)) := by
  let v (j : ℕ) (i : Fin j → Axis) (r : Space3) := flightFrameMomentumJet a j i (s • r) * u r
  let K (k : Space3) (j : ℕ) (i : Fin j → Axis) (q : Space3) :=
    (s:ℂ)^j * (flightFrameWordSpectrum d j i q * v j i (k-q))
  have hd₁ : Integrable d := by
    refine hi.mono' hd.aestronglyMeasurable (.of_forall fun q => ?_)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hWord : ∀ᵐ k ∂volume, ∀ j ∈ Finset.range (N+1), ∀ i, Integrable (K k j i) := by
    refine (ae_ball_iff (Finset.range (N+1)).countable_toSet).mpr fun j hj => ?_
    refine ae_all_iff.mpr fun i => ?_
    obtain ⟨hm,hI,_⟩ := flight_frame_word_spectrum hd hi (Finset.mem_range.mp hj).le i
    obtain ⟨hJ,hC⟩ := flight_frame_momentum_jet ha hc j i
    have hM : Measurable (v j i) :=
      (hJ.continuous.measurable.comp (continuous_id.const_smul s).measurable).mul hu
    obtain ⟨B,hB,hBound⟩ := hC.exists_bound_iteratedFDeriv hJ 0
    have hv : MemLp (v j i) 2 volume := by
      refine (hu₂.const_smul B).mono hM.aestronglyMeasurable (.of_forall fun k => ?_)
      change ‖flightFrameMomentumJet a j i (s • k) * u k‖ ≤ ‖B • u k‖
      rw [norm_mul,norm_smul,Real.norm_of_nonneg hB]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [norm_iteratedFDeriv_zero] using hBound 0 le_rfl (s • k)
    filter_upwards [cartesian_mul_integrable_ae hm hM hI hv] with k hk
    exact hk.const_mul _
  filter_upwards [cartesian_mul_integrable_ae hd hu hd₁ hu₂,hWord] with k hk hw
  let L (q : Space3) := a (s • k) * (d q * u (k-q))
  have hL : Integrable L := hk.const_mul _
  have hsum (j) (hj : j ∈ Finset.range (N+1)) :
      Integrable (fun q => ∑ i : Fin j → Axis, K k j i q) :=
    integrable_finsetSum _ fun i _ => hw j hj i
  have he (q : Space3) : flightFrameCompositionError a N s k q * d q * u (k-q) =
      L q - ∑ j ∈ Finset.range (N+1), ∑ i : Fin j → Axis, K k j i q := by
    simp only [flightFrameCompositionError,L,sub_mul,Finset.sum_mul]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    dsimp only [K,v,flightFrameWordSpectrum]
    ring
  simp_rw [he]
  rw [integral_sub hL (integrable_finsetSum _ hsum),integral_finsetSum _ hsum,mul_sub]
  change a (s • k) * ((radialAngularFactor:ℂ) * ∫ q, d q * u (k-q)) - _ = _
  congr 1
  · dsimp only [L]
    rw [integral_const_mul,mul_left_comm]
  rw [flightFrameComposition,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (fun i _ => hw j hj i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (s:ℂ)^j * ((radialAngularFactor:ℂ) * ∫ q,
    flightFrameWordSpectrum d j i q * v j i (k-q)) = _
  dsimp only [K]
  rw [integral_const_mul,mul_left_comm]

theorem flight_frame_composition {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {s : ℝ}, 0 ≤ s → ∀ {d u : Space3 → ℂ}, Measurable d →
    Measurable u → MemLp u 2 volume →
    let h := fun q : Space3 => (1+‖q‖)^(N+1) * ‖d q‖
    let R := fun k => a (s • k) * radialAngularProductSpectrum d u k -
      flightFrameComposition a d u N s k
    Integrable h → MemLp R 2 volume ∧
      lpNorm R 2 volume ≤ C * lpNorm h 1 volume * lpNorm u 2 volume * s^(N+1) := by
  obtain ⟨C,hC,hError⟩ := flight_frame_composition_error ha hc N
  refine ⟨C,hC,?_⟩
  intro s hs d u hd hu hu₂ h R hi
  obtain ⟨hR,hP⟩ := hError hs hd hu hu₂ hi
  have he := flight_frame_composition_eq ha hc hd hu hu₂ hi s
  refine ⟨hR.ae_eq he.symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
  exact hP

end QG.Scalar.Fields
