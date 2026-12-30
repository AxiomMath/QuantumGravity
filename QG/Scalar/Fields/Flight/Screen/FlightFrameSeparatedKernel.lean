import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedEntry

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

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

open private frameConvolution_weighted from QG.Scalar.Fields.Flight.Screen.FlightFrameConvolution

theorem flight_frame_separated_kernel {ι : Type} [Fintype ι]
    {i j : ι → Component} {a d : ι → Space3 → ℂ} {q : ι → Factor}
    (hd : ∀ n, Measurable (d n) ∧ Integrable (d n))
    (ha : ∀ n, Measurable (a n) ∧ ∃ C : ℝ, ∀ k, ‖a n k‖ ≤ C)
    (h : ∀ n, FlightFrameSeparatedEntry (i n) (j n) (a n) (d n) (q n)) :
    ∀ u : amplitudeSpace, ∀ᵐ k ∂volume,
      frameRep ((∑ n, q n).1 u).val k = radialMeshFibreProjection k
        ((radialAngularFactor : ℂ) • ∫ η : Space3, ∑ n, (Pi.single (i n)
          (d n η * conj (a n (-(k-η)) * frameRep u.val (-(k-η)) (j n))) : Fibre)) := by
  intro u
  let A (n : ι) (k : Space3) := a n k * frameRep u.val k (j n)
  let K (n : ι) (k η : Space3) := d n η * conj (A n (-(k-η)))
  let S (n : ι) : ℂ →L[ℂ] Fibre := ContinuousLinearMap.single ℂ (fun _ : Component => ℂ) (i n)
  have hMeas (n : ι) : Measurable (A n) :=
    (ha n).1.mul ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Component => ℂ) (j n)).continuous.measurable.comp
      (Lp.stronglyMeasurable u.val).measurable)
  have hMem (n : ι) : MemLp (A n) 2 volume := by
    obtain ⟨C, hC⟩ := (ha n).2
    have hRep : MemLp (fun k => frameRep u.val k (j n)) 2 volume :=
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Component => ℂ) (j n)).comp_memLp u.val
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine (hRep.const_smul C).mono (hMeas n).aestronglyMeasurable (.of_forall fun k => ?_)
    change ‖a n k * frameRep u.val k (j n)‖ ≤ ‖C • frameRep u.val k (j n)‖
    rw [norm_mul, norm_smul, Real.norm_of_nonneg hC₀]
    exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
  have hIntegrable (n : ι) : ∀ᵐ k ∂volume, Integrable (K n k) := by
    have hConv := frameConvolution_weighted (u := A n) (hd n).1 (hMeas n) (b := 0) le_rfl 0
      (by simpa only [pow_zero, one_mul] using (hd n).2.norm)
      (by simpa only [pow_zero, one_smul] using hMem n)
    simpa only [K, pow_zero, one_smul] using hConv.1
  have hRepSum (s : Finset ι) :
      frameRep (∑ n ∈ s, (q n).1 u : amplitudeSpace).val =ᵐ[volume]
        ∑ n ∈ s, frameRep ((q n).1 u).val := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Submodule.coe_zero] using realFrame_rep_zero
    | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      exact (frameRep_add _ _).trans (EventuallyEq.rfl.add ih)
  have hSumApply : (∑ n, q n).1 u = ∑ n, (q n).1 u := by
    rw [Prod.fst_sum, sum_apply]
  rw [hSumApply]
  filter_upwards [hRepSum Finset.univ, ae_all_iff.mpr hIntegrable,
    ae_all_iff.mpr (fun n => (h n).1 u)] with k hk hInt hEntry
  have hIntegral : (∫ η, ∑ n, S n (K n k η)) = ∑ n, S n (∫ η, K n k η) := by
    rw [integral_finsetSum Finset.univ (fun n _ => (S n).integrable_comp (hInt n))]
    exact Finset.sum_congr rfl fun n _ => (S n).integral_comp_comm (hInt n)
  have hProject (w : ι → Fibre) : (∑ n, radialMeshFibreProjection k (w n)) =
      radialMeshFibreProjection k (∑ n, w n) := by
    funext b
    simp only [radialMeshFibreProjection, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  calc
    _ = ∑ n, frameRep ((q n).1 u).val k := by
      simpa only [Finset.sum_apply] using hk
    _ = ∑ n, radialMeshFibreProjection k
          (S n ((radialAngularFactor : ℂ) • ∫ η, K n k η)) :=
      Finset.sum_congr rfl fun n _ => hEntry n
    _ = ∑ n, radialMeshFibreProjection k
          ((radialAngularFactor : ℂ) • S n (∫ η, K n k η)) :=
      Finset.sum_congr rfl fun n _ => congrArg (radialMeshFibreProjection k) ((S n).map_smul _ _)
    _ = _ := by
      change _ = radialMeshFibreProjection k ((radialAngularFactor : ℂ) • ∫ η, ∑ n, S n (K n k η))
      rw [hIntegral, Finset.smul_sum, hProject]

end QG.Scalar.Fields
