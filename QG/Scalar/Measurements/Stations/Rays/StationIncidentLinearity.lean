import QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSumSource
import QG.Scalar.Measurements.Stations.Cells.StationSourceTransport

/-! Linearity of the incident map and of the actual traces from the source tests.
No compatibility is required of the choices of Green representatives. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson Fields QG.Scalar.Geometry
open QG.Scalar.Geometry.DifferenceProof
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool} {H : Harmonics}

def StationCompactSource.combine (i j : StationCompactSource D) (a : ℝ) :
    StationCompactSource D :=
  ⟨a • i.val + j.val,by
    have hJ (l : Fin 2) : completeIn D (![i.val,j.val] l) := by
      fin_cases l
      · exact i.property
      · exact j.property
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul] using
      stationLaunch_complete_sum ![a,1] hJ⟩

namespace StationEnergyFamily

variable (U : StationEnergyFamily D positive)

/-- The source algebra is real. Equality of the incident representatives is
Lebesgue almost everywhere in the original, undilated momentum coordinates. -/
theorem incident_combine (i j : StationCompactSource D) (a : ℝ) :
    U.incident (i.combine j a) =ᵐ[volume] a • U.incident i + U.incident j := by
  let E : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hG : ContinuousOn D.g (Prod.fst ⁻¹' D.slab) :=
    E.continuous.comp_continuousOn (continuousOn_pi.mpr fun u => continuousOn_pi.mpr
      fun v => (wardBackground_smooth D u v).continuousOn)
  have hW (v : Label) : ContinuousOn (launchWardDirection D v).1 (Prod.fst ⁻¹' D.slab) ∧
      ContinuousOn (launchWardDirection D v).2 (Prod.fst ⁻¹' D.slab) :=
    ⟨((U.ward v).1 0).1.continuousOn,((U.ward v).1 0).2.continuousOn⟩
  let I : Fin 2 → StationCompactSource D := ![i,j]
  apply stationDual_unique (U.incident_valid _) (amplitude_add (amplitudeReal a (U.incident_valid i))
    (U.incident_valid j)) (U.dual (i.combine j a).slab)
  have ht := stationLaunch_initialDual_sum hG hW (J := fun l => (I l).val)
    (fun l => (I l).property) (fun l => U.incident_valid (I l)) (fun l => U.dual (I l).slab) ![a,1]
  change initialDual D (a • i.val + j.val) (a • U.incident i + U.incident j)
  simpa only [I,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul] using ht

/-- For a difference of compact sources both physical energy norms use
the same normalization as the initial Cauchy data. -/
theorem restored_difference (i j : StationCompactSource D) :
    normAmp (U.v (j.combine i (-1)).slab) ^ 2 = normAmp (U.v i.slab - U.v j.slab) ^ 2 := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hc := c.quantum
  let k := j.combine i (-1)
  have hk : U.incident k =ᵐ[volume] U.incident i - U.incident j := by
    simpa only [neg_one_smul,neg_add_eq_sub] using U.incident_combine j i (-1)
  have hw : faceWeight b (U.incident k) =ᵐ[volume]
      faceWeight b (U.incident i) - faceWeight b (U.incident j) := by
    filter_upwards [hk] with p hp
    simp only [faceWeight,weightedAmp,hp,Pi.sub_apply,smul_sub]
  have hi := (U.incident_weight i).1
  have hj := (U.incident_weight j).1
  have hx := (U.incident_weight k).1
  apply mul_left_cancel₀ (div_ne_zero hb.ne' hc.ne')
  rw [← U.incident_weight_dist,← U.incident_weight_norm,← ampLp_norm hx,
    ampLp_congr hx (amplitude_sub hi hj) hw,ampLp_sub hi hj]

/-- A dense family of physical reads and the skew form determine the
pointwise profile of every real combination of two compact sources. -/
theorem read_combine
    (hd : ∀ G, energyDomain positive D.B G → ∀ ε > (0:ℝ),
      ∃ i : StationCompactSource D, energyForm positive D.B (U.read H i.val-G) < ENNReal.ofReal ε)
    (hσ : ∀ i j : StationCompactSource D,
      2*c.hbar*(pairAmp (U.incident i) (U.incident j)).im =
        c.hbar*faceSigma D.B (U.read H i.val) (U.read H j.val))
    (i j : StationCompactSource D) (a : ℝ) :
    U.read H (i.combine j a).val = a • U.read H i.val + U.read H j.val := by
  have hb : 0 < D.B := D.regular.2.2.2.2.2.2.1
  apply faceSigma_separates hb (U.read_energy H i) (U.read_energy H j)
    (U.read_energy H (i.combine j a)) a
  intro G hG
  obtain ⟨u,hu⟩ := faceEnergy_approx hb (U.read_energy H) hd hG
  have hlim (k : StationCompactSource D) :=
    faceSigma_tendsto hb (U.read_energy H k) hG (fun _ : ℕ => U.read_energy H k)
      (fun n => U.read_energy H (u n)) tendsto_const_nhds hu
  apply tendsto_nhds_unique_of_eventuallyEq (hlim (i.combine j a))
    (((hlim i).const_mul a).add (hlim j))
  apply Eventually.of_forall
  intro n
  apply mul_left_cancel₀ c.quantum.ne'
  simp only [mul_add c.hbar, mul_left_comm c.hbar a, ← hσ]
  rw [realFrame_pair_congr (U.incident_combine i j a) EventuallyEq.rfl,
    pair_add_left (amplitudeReal a (U.incident_valid i)) (U.incident_valid j) (U.incident_valid _),
    pairRealLeft,Complex.add_im,Complex.im_ofReal_mul]
  ring


/-- Every element of the real graph span is represented by an individual
compact Ward source, even when the original Green choices were unrelated. -/
theorem incident_span
    (hread : ∀ (i j : StationCompactSource D) (a : ℝ),
      U.read H (i.combine j a).val = a • U.read H i.val + U.read H j.val) :
    ∀ p ∈ faceHalfSourceSpan (U.read_energy H) U.incident,
      ∃ k : StationCompactSource D, p = (faceHalf (U.read_energy H k).1,ampLp (U.incident k)) := by
  let f (i : StationCompactSource D) := (faceHalf (U.read_energy H i).1,ampLp (U.incident i))
  have hadd (i j : StationCompactSource D) (a : ℝ) : f (i.combine j a) = a • f i + f j := by
    apply Prod.ext
    · have hx {G : Profile} (hG : completed D.B G)
          (hg : G = a • U.read H i.val + U.read H j.val) :
          faceHalf hG = a • faceHalf (U.read_energy H i).1 + faceHalf (U.read_energy H j).1 := by
        subst G
        exact faceHalf_mul_add _ _ _
      exact hx (U.read_energy H _).1 (hread i j a)
    · have hi := U.incident_valid i
      have hj := U.incident_valid j
      change ampLp (U.incident (i.combine j a)) = a • ampLp (U.incident i) + ampLp (U.incident j)
      rw [ampLp_congr (U.incident_valid _) (amplitude_add (amplitudeReal a hi) hj)
        (U.incident_combine i j a),ampLp_add (amplitudeReal a hi) hj,real_smul_amp,ampLp_smul _ hi]
      rfl
  let i₀ : StationCompactSource D := ⟨_,stationLaunch_complete_sum (D := D) (J := fun _ : Fin 0 => 0)
    (fun _ => 0) (fun i => i.elim0)⟩
  let z₀ := i₀.combine i₀ (-1)
  have hz : f z₀ = 0 := by
    dsimp only [z₀]
    rw [hadd,neg_one_smul,neg_add_cancel]
  intro p hp
  change p ∈ Submodule.span ℝ (range f) at hp
  change ∃ k, p = f k
  induction hp using Submodule.span_induction with
  | mem p hp => exact (mem_range.mp hp).imp fun _ h => h.symm
  | zero => exact ⟨z₀,hz.symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact ⟨i.combine j 1,by rw [hadd,one_smul]⟩
  | smul a x _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i.combine z₀ a,by rw [hadd,hz,add_zero]⟩

end StationEnergyFamily
end QG.Scalar.Measurements.Stations
