import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutMixedDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpatialRateJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalAccelerationRegularity
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutPhysicalEquation

/-! A third classical spacetime derivative from the physical reduced equation. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierSpacetime_contDiffOn_of_partials from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity

private theorem carrier_timeDeriv_of_d4 {F : Four → ℝ} {t : ℝ} {x : Space3}
    (hF : DifferentiableAt ℝ F (t,x)) :
    HasDerivAt (fun τ => F (τ,x)) (d4 F 0 (t,x)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem carrier_spaceDeriv_of_d4 {F : Four → ℝ} {t : ℝ} {x : Space3}
    (hF : DifferentiableAt ℝ F (t,x)) (i : Axis) :
    HasLineDerivAt ℝ (fun y => F (t,y)) (d4 F i.succ (t,x)) x (axis i) := by
  have hAxis : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add x
  have hLine : HasDerivAt (fun s : ℝ => (t,x+s • axis i)) (unit4 i.succ) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk hAxis
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)

private theorem carrier_hasDerivAt_affine_of_line {F : Space3 → ℝ} {x v : Space3} {s a : ℝ}
    (h : HasLineDerivAt ℝ F a (x + s • v) v) :
    HasDerivAt (fun y : ℝ => F (x + y • v)) a s := by
  change HasDerivAt (fun y : ℝ => F ((x + s • v) + y • v)) a 0 at h
  have hs : HasDerivAt (fun y : ℝ => y - s) 1 s := (hasDerivAt_id s).sub_const s
  have h' := h.comp_of_eq s hs (show 0 = s - s by simp)
  convert h' using 1
  · funext y
    change F (x + y • v) = F (x + s • v + (y-s) • v)
    rw [add_assoc, ← add_smul, add_sub_cancel]
  · simp

set_option maxRecDepth 9000 in
set_option maxHeartbeats 25000000 in
theorem CarrierUncutComparison.configuration_contDiffOn_three
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ : ℝ) (j : ReducedComponent) :
    ContDiffOn ℝ 3 (fun p : Four => (evalMode Q (sourceDensity 2 (a j + U.increment p.1 j)) θ p.2).re)
      (Ioo (-ρ) ρ ×ˢ (univ : Set Space3)) := by
  let I := Ioo (-ρ) ρ
  let J := I ×ˢ (univ : Set Space3)
  have hI : IsOpen I := isOpen_Ioo
  have hJ : IsOpen J := hI.prod isOpen_univ
  have hJO : J ⊆ Icc (-ρ) ρ ×ˢ (univ : Set Space3) := fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩
  let Z (k : ReducedComponent) (p : Four) := (evalMode Q (sourceDensity 2 (a k + U.increment p.1 k)) θ p.2).re
  let R (k : ReducedRate) (p : Four) := (evalMode Q (fun l ξ => U.state p.1 (.inr k) (l,ξ)) θ p.2).re
  let W (i : Axis) (k : ReducedRate) (p : Four) := (evalMode Q (fun l ξ => U.gradient p.1 i (.inr k) (l,ξ)) θ p.2).re
  have hZ (k : ReducedComponent) : ContDiffOn ℝ 2 (Z k) J :=
    (hU.configuration_contDiffOn_two hEntrance θ k).1
  have hR0 (p : Four) (hp : p ∈ J) (k : ReducedRate) : d4 (Z k.2) k.1 p = R k p :=
    (hU.configuration_contDiffOn_two hEntrance θ k.2).2.1 p hp k.1
  have hR (k : ReducedRate) : ContDiffOn ℝ 1 (R k) J := by
    refine ((hZ k.2).fderiv_of_isOpen hJ (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := unit4 k.1)) |>.congr ?_
    exact fun p hp => (hR0 p hp k).symm
  have hW0 (p : Four) (hp : p ∈ J) (i : Axis) (k : ReducedRate) : d4 (R k) i.succ p = W i k p := by
    have he : d4 (Z k.2) k.1 =ᶠ[𝓝 p] R k :=
      (show ∀ᶠ q in 𝓝 p, q ∈ J from hJ.mem_nhds hp).mono fun q hq => hR0 q hq k
    rw [d4, ← he.fderiv_eq (𝕜 := ℝ)]
    exact (hU.configuration_contDiffOn_two hEntrance θ k.2).2.2 p hp i.succ k.1
  have hW (i : Axis) (k : ReducedRate) : ContinuousOn (W i k) J :=
    (((hR k).fderiv_of_isOpen hJ (m := 0) (by norm_num)).continuousOn.clm_apply continuousOn_const).congr
      (fun p hp => (hW0 p hp i k).symm)
  have hSpatial (i : Axis) (k : ReducedRate) := hU.exists_spatialFDeriv_gradient_readout θ i (.inr k)
  choose D hDC hD using hSpatial
  let E (p : Four) : PhysicalAccelerationInput := (fun k => Z k p, fun k => R k p, fun i b => W i (b,j) p)
  let Acc (e : PhysicalAccelerationInput) := reducedAcceleration c e.1 j e.2.1 e.2.2
  let T (b : Index) : Four → ℝ := Fin.cases (fun p : Four => Acc (E p)) (fun i => W i (0,j)) b
  have hEC : ContinuousOn E J :=
    (continuousOn_pi.mpr fun k => (hZ k).continuousOn).prodMk
      ((continuousOn_pi.mpr fun k => (hR k).continuousOn).prodMk
        (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun b => hW i (b,j)))
  have hEI : MapsTo E J physicalAccelerationDomain := fun p hp =>
    (lt_of_le_of_lt (U.inverse_time_neg ha (Ioo_subset_Icc_self hp.1) θ p.2) (by norm_num)).ne
  have hAcc : ContDiffOn ℝ 1 Acc physicalAccelerationDomain := physicalAcceleration_contDiffOn c j
  have hAccD : ContinuousOn (fderiv ℝ Acc) physicalAccelerationDomain :=
    (hAcc.fderiv_of_isOpen isOpen_physicalAccelerationDomain (m := 0) (by norm_num)).continuousOn
  have hTC (b : Index) : ContinuousOn (T b) J :=
    Fin.cases (hAcc.continuousOn.comp hEC hEI) (fun i => hW i (0,j)) b
  have hTime (b : Index) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasDerivAt (fun τ => R (b,j) (τ,x)) (T b (t,x)) t := by
    induction b using Fin.cases with
    | zero => exact U.hasDerivAt_velocity_readout ha ht θ x j
    | succ i =>
      have hp : (t,x) ∈ J := ⟨ht,mem_univ _⟩
      have h₁ : d4 (R (i.succ,j)) 0 (t,x) = d4 (d4 (Z j) i.succ) 0 (t,x) := by
        have hEq : R (i.succ,j) =ᶠ[𝓝 (t,x)] d4 (Z j) i.succ :=
          (show ∀ᶠ q in 𝓝 (t,x), q ∈ J from hJ.mem_nhds hp).mono fun q hq => (hR0 q hq (i.succ,j)).symm
        simp only [d4, hEq.fderiv_eq (𝕜 := ℝ)]
      have h₂ : d4 (d4 (Z j) 0) i.succ (t,x) = W i (0,j) (t,x) :=
        (hU.configuration_contDiffOn_two hEntrance θ j).2.2 _ hp i.succ 0
      have hEq := h₁.trans ((QG.Scalar.Geometry.ADM.d4_comm_at
        ((hZ j).contDiffAt (hJ.mem_nhds hp)) i.succ 0).trans h₂)
      exact (carrier_timeDeriv_of_d4 (((hR (i.succ,j)).contDiffAt (hJ.mem_nhds hp)).differentiableAt
        one_ne_zero)).congr_deriv hEq
  let E' (i : Axis) (p : Four) : PhysicalAccelerationInput :=
    (fun k => R (i.succ,k) p, fun k => W i k p, fun k b => D k (b,j) p (axis i))
  have hE'C (i : Axis) : ContinuousOn (E' i) J :=
    (continuousOn_pi.mpr fun k => (hR (i.succ,k)).continuousOn).prodMk
      ((continuousOn_pi.mpr fun k => hW i k).prodMk (continuousOn_pi.mpr fun k =>
        continuousOn_pi.mpr fun b => ((hDC k (b,j)).mono hJO).clm_apply continuousOn_const))
  have hSpaceR (i : Axis) (b : ReducedRate) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasLineDerivAt ℝ (fun y => R b (t,y)) (W i b (t,x)) x (axis i) := by
    have hp : (t,x) ∈ J := ⟨ht,mem_univ _⟩
    exact (carrier_spaceDeriv_of_d4 (((hR b).contDiffAt (hJ.mem_nhds hp)).differentiableAt
      one_ne_zero) i).congr_deriv (hW0 _ hp i b)
  have hSpaceZ (i : Axis) (b : ReducedComponent) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasLineDerivAt ℝ (fun y => Z b (t,y)) (R (i.succ,b) (t,x)) x (axis i) := by
    have hp : (t,x) ∈ J := ⟨ht,mem_univ _⟩
    exact (carrier_spaceDeriv_of_d4 (((hZ b).contDiffAt (hJ.mem_nhds hp)).differentiableAt
      (by norm_num)) i).congr_deriv (hR0 _ hp (i.succ,b))
  let H (i : Axis) (b : Index) (p : Four) : ℝ := Fin.cases
    (fderiv ℝ Acc (E p) (E' i p)) (fun k => D k (0,j) p (axis i)) b
  have hHC (i : Axis) (b : Index) : ContinuousOn (H i b) J := Fin.cases
    ((hAccD.comp hEC hEI).clm_apply (hE'C i))
    (fun k => ((hDC k (0,j)).mono hJO).clm_apply continuousOn_const) b
  have hSpaceT (i : Axis) (b : Index) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasLineDerivAt ℝ (fun y => T b (t,y)) (H i b (t,x)) x (axis i) := by
    induction b using Fin.cases with
    | zero =>
      have hp : (t,x) ∈ J := ⟨ht,mem_univ _⟩
      have hED : HasDerivAt (fun s : ℝ => E (t,x+s • axis i)) (E' i (t,x)) 0 :=
        (hasDerivAt_pi.mpr fun k => hSpaceZ i k t ht x).prodMk
          ((hasDerivAt_pi.mpr fun k => hSpaceR i k t ht x).prodMk
            (hasDerivAt_pi.mpr fun k => hasDerivAt_pi.mpr fun b =>
              (hD k (b,j) t (Ioo_subset_Icc_self ht) x).hasLineDerivAt (v := axis i)))
      have hAD : HasFDerivAt Acc (fderiv ℝ Acc (E (t,x))) (E (t,x)) :=
        ((hAcc.contDiffAt (isOpen_physicalAccelerationDomain.mem_nhds (hEI hp))).differentiableAt
          one_ne_zero).hasFDerivAt
      exact hAD.comp_hasDerivAt_of_eq 0 hED (by simp)
    | succ k => exact (hD k (0,j) t (Ioo_subset_Icc_self ht) x).hasLineDerivAt (v := axis i)
  have hWTime (i : Axis) (b : Index) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasDerivAt (fun τ => W i (b,j) (τ,x)) (H i b (t,x)) t := by
    let pull (p : ℝ × ℝ) : Four := (p.1,x + p.2 • axis i)
    have hPull : Continuous pull := by fun_prop
    have hMap : MapsTo pull (I ×ˢ (univ : Set ℝ)) J := fun _ hp => ⟨hp.1,mem_univ _⟩
    have hDer := hasDerivAt_spaceRate_of_timeRate hI (ordConnected_Ioo : OrdConnected I)
      (F := R (b,j) ∘ pull) (A := T b ∘ pull) (B := W i (b,j) ∘ pull) (C := H i b ∘ pull)
      ((hTC b).comp hPull.continuousOn hMap) ((hHC i b).comp hPull.continuousOn hMap)
      (fun s hs y => hTime b s hs (x+y • axis i))
      (fun s hs y => carrier_hasDerivAt_affine_of_line (hSpaceR i (b,j) s hs (x+y • axis i)))
      (fun s hs y => carrier_hasDerivAt_affine_of_line (hSpaceT i b s hs (x+y • axis i))) ht 0
    simpa [pull] using hDer
  have hW1 (i : Axis) (b : Index) : ContDiffOn ℝ 1 (W i (b,j)) J := by
    let P (k : Index) : Four → ℝ := Fin.cases (H i b) (fun l p => D i (b,j) p (axis l)) k
    have hPC (k : Index) : ContinuousOn (P k) J := Fin.cases (hHC i b)
      (fun l => ((hDC i (b,j)).mono hJO).clm_apply continuousOn_const) k
    exact (carrierSpacetime_contDiffOn_of_partials hI (n := 0) (by simp)
      (fun k => contDiffOn_zero.mpr (hPC k)) (hWTime i b)
      (fun t ht x => (hD i (b,j) t (Ioo_subset_Icc_self ht) x).differentiableAt)
      (fun t ht x l => (hD i (b,j) t (Ioo_subset_Icc_self ht) x).hasLineDerivAt (v := axis l))).1
  have hE : ContDiffOn ℝ 1 E J :=
    (contDiffOn_pi.mpr fun k => (hZ k).of_le (by norm_num)).prodMk
      ((contDiffOn_pi.mpr hR).prodMk (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun b => hW1 i b))
  have hT (b : Index) : ContDiffOn ℝ 1 (T b) J :=
    Fin.cases (hAcc.comp hE hEI) (fun i => hW1 i 0) b
  have hR2 (b : Index) : ContDiffOn ℝ 2 (R (b,j)) J := by
    let P (k : Index) : Four → ℝ := Fin.cases (T b) (fun i => W i (b,j)) k
    have hP (k : Index) : ContDiffOn ℝ 1 (P k) J := Fin.cases (hT b) (fun i => hW1 i b) k
    have hSpatial t (ht : t ∈ I) x : DifferentiableAt ℝ (fun y => R (b,j) (t,y)) x :=
      (((hR (b,j)).contDiffAt (hJ.mem_nhds ⟨ht,mem_univ _⟩)).differentiableAt one_ne_zero).comp x
        ((differentiableAt_const t).prodMk differentiableAt_id)
    simpa only [one_add_one_eq_two] using (carrierSpacetime_contDiffOn_of_partials hI
      (n := 1) (by simp) hP (hTime b) hSpatial (fun t ht x i => hSpaceR i (b,j) t ht x)).1
  have hSpatial t (ht : t ∈ I) x : DifferentiableAt ℝ (fun y => Z j (t,y)) x :=
    (((hZ j).contDiffAt (hJ.mem_nhds ⟨ht,mem_univ _⟩)).differentiableAt (by norm_num)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hFull := (carrierSpacetime_contDiffOn_of_partials hI (n := 2) (by simp) hR2
    (fun t ht x => U.hasDerivAt_configuration_readout ht j θ x) hSpatial
    (fun t ht x i => hSpaceZ i j t ht x)).1
  convert hFull using 1
  norm_num

end QG.Scalar.Geometry.AuxiliaryPrice
