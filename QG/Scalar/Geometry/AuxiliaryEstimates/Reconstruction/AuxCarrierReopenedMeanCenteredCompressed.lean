import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanCenteredFlight
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowMean

/-! Recenter the exact old compressed affine wave at the physical offer. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

/-- The exact compressed first-flight wave after translating its time
origin. The fixed spatial entrance rate contributes its own value,
divergence and ordinary gradient of the divergence. -/
theorem carrierRealMean_homogeneous_of_centered_compressed
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q t₀ : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (j : ReducedComponent) (g₀ : Axis → CylinderL2)
    {R T h : ℝ} (hT : |h| < T) (hRoom : |t₀| + T < R)
    (htraj : ∀ r ∈ Ioo (-R) R,
      let X := configurationSources s n a (u r)
      HasDerivAt u (cylinderCompressedField P M s n Q a (u r)) r ∧
      P.Fits s X ∧ M.Fits s X ∧ ‖cylinderMassSource M s X‖ ≤ 1 / 2 ∧
      (∀ k, cylinderCut n (u r k) = u r k) ∧
      ∀ i : Axis, u r (.inr (i.succ,j)) =
        cylinderCut n (g₀ i) + cylinderCutDerivative Q n i (u r (.inl j)))
    (A C B G D E : ℝ)
    (hRate : ∀ r ∈ Ioo (-R) R, ∀ k x,
      |(carrierCutMeanReadout n x (u r (.inr k))).re| ≤ A)
    (hTailR : ∀ x i, |(carrierCutMeanReadout n x (g₀ i)).re| ≤ C)
    (hForce : ∀ r ∈ Ioo (-R) R, ∀ x,
      let F := fun _ : ℝ => cylinderCompressedWaveForcing P M s n Q a (u r) j
      |carrierRealMean n F 0 x| ≤ B ∧ ‖carrierCutRealMeanGradient n F (0,x)‖ ≤ G)
    (hTailF : ∀ x,
      let F := fun _ : ℝ => ∑ i : Axis, cylinderCutDerivative Q n i (g₀ i)
      |carrierRealMean n F 0 x| ≤ D ∧ ‖carrierCutRealMeanGradient n F (0,x)‖ ≤ E)
    (x : Space3) :
    let L := A + max C 0 + |h| * ((B + D) + T * (G + E))
    |carrierRealMean n (fun y => cylinderCutWaveCos Q n y (u t₀ (.inr (0,j)))) h x| ≤ L ∧
    ∀ i : Axis, |carrierCutRealMeanGradient n
      (fun y => cylinderCutWaveSine Q n y (u t₀ (.inr (0,j)))) (h,x) (axis i)| ≤ L := by
  let z (y : ℝ) := u (t₀+y) (.inl j)
  let v (y : ℝ) := u (t₀+y) (.inr (0,j))
  let F₀ (y : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u (t₀+y)) j
  let A₀ := ∑ i : Axis, cylinderCutDerivative Q n i (g₀ i)
  let F (y : ℝ) := F₀ y + A₀
  have hT₀ : 0 ≤ T := (abs_nonneg h).trans hT.le
  have hSub (y : ℝ) (hy : y ∈ Icc (-T) T) : t₀+y ∈ Ioo (-R) R :=
    abs_lt.mp ((abs_add_le _ _).trans_lt ((add_le_add_right (abs_le.mpr hy) _).trans_lt hRoom))
  have hu : ContinuousOn u (Ioo (-R) R) := fun r hr =>
    (htraj r hr).1.continuousAt.continuousWithinAt
  have hU : ContinuousOn (fun y => u (t₀+y)) (Icc (-T) T) :=
    hu.comp ((continuous_const.add continuous_id).continuousOn) hSub
  have hF₀ : ContinuousOn F₀ (Icc (-T) T) := by
    intro y hy
    obtain ⟨_,hP,hM,hm,_,_⟩ := htraj (t₀+y) (hSub y hy)
    have hAt : ContinuousAt (cylinderCompressedField P M s n Q a) (u (t₀+y)) :=
      (contDiffAt_cylinderCompressedField P M s n Q a hP hM
        (hm.trans_lt (by norm_num : (1/2 : ℝ) < 1))).continuousAt
    have hfield := hAt.comp_continuousWithinAt_of_eq (hU y hy) rfl
    have hflat : ContinuousOn (fun q => ∑ i : Axis, cylinderCutDerivative Q n i (u (t₀+q) (.inr (i.succ,j))))
        (Icc (-T) T) :=
      continuousOn_finsetSum _ fun i _ => (cylinderCutDerivative Q n i).continuous.comp_continuousOn
        (continuousOn_pi.mp hU (.inr (i.succ,j)))
    exact (continuousWithinAt_pi.mp hfield (.inr (0,j))).sub (hflat y hy)
  have hF : ContinuousOn F (Icc (-T) T) := hF₀.add continuousOn_const
  let Fext := IccExtend (show -T ≤ T by linarith) (fun y : Icc (-T) T => F y)
  have hFC : Continuous Fext := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hF)
  have hFext y (hy : y ∈ Icc (-T) T) : Fext y = F y := IccExtend_of_mem _ _ hy
  have hProj y (hy : y ∈ Ioo (-T) T) : cylinderCut n (z y) = z y :=
    (htraj (t₀+y) (hSub y (Ioo_subset_Icc_self hy))).2.2.2.2.1 (.inl j)
  have hTrans (y : ℝ) : HasDerivAt (fun w : ℝ => t₀+w) 1 y :=
    (hasDerivAt_id y).const_add t₀
  have hZ y (hy : y ∈ Ioo (-T) T) : HasDerivAt z (v y) y := by
    have hd := (hasDerivAt_pi.mp (htraj (t₀+y) (hSub y (Ioo_subset_Icc_self hy))).1) (.inl j)
    simpa only [z,v,Function.comp_def,one_smul,cylinderCompressedField] using hd.scomp y (hTrans y)
  have hV y (hy : y ∈ Ioo (-T) T) :
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (z y) + Fext y) y := by
    have hLocal := htraj (t₀+y) (hSub y (Ioo_subset_Icc_self hy))
    have hd := (hasDerivAt_pi.mp hLocal.1) (.inr (0,j))
    have hd' : HasDerivAt v (cylinderCompressedField P M s n Q a (u (t₀+y)) (.inr (0,j))) y := by
      simpa only [v,Function.comp_def,one_smul] using hd.scomp y (hTrans y)
    refine hd'.congr_deriv ?_
    rw [hFext y (Ioo_subset_Icc_self hy)]
    simp only [F,F₀,A₀,cylinderCompressedWaveForcing,hLocal.2.2.2.2.2,map_add,
      cylinderCutDerivative_cut_input,Finset.sum_add_distrib,sum_cylinderCutDerivative_sq,z]
    abel
  have hSmall : Icc (-|h|) |h| ⊆ Icc (-T) T := fun _ hy =>
    ⟨(neg_le_neg hT.le).trans hy.1,hy.2.trans hT.le⟩
  have hTime y (hy : y ∈ Icc (-|h|) |h|) :
      |carrierRealMean n v y x| ≤ A + max C 0 :=
    (hRate _ (hSub y (hSmall hy)) (0,j) x).trans (le_add_of_nonneg_right (le_max_right _ _))
  have hSpace y (hy : y ∈ Icc (-|h|) |h|) (i : Axis) :
      |carrierCutRealMeanGradient n z (y,x) (axis i)| ≤ A + max C 0 := by
    rw [carrierCutRealMeanGradient_eq_carrierPhaseMean_rate Q n z
      (cylinderCutDerivative Q n i (z y)) y x i rfl,carrierPhaseMean_evalMode_cylinderCut]
    have he : cylinderCutDerivative Q n i (z y) = u (t₀+y) (.inr (i.succ,j)) -
        cylinderCut n (g₀ i) := by
      rw [(htraj _ (hSub y (hSmall hy))).2.2.2.2.2 i]
      simp [z,add_sub_cancel_left]
    rw [he,map_sub,Complex.sub_re,show carrierCutMeanReadout n x (cylinderCut n (g₀ i)) =
      carrierCutMeanReadout n x (g₀ i) by rw [carrierCutMeanReadout_apply,cylinderCut_idem,
        ← carrierCutMeanReadout_apply] ]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (hRate _ (hSub y (hSmall hy)) _ x)
      (by rw [abs_neg]; exact (hTailR x i).trans (le_max_left _ _)))
  have hForceRows y (hy : y ∈ Icc (-|h|) |h|) (q : Space3) :
      |carrierRealMean n Fext y q| ≤ B + D ∧
      ‖carrierCutRealMeanGradient n Fext (y,q)‖ ≤ G + E := by
    have hAvg : carrierRealMean n Fext y = fun w =>
        carrierRealMean n (fun _ => F₀ y) 0 w + carrierRealMean n (fun _ => A₀) 0 w := by
      funext w
      simp only [carrierRealMean,hFext y (hSmall hy),F,map_add,Complex.add_re]
    have hgrad := hasFDerivAt_carrierRealMean_space n Fext y q
    rw [hAvg] at hgrad
    have hEq := hgrad.unique ((hasFDerivAt_carrierRealMean_space n (fun _ => F₀ y) 0 q).add
      (hasFDerivAt_carrierRealMean_space n (fun _ => A₀) 0 q))
    rw [hAvg,hEq]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hForce _ (hSub y (hSmall hy)) q).1 (hTailF q).1),
      (norm_add_le _ _).trans (add_le_add (hForce _ (hSub y (hSmall hy)) q).2 (hTailF q).2)⟩
  simpa only [v,add_zero] using
    carrierRealMean_homogeneous_of_centered_flight Q n hT x z v Fext hProj hZ hV hFC
      (A + max C 0) (B+D) (G+E) hTime hSpace
      (fun y hy q => (hForceRows y hy q).1) (fun y hy q => (hForceRows y hy q).2)

end QG.Scalar.Geometry.AuxiliaryPrice
