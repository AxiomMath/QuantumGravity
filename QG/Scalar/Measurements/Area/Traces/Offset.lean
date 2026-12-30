import QG.Scalar.Measurements.Area.Traces.Force

/-! Uniform comparison of the two displacements after subtraction of
their linear launches. The price vanishes at least linearly at the tip. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Barriers Fields
open private freeVariationTensor from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private annular_zero from QG.Scalar.Fields.Reconstruction.ReadingBasis

variable {c : Constants} {I : Band} {z w : Amp} {t R : ℝ}

namespace Observer

def drift (o : Observer c I z) (n : Angle) (b : Axis) (t : ℝ) :=
  offsetEntry o.g (vertex I) o.E t b n.val

def lower (o : Observer c I z) (n : Angle) (b : Axis) (t : ℝ) :=
  momentumJet o.g (vertex I) o.E n.val b t

theorem lower_deriv (o : Observer c I z) (n : Angle) (b : Axis) (ht : 0 ≤ t) :
    HasDerivAt (o.lower n b) (force c z (line (vertex I) n.val t) n.val b) t :=
  momentumJet_deriv o.field o.atTip o.tangent (sphere_collar n.property) b ht

theorem drift_zero (o : Observer c I z) (n : Angle) (b : Axis) :
    o.drift n b 0 = 0 := by
  simp [drift, offsetEntry, offset_zero o.field o.atTip (sphere_collar n.property)]

theorem drift_deriv (o : Observer c I z) (n : Angle) (b : Axis) (ht : 0 ≤ t) :
    HasDerivAt (o.drift n b)
      ((o.lower n b t - o.lower n b 0) -
        (tilt c z (line (vertex I) n.val t) n.val b - tilt c z (vertex I) n.val b)) t :=
  offset_deriv o.field o.atTip o.tangent (sphere_collar n.property) b ht

theorem drift_tip (o : Observer c I z) (n : Angle) (b : Axis) :
    Tendsto (fun t => o.drift n b t / t) (𝓝[>] 0) (𝓝 0) := by
  have h := (o.drift_deriv n b le_rfl).tendsto_slope_zero_right
  simpa only [smul_eq_mul,line,zero_smul,add_zero,sub_self,zero_add,drift_zero,sub_zero,
    div_eq_inv_mul] using h

private theorem drift_vacuum (o : Observer c I 0) (n : Angle) (b : Axis) (ht : 0 ≤ t) :
    o.drift n b t = 0 := by
  have h₀ : freeVariationTensor c 0 = fun _ => 0 := by
    funext p
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [freeVariationTensor,freeMetricEntry,position,inverseReal,realMate,freeFlight,toEnergy,
        weightedAmp]
  have hl (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (o.lower n b) 0 s := by
    simpa [force,h₀,metricPair,Geometry.Gauge.matrixD_apply,d4] using o.lower_deriv n b hs
  have he (s : ℝ) (hs : 0 ≤ s) : o.lower n b s = o.lower n b 0 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
      (a := 0) (b := s) (fun u hu => (hl u hu.1).hasDerivWithinAt)
      (fun _ _ => (norm_zero : ‖(0:ℝ)‖ = 0).le) s (right_mem_Icc.mpr hs)
    exact sub_eq_zero.mp (by simpa using h)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (o.drift n b) 0 s := by
    simpa [he s hs,tilt,h₀,metricPair] using o.drift_deriv n b hs
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (a := 0) (b := t) (fun u hu => (hd u hu.1).hasDerivWithinAt)
    (fun _ _ => (norm_zero : ‖(0:ℝ)‖ = 0).le) t (right_mem_Icc.mpr ht)
  simpa [drift_zero] using h

private theorem drift_difference (o : Observer c I z) (q : Observer c I w) (n : Angle) (b : Axis)
    {M : ℝ} (hM : 0 ≤ M) (ht : t ∈ Icc 0 R)
    (h : ∀ p, ‖tilt c z p n.val b - tilt c w p n.val b‖ ≤ M ∧
      ‖force c z p n.val b - force c w p n.val b‖ ≤ M) :
    ‖o.drift n b t - q.drift n b t‖ ≤ (M * R + (M+M)) * t := by
  have hL (u : ℝ) (hu : u ∈ Icc 0 R) :
      ‖(o.lower n b u - q.lower n b u) - (o.lower n b 0 - q.lower n b 0)‖ ≤ M * R := by
    have h' := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := R)
      (f := fun t => o.lower n b t - q.lower n b t)
      (fun s hs => ((o.lower_deriv n b hs.1).sub (q.lower_deriv n b hs.1)).hasDerivWithinAt)
      (fun s _ => (h (line (vertex I) n.val s)).2) u hu
    simpa only [sub_zero] using h'.trans (mul_le_mul_of_nonneg_left
      (by simpa using hu.2 : u - 0 ≤ R) hM)
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := R)
    (f := fun s => o.drift n b s - q.drift n b s) (C := M * R + (M+M))
    (fun s hs => ((o.drift_deriv n b hs.1).sub (q.drift_deriv n b hs.1)).hasDerivWithinAt)
  have hB := h' (fun s hs => by
    let p := line (vertex I) n.val s
    have h₁ := hL s (Ico_subset_Icc_self hs)
    have h₂ := (norm_sub_le _ _).trans (add_le_add (h p).1 (h (vertex I)).1)
    convert (norm_sub_le _ _).trans (add_le_add h₁ h₂) using 2
    unfold p
    abel) t ht
  simpa only [drift_zero,sub_self,sub_zero] using hB

theorem drift_bound (c : Constants) (I : Band) (hR : 0 < R) :
    ∃ K > (0 : ℝ), ∀ {z w : Amp} (o : Observer c I z) (q : Observer c I w) (n : Angle)
      (b : Axis), ∀ t ∈ Icc 0 R,
      ‖o.drift n b t - q.drift n b t‖ ≤ K * error c z w * t := by
  obtain ⟨C,hC,h⟩ := field_bound c I
  refine ⟨C*R+(C+C),by positivity,fun {z w} o q n b t ht => ?_⟩
  have he := o.drift_difference q n b (mul_nonneg hC.le (error_nonneg c z w))
    ht (fun p => (h o q n p).2 b)
  exact he.trans_eq (by ring)

theorem drift_domination (o : Observer c I z) :
    ∃ K : ℝ, ∀ (n : Angle) (b : Axis), ∀ t ∈ Ioc (0 : ℝ) 1, ‖o.drift n b t / t‖ ≤ K := by
  obtain ⟨K,_,h⟩ := drift_bound c I zero_lt_one
  let q := flatObserver c I annular_zero
  refine ⟨K * error c z 0,fun n b t ht => ?_⟩
  rw [norm_div, Real.norm_of_nonneg ht.1.le,div_le_iff₀ ht.1]
  simpa only [drift_vacuum q n b ht.1.le, sub_zero] using
    h o q n b t (Ioc_subset_Icc_self ht)

end Observer
end QG.Scalar.Measurements.Area.Sky
