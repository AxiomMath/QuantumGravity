import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshLogJets
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshAngularJets
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementParseval

/-! Fixed joint moments for the literal periodized log-angular window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory

open private radialMeshLp_norm_of_bound liftIoc_radialMeshLift
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowMoment
open private radialMeshProduct_repr_angularSlice from QG.Scalar.Geometry.Radial.Mesh.RadialMeshAngularMoments
open private logMeshWindow_abs_le_one from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowProfile

set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048

local instance phaseMomentSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance phaseMomentPeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private def placedWindowLogJet (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3)
    (n : ℕ) (z : Angle × AddCircle (2 : ℝ)) : ℂ :=
  iteratedDeriv n (physicalTrace_placedWindowProfile m L F a z.1)
    (radialMeshLift 2 ((m : ℝ) / 2 - 1) z.2)

private theorem placedWindowLogJet_zero (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3) :
    placedWindowLogJet m L F a 0 = radialMeshPlacedWindow m L F a := by
  funext z
  simp only [placedWindowLogJet, iteratedDeriv_zero, physicalTrace_placedWindowProfile,
    radialMeshPlacedWindow]

private def placedWindowAngularJet (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3)
    (p : ℕ) (z : Angle × AddCircle (2 : ℝ)) : ℂ :=
  let u := radialMeshLift 2 ((m : ℝ) / 2 - 1) z.2
  radialMeshNormalizedProfile m L F u *
    physicalTrace_angularPhaseIterate p ((-radialMeshRadius u) • a) z.1.val

private theorem measurable_placedWindow_arguments (m : ℤ) :
    Measurable (fun z : Angle × AddCircle (2 : ℝ) =>
      (z.1, radialMeshLift 2 ((m : ℝ) / 2 - 1) z.2)) :=
  measurable_fst.prodMk ((radialMeshLift_measurable 2 _).comp measurable_snd)

private theorem placedWindowProfile_smooth (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3)
    {D : ℕ → ℝ → ℂ} (hZero : ∀ u, D 0 u = F (L * radialMeshRadius u))
    (hDiff : ∀ p u, HasDerivAt (D p) (D (p+1) u) u) :
    ContDiff ℝ ∞ (radialMeshNormalizedProfile m L F) ∧
      ∀ x : Angle, ContDiff ℝ ∞ (physicalTrace_placedWindowProfile m L F a x) := by
  have hRad : ContDiff ℝ ∞ radialMeshRadius := by unfold radialMeshRadius; fun_prop
  have he : (fun u => (logMeshWindow m u * radialMeshRadius u) • D 0 u) =
      radialMeshNormalizedProfile m L F := by
    funext u
    rw [hZero]
    rfl
  have hW : ContDiff ℝ ∞ (radialMeshNormalizedProfile m L F) :=
    he ▸ ((logMeshWindow_smooth m).mul hRad).smul (physicalTrace_logChain_contDiff hDiff)
  refine ⟨hW, fun x => ?_⟩
  have hArg : ContDiff ℝ ∞ (fun u => -⟪a,x.val⟫_ℝ * radialMeshRadius u) :=
    contDiff_const.mul hRad
  exact hW.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hArg)).cexp

private theorem placedWindow_log_multiplier {m : ℤ} {L : ℝ} {F : ℝ → ℂ} {a : Space3}
    (hSmooth : ∀ x : Angle, ContDiff ℝ ∞ (physicalTrace_placedWindowProfile m L F a x))
    (hLog : ∀ n, MemLp (placedWindowLogJet m L F a n) 2 (radialMeshMeasure 2))
    (n : ℕ) (i : RadialMeshIndex) :
    (radialMeshProductBasis 2).repr ((hLog n).toLp (placedWindowLogJet m L F a n)) i =
      (2 * Real.pi * Complex.I * (i.1 : ℂ) / ((2 : ℝ) : ℂ))^n *
        (radialMeshProductBasis 2).repr ((hLog 0).toLp (placedWindowLogJet m L F a 0)) i := by
  let left := (m : ℝ) / 2 - 1
  let f := physicalTrace_placedWindowProfile m L F a
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih =>
    have h₀ : 3/8 < |left - (m : ℝ)/2| := by
      dsimp [left]
      rw [show (m : ℝ)/2-1-(m : ℝ)/2 = -1 by ring]
      norm_num
    have h₁ : 3/8 < |(left+2) - (m : ℝ)/2| := by
      dsimp [left]
      rw [show (m : ℝ)/2-1+2-(m : ℝ)/2 = 1 by ring]
      norm_num
    have hStep := radialMeshProduct_log_derivative (T := 2) (hLog n) (hLog (n+1)) left
      (fun x => iteratedDeriv n (f x)) (fun x => iteratedDeriv (n+1) (f x))
      (fun x => funext (liftIoc_radialMeshLift left (iteratedDeriv n (f x))))
      (fun x => funext (liftIoc_radialMeshLift left (iteratedDeriv (n+1) (f x))))
      (fun x u _ => by
        have hs : ContDiff ℝ (n+1 : ℕ) (f x) := (hSmooth x).of_le (by simp)
        rw [iteratedDeriv_succ]
        exact (hs.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) u).hasDerivAt)
      (fun x => ((hSmooth x).continuous_iteratedDeriv (m := n+1) (by simp)).intervalIntegrable
        left (left+2))
      (fun x => by
        change iteratedDeriv n (physicalTrace_placedWindowProfile m L F a x) (left+2) =
          iteratedDeriv n (physicalTrace_placedWindowProfile m L F a x) left
        rw [physicalTrace_placedWindow_log_zero h₁ n, physicalTrace_placedWindow_log_zero h₀ n]) i
    rw [hStep, ih, pow_succ']
    exact (mul_assoc _ _ _).symm

private theorem placedWindow_angular_multiplier {m : ℤ} {L : ℝ} {F : ℝ → ℂ} {a : Space3}
    {p : ℕ} (hP : MemLp (radialMeshPlacedWindow m L F a) 2 (radialMeshMeasure 2))
    (hA : MemLp (placedWindowAngularJet m L F a p) 2 (radialMeshMeasure 2)) (i : RadialMeshIndex) :
    (radialMeshProductBasis 2).repr (hA.toLp (placedWindowAngularJet m L F a p)) i =
      ((i.2.1 : ℂ) * ((i.2.1 : ℂ)+1)) ^ p *
        (radialMeshProductBasis 2).repr (hP.toLp (radialMeshPlacedWindow m L F a)) i := by
  rw [radialMeshProduct_repr_angularSlice hA, radialMeshProduct_repr_angularSlice hP,
    ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  let u := radialMeshLift 2 ((m : ℝ) / 2 - 1) z
  have h := physicalTrace_angularPhaseIterate_coefficient p ((-radialMeshRadius u) • a)
    (radialMeshNormalizedProfile m L F u) i.2
  have hSlice :
      (∫ x : Angle, (solidHarmonic i.2 x : ℂ) * placedWindowAngularJet m L F a p (x, z) ∂solid) =
        ((i.2.1 : ℂ) * ((i.2.1 : ℂ)+1)) ^ p *
          ∫ x : Angle, (solidHarmonic i.2 x : ℂ) * radialMeshPlacedWindow m L F a (x, z) ∂solid := by
    simpa only [placedWindowAngularJet, radialMeshPlacedWindow, radialMeshPlacedProfile,
      real_inner_smul_left, neg_mul, mul_comm (radialMeshRadius u), u] using h
  dsimp only
  rw [hSlice]
  ring

private theorem placedWindow_angular_bound {m : ℤ} {L : ℝ} {F : ℝ → ℂ} {a : Space3}
    {p : ℕ} {S B A : ℝ} (hS : 1 ≤ S) (hPlace : logMeshWindowRadius m * ‖a‖ ≤ S)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hValue : ∀ u, ‖F (L * radialMeshRadius u)‖ ≤ B)
    (hAngular : ∀ w x : Space3, ‖x‖ = 1 → ∀ S : ℝ, 1 ≤ S → ‖w‖ ≤ S →
      ‖physicalTrace_angularPhaseIterate p w x‖ ≤ A * S ^ (2*p))
    (z : Angle × AddCircle (2 : ℝ)) :
    ‖placedWindowAngularJet m L F a p z‖ ≤ B * A * logMeshWindowRadius m * S ^ (2*p) := by
  let u := radialMeshLift 2 ((m : ℝ) / 2 - 1) z.2
  let W := radialMeshNormalizedProfile m L F
  let R := logMeshWindowRadius m
  change ‖W u * physicalTrace_angularPhaseIterate p ((-radialMeshRadius u) • a) z.1.val‖ ≤ _
  by_cases hu : |u - (m : ℝ) / 2| ≤ 3 / 8
  · have hr := radialMeshRadius_pos u
    have hRU : radialMeshRadius u ≤ R := radialMeshRadius_le_windowRadius hu
    have hSc : ‖(-radialMeshRadius u) • a‖ ≤ S := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_right hRU (norm_nonneg _)).trans hPlace
    have hbW : ‖W u‖ ≤ B * R := by
      change ‖radialMeshNormalizedProfile m L F u‖ ≤ _
      rw [radialMeshNormalizedProfile, norm_smul, norm_mul, Real.norm_of_nonneg hr.le,
        Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (logMeshWindow_abs_le_one m u) hr.le)
        (hValue u) (norm_nonneg _) (mul_nonneg zero_le_one hr.le)).trans
          (by rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hRU hB)
    rw [norm_mul]
    exact (mul_le_mul hbW (hAngular _ _ (mem_sphere_zero_iff_norm.mp z.1.property) S hS hSc)
      (norm_nonneg _) (mul_nonneg hB (logMeshWindowRadius_pos m).le)).trans_eq (by dsimp [R]; ring)
  · simp only [W, radialMeshNormalizedProfile, logMeshWindow_zero (le_of_lt (lt_of_not_ge hu)),
      zero_mul, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB hA) (logMeshWindowRadius_pos m).le)
      (pow_nonneg (zero_le_one.trans hS) _)

private theorem placedWindow_angular_memLp {m : ℤ} {L : ℝ} {F : ℝ → ℂ} {a : Space3}
    {p : ℕ} {B : ℝ} (hW : Continuous (radialMeshNormalizedProfile m L F))
    (hB : ∀ z, ‖placedWindowAngularJet m L F a p z‖ ≤ B) :
    MemLp (placedWindowAngularJet m L F a p) 2 (radialMeshMeasure 2) := by
  have hArg : Continuous (fun z : Angle × ℝ => ((-radialMeshRadius z.2) • a, z.1.val)) := by
    have hr : Continuous radialMeshRadius := by unfold radialMeshRadius; fun_prop
    exact ((hr.comp continuous_snd).neg.smul continuous_const).prodMk
      (continuous_subtype_val.comp continuous_fst)
  have hPhase : Continuous (fun z : Angle × ℝ =>
      physicalTrace_angularPhaseIterate p ((-radialMeshRadius z.2) • a) z.1.val) := by
    simpa only [Function.comp_def] using (physicalTrace_angularPhaseIterate_continuous p).comp hArg
  have hProfile : Continuous (fun z : Angle × ℝ => radialMeshNormalizedProfile m L F z.2) :=
    hW.comp continuous_snd
  have hC := hProfile.mul hPhase
  exact MemLp.of_bound (hC.measurable.comp (measurable_placedWindow_arguments m)).aestronglyMeasurable
    B (.of_forall hB)

/-- The two families of differentiated profiles have the original joint
circle and sphere moment, on the installed period and measure. The local
price is the square of a constant times the radius times the scale to
twice the differential order. -/
theorem physicalTrace_placedWindow_fixed_moment {ι : Type*} {I : Set ι}
    {F : ι → ℝ → ℂ} {L : ι → ℝ} {D : ι → ℕ → ℝ → ℂ}
    (hZero : ∀ t ∈ I, ∀ u, D t 0 u = F t (L t * radialMeshRadius u))
    (hDiff : ∀ t ∈ I, ∀ p u, HasDerivAt (D t p) (D t (p+1) u) u)
    (hD : ∀ p, ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ u, ‖D t p u‖ ≤ C) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ (m : ℤ) (a : Space3) (S : ℝ),
      1 ≤ S → logMeshWindowRadius m * ‖a‖ ≤ S →
      ∃ hP : MemLp (radialMeshPlacedWindow m (L t) (F t) a) 2 (radialMeshMeasure 2),
        let M (i : RadialMeshIndex) :=
          (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) i : ℝ) ^ (2*p) *
            ‖(radialMeshProductBasis 2).repr (hP.toLp _) i‖ ^ 2
        Summable M ∧ ∑' i, M i ≤ C * (logMeshWindowRadius m * S ^ (2*p)) ^ 2 := by
  have hLogBound (n : ℕ) :=
    physicalTrace_placedWindow_log_bound (I := I) (F := F) (L := L) (D := D) hZero hDiff hD n
  choose K hK hLog using hLogBound
  obtain ⟨B, hB, hValue⟩ := hD 0
  obtain ⟨A, hA, hAngular⟩ := physicalTrace_angularPhaseIterate_norm_le p
  let V := ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
    (fun _ => (1 : ℂ))‖
  let C := (2 / (2 * Real.pi)) ^ (2*p) * (K p * V)^2 + (B*A*V)^2
  refine ⟨C, by dsimp only [C]; positivity, fun t ht m a S hS hPlace => ?_⟩
  let R := logMeshWindowRadius m
  let G := placedWindowLogJet m (L t) (F t) a
  let AJet := placedWindowAngularJet m (L t) (F t) a p
  have hLogC (n : ℕ) :=
    physicalTrace_placedWindow_log_continuous m (L t) (F t) a (hZero t ht) (hDiff t ht) n
  have hLogPoint (n : ℕ) (z : Angle × AddCircle (2 : ℝ)) : ‖G n z‖ ≤ K n * R * S^n :=
    hLog n t ht m a z.1 _ S hS hPlace
  have hLogM (n : ℕ) : MemLp (G n) 2 (radialMeshMeasure 2) :=
    MemLp.of_bound ((hLogC n).measurable.comp (measurable_placedWindow_arguments m)).aestronglyMeasurable
      (K n * R * S^n) (.of_forall (hLogPoint n))
  obtain ⟨hW, hSmooth⟩ := placedWindowProfile_smooth m (L t) (F t) a (hZero t ht) (hDiff t ht)
  have hAngPoint : ∀ z, ‖AJet z‖ ≤ B * A * R * S ^ (2*p) :=
    placedWindow_angular_bound hS hPlace hB hA
      (fun u => by rw [← hZero t ht u]; exact hValue t ht u) hAngular
  have hAngM : MemLp AJet 2 (radialMeshMeasure 2) := placedWindow_angular_memLp hW.continuous hAngPoint
  have hG₀ : G 0 = radialMeshPlacedWindow m (L t) (F t) a := placedWindowLogJet_zero m (L t) (F t) a
  have hP : MemLp (radialMeshPlacedWindow m (L t) (F t) a) 2 (radialMeshMeasure 2) := hG₀ ▸ hLogM 0
  let Z (n : ℕ) := (hLogM n).toLp (G n)
  let T := hAngM.toLp AJet
  let P := hP.toLp (radialMeshPlacedWindow m (L t) (F t) a)
  have hZ₀ : Z 0 = P := (hLogM 0).toLp_congr hP (.of_forall (congrFun hG₀))
  have hLogPower (i : RadialMeshIndex) :
      (radialMeshProductBasis 2).repr (Z p) i =
        (2 * Real.pi * Complex.I * (i.1 : ℂ) / ((2 : ℝ) : ℂ))^p *
          (radialMeshProductBasis 2).repr P i := by
    rw [← hZ₀]
    exact placedWindow_log_multiplier hSmooth hLogM p i
  obtain ⟨hSum, hMoment⟩ := radialMeshProduct_fixed_joint_moment p P (Z p) T hLogPower
    (placedWindow_angular_multiplier hP hAngM)
  have hZ := radialMeshLp_norm_of_bound (hLogM p) (hLogPoint p)
  have hT := radialMeshLp_norm_of_bound hAngM hAngPoint
  have hSZ : S ^ p ≤ S ^ (2*p) := pow_le_pow_right₀ hS (by omega)
  have hZ' : ‖Z p‖ ≤ K p * V * (R * S ^ (2*p)) := by
    refine hZ.trans ?_
    calc
      _ ≤ K p * R * S ^ (2*p) * V :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSZ (mul_nonneg (hK _) (logMeshWindowRadius_pos m).le))
          (norm_nonneg _)
      _ = _ := by ring
  have hT' : ‖T‖ ≤ B*A*V * (R * S ^ (2*p)) := hT.trans_eq (by ring)
  refine ⟨hP, hSum, hMoment.trans ?_⟩
  calc
    _ ≤ (2 / (2 * Real.pi)) ^ (2*p) * (K p * V * (R * S ^ (2*p)))^2 +
        (B*A*V * (R * S ^ (2*p)))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ' 2)
        (pow_nonneg (by positivity) _)) (pow_le_pow_left₀ (norm_nonneg _) hT' 2)
    _ = _ := by dsimp only [C, R]; ring

end QG.Scalar.Geometry
