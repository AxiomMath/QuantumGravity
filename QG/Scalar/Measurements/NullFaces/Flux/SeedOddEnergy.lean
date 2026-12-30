import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergyCurl
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieCoefficients

/-! The original odd read is the angular projection of a single regular radial field. -/

noncomputable section

open Filter Matrix Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular crossMatrix oddCurl
  oddHarmonic polarFrame sphereHess)
open QG.Canonical.Null (oddProfile oddK tangentMix tangentBlock)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private crossMatrix_smooth mixedWeight mixedWeight_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private seedTrace_hessian_smoothAt seedTrace_integral_smoothAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def oddEnergy_integrand (H : Harmonics) (j : ModeIndex)
    (A : FlatFaceRayPoint → Axis → ℝ) (p : FlatFaceRayPoint) : ℝ :=
  ∑ i, A p i * oddCurl (H.atMode j) p.2 i

private def oddEnergy_projection (H : Harmonics) (j : ModeIndex)
    (A : FlatFaceRayPoint → Axis → ℝ) (a : QuotientPoint) : ℝ :=
  ∫ n : Angle, oddEnergy_integrand H j A (a,n.val) ∂solid

private def oddEnergy_partial (A : FlatFaceRayPoint → Axis → ℝ) (v : QuotientPoint)
    (p : FlatFaceRayPoint) (i : Axis) : ℝ :=
  fderiv ℝ (fun q => A q i) p (v,0)

private theorem oddEnergy_angle_ne (n : Angle) : n.val ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)

private theorem oddEnergy_weight_smooth (H : Harmonics) {j : ModeIndex} (hj : j.type = .odd)
    (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (fun y => oddCurl (H.atMode j) y i) n.val := by
  simpa only [mixedWeight,ite_eq_left hj] using
    (mixedWeight_smooth H j i (oddEnergy_angle_ne n)).of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)

private theorem oddEnergy_integrand_smooth (H : Harmonics) {j : ModeIndex} (hj : j.type = .odd)
    {A : FlatFaceRayPoint → Axis → ℝ} {a : QuotientPoint} (n : Angle)
    (hA : ∀ i, ContDiffAt ℝ 1 (fun p => A p i) (a,n.val)) :
    ContDiffAt ℝ 1 (oddEnergy_integrand H j A) (a,n.val) :=
  ContDiffAt.sum fun i _ =>
    (hA i).mul ((oddEnergy_weight_smooth H hj n i).comp (a,n.val) contDiffAt_snd)

private theorem oddEnergy_projection_fderiv (H : Harmonics) {j : ModeIndex} (hj : j.type = .odd)
    {A : FlatFaceRayPoint → Axis → ℝ} {a : QuotientPoint}
    (hA : ∀ n : Angle, ∀ i, ContDiffAt ℝ 1 (fun p => A p i) (a,n.val)) (v : QuotientPoint) :
    fderiv ℝ (oddEnergy_projection H j A) a v =
      oddEnergy_projection H j (oddEnergy_partial A v) a := by
  unfold oddEnergy_projection
  rw [seedPolarLie_integral_fderiv (fun n => oddEnergy_integrand_smooth H hj n (hA n))]
  apply integral_congr_ae
  exact .of_forall fun n => by
    let W (i : Axis) (p : FlatFaceRayPoint) := oddCurl (H.atMode j) p.2 i
    have hW (i : Axis) : ContDiffAt ℝ 1 (W i) (a,n.val) :=
      (oddEnergy_weight_smooth H hj n i).comp (a,n.val) contDiffAt_snd
    have hDW (i : Axis) : fderiv ℝ (W i) (a,n.val) (v,0) = 0 := by
      change fderiv ℝ ((fun y => oddCurl (H.atMode j) y i) ∘ Prod.snd) (a,n.val) (v,0) = 0
      rw [fderiv_comp (a,n.val) (oddEnergy_weight_smooth H hj n i).differentiableAt_one
        differentiableAt_snd,ContinuousLinearMap.comp_apply,fderiv_snd]
      exact map_zero _
    change fderiv ℝ (fun p => ∑ i, A p i * W i p) (a,n.val) (v,0) = _
    rw [fderiv_fun_sum (fun i _ => (hA n i).differentiableAt_one.fun_mul (hW i).differentiableAt_one),
      _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [fderiv_fun_mul (hA n i).differentiableAt_one (hW i).differentiableAt_one,
        _root_.add_apply,_root_.smul_apply,_root_.smul_apply,hDW,smul_zero,zero_add,smul_eq_mul]
      exact mul_comm _ _

private theorem oddEnergy_tensorWeight_smooth (H : Harmonics) (j : ModeIndex) (n : Angle) (i k : Axis) :
    ContDiffAt ℝ 2 (fun y => oddHarmonic (H.atMode j) y i k) n.val := by
  let E (y : Space3) := -crossMatrix y * sphereHess (H.atMode j) y
  have hE (i k : Axis) : ContDiffAt ℝ 2 (fun y => E y i k) n.val := by
    change ContDiffAt ℝ 2 (fun y => ∑ l, -(crossMatrix y i l)*sphereHess (H.atMode j) y l k) n.val
    exact ContDiffAt.sum fun l _ => (((crossMatrix_smooth i l).contDiffAt.of_le
      (by norm_num : (2 : ℕ∞ω) ≤ 3)).neg).mul
      (seedTrace_hessian_smoothAt H j 2 (oddEnergy_angle_ne n) l k)
  exact (hE i k).add (hE k i)

/-- On the full closed seed radius, the odd read is the projection of one smooth,
axis-vanishing field, independent of the harmonic system and mode. -/
theorem SeedDiamondRawInputs.signedGreen_oddEnergy_projection (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ Z : ℝ × Space3 → Axis → ℝ,
        (∀ r ∈ Icc 0 D.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m Z (r,n.val)) ∧
        (∀ n : Angle, Z (0,n.val) = 0) ∧
        ∀ H j, j.type = .odd → ∀ r ∈ Ioc 0 D.rim,
          oddProfile D H (A-R).1 j r =
            Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) / angular j *
              (∫ n : Angle, ∑ i, Z (r,n.val) i * oddCurl (H.atMode j) n.val i ∂solid) := by
  intro D J R A hR hA
  let h := (A-R).1
  let X (v : QuotientPoint) (p : FlatFaceRayPoint) (i : Axis) := tangentMix D h p.1 p.2 v i
  let X₀ := X (1,0)
  let X₁ := oddEnergy_partial X₀ (0,1)
  let X₂ := oddEnergy_partial (X (0,1)) (1,0)
  let L (p : ℝ × Space3) : FlatFaceRayPoint := ((0,p.1),p.2)
  let Z (p : ℝ × Space3) (i : Axis) :=
    (p.1 * X₁ (L p) i - 2 * X₀ (L p) i - p.1 * X₂ (L p) i) / D.k (0,p.1)
  have hRows (p : FlatFaceRayPoint) (hp : p.1 ∈ P.U ×ˢ P.S) (m : ℕ) :=
    P.oddEnergy_smoothRows hχ hz hR hA p hp m
  have hX (p : FlatFaceRayPoint) (hp : p.1 ∈ P.U ×ˢ P.S) (m : ℕ) (i : Axis) :
      ContDiffAt ℝ m (fun q => X₀ q i) p ∧ ContDiffAt ℝ m (fun q => X₁ q i) p ∧
        ContDiffAt ℝ m (fun q => X₂ q i) p :=
    ⟨(hRows p hp m).1 (1,0) i,
      (((hRows p hp (m+1)).1 (1,0) i).fderiv_right (by norm_cast)).clm_apply contDiffAt_const,
      (((hRows p hp (m+1)).1 (0,1) i).fderiv_right (by norm_cast)).clm_apply contDiffAt_const⟩
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro r hr n m
    apply contDiffAt_pi.mpr
    intro i
    let p : ℝ × Space3 := (r,n.val)
    have hp : (L p).1 ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc hr⟩
    have hL : ContDiffAt ℝ m L p :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
    obtain ⟨h₀,h₁,h₂⟩ := hX (L p) hp m i
    have hk := ((contDiffOn_infty.mp P.fields.smooth.1 m).contDiffAt
      ((P.open_u.prod P.open_s).mem_nhds hp)).comp p (contDiffAt_const.prodMk contDiffAt_fst)
    refine (((contDiffAt_fst.mul (h₁.comp p hL)).sub (contDiffAt_const.mul (h₀.comp p hL))).sub
      (contDiffAt_fst.mul (h₂.comp p hL))).div hk (P.fields.k_pos _ hp).ne'
  · intro n
    ext i
    have hAxis : (D.q (0,0)).2 = 0 := congrArg Prod.snd P.tip
    have hZero : polarFrame D.q (0,0) n.val 0 (axis i) = 0 := by
      simp [polarFrame,hAxis]
    have hAtZero (j : Index) : at4 0 j = 0 := by fin_cases j <;> rfl
    simp [Z,X₀,X,L,tangentMix,hZero,metricPair,hAtZero]
  · intro H j hj r hr
    let a : QuotientPoint := (0,r)
    have ha : a ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr)⟩
    let F (v : QuotientPoint) := oddEnergy_projection H j (X v)
    let U (p : QuotientPoint) :=
      (∫ n : Angle, dot3 (tangentBlock D h p n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) /
        (2*angular j*(angular j-2)) / p.2^2
    have hF (v : QuotientPoint) : ContDiffAt ℝ 1 (F v) a :=
      seedTrace_integral_smoothAt 1
        (fun n => oddEnergy_integrand_smooth H hj n ((hRows (a,n.val) ha 1).1 v))
    have hU : ContDiffAt ℝ 2 U a := by
      have hT : ContDiffAt ℝ 2
          (fun p => ∫ n : Angle, dot3 (tangentBlock D h p n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) a := by
        apply seedTrace_integral_smoothAt (E := fun p => dot3 (tangentBlock D h p.1 p.2)
          (oddHarmonic (H.atMode j) p.2)) 2
        intro n
        exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
          ((hRows (a,n.val) ha 2).2 i k).mul
            ((oddEnergy_tensorWeight_smooth H j n i k).comp (a,n.val) contDiffAt_snd)
      exact (hT.div_const _).div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hr.1.ne')
    have hGerm (v : QuotientPoint) : (fun p => oddK D H h j v p / p.2^2) =ᶠ[𝓝 a]
        fun p => F v p / angular j / p.2^2 - fderiv ℝ U p v := by
      have hNear : ∀ᶠ (p : QuotientPoint) in 𝓝 a, 0 < p.2 :=
        continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr.1)
      filter_upwards [hNear] with p hp
      change (F v p / angular j - p.2^2 * fderiv ℝ U p v) / p.2^2 = _
      rw [sub_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]
    have hRad := ((hGerm (1,0)).comp_tendsto
      (show Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 r) (𝓝 a) from
        (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq
    have hDate := ((hGerm (0,1)).comp_tendsto
      (show Tendsto (fun u : ℝ => (u,r)) (𝓝 0) (𝓝 a) from
        (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq
    have hCurl := seedOddEnergy_quotient_curl (a := angular j) hr.1 (hF (1,0)) (hF (0,1)) hU
    have hProj₁ : fderiv ℝ (F (1,0)) a (0,1) = oddEnergy_projection H j X₁ a :=
      oddEnergy_projection_fderiv H hj (fun n i => (hRows (a,n.val) ha 1).1 (1,0) i) (0,1)
    have hProj₂ : fderiv ℝ (F (0,1)) a (1,0) = oddEnergy_projection H j X₂ a :=
      oddEnergy_projection_fderiv H hj (fun n i => (hRows (a,n.val) ha 1).1 (0,1) i) (1,0)
    have hInt (Y : FlatFaceRayPoint → Axis → ℝ)
        (hY : ∀ n : Angle, ∀ i, ContDiffAt ℝ 1 (fun p => Y p i) (a,n.val)) :
        Integrable (fun n : Angle => oddEnergy_integrand H j Y (a,n.val)) solid :=
      flatFace_integrableSphere_of_continuousAt (fun n =>
        (oddEnergy_integrand_smooth H hj n (hY n)).continuousAt.comp (f := fun y => (a,y))
          (continuous_const.prodMk continuous_id).continuousAt)
    have hI₀ := hInt X₀ (fun n i => (hX (a,n.val) ha 1 i).1)
    have hI₁ := hInt X₁ (fun n i => (hX (a,n.val) ha 1 i).2.1)
    have hI₂ := hInt X₂ (fun n i => (hX (a,n.val) ha 1 i).2.2)
    have hIntegral : (∫ n : Angle, ∑ i, Z (r,n.val) i * oddCurl (H.atMode j) n.val i ∂solid) =
        (r * fderiv ℝ (F (1,0)) a (0,1) - 2*F (1,0) a - r*fderiv ℝ (F (0,1)) a (1,0))/D.k a := by
      rw [hProj₁,hProj₂]
      calc
        _ = ∫ n : Angle, (r * oddEnergy_integrand H j X₁ (a,n.val) -
            2 * oddEnergy_integrand H j X₀ (a,n.val) - r * oddEnergy_integrand H j X₂ (a,n.val)) / D.k a ∂solid := by
          apply integral_congr_ae
          exact .of_forall fun n => by
            simp only [Z,L,a,oddEnergy_integrand,div_eq_mul_inv,Finset.mul_sum,
              ← Finset.sum_sub_distrib,Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
          rw [integral_div]
          have hSub := integral_sub ((hI₁.const_mul r).sub (hI₀.const_mul 2)) (hI₂.const_mul r)
          have hSub' := integral_sub (hI₁.const_mul r) (hI₀.const_mul 2)
          simp only [Pi.sub_apply] at hSub hSub'
          rw [hSub,hSub']
          simp only [integral_const_mul,F,oddEnergy_projection,X₀]
    dsimp only [Function.comp_def] at hRad hDate
    unfold oddProfile
    dsimp only
    rw [hRad,hDate,hIntegral]
    dsimp only at hCurl
    calc
      _ = (Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar)) *
          (r^3 * (deriv (fun s => F (1,0) (0,s) / angular j / s^2 - fderiv ℝ U (0,s) (1,0)) r -
            deriv (fun s => F (0,1) (s,r) / angular j / r^2 - fderiv ℝ U (s,r) (0,1)) 0)) / D.k a := by
        dsimp only [a]
        ring
      _ = _ := by rw [hCurl]; ring

end QG.Scalar.Laboratory
