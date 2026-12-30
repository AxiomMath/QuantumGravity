import QG.Scalar.Measurements.NullFaces.Charts.FaceVertexIntrinsicGauge

/-! Uniform second jets for the literal compact rim-anchored gauge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private compact_common_abs from QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet
open private faceRimCartesian_contDiffOn_primitive from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
open private faceRim_hasDerivAt_primitive faceRim_abs_weighted_integral_le
  from QG.Scalar.Measurements.NullFaces.Charts.FaceRimRadialGauge
open private abs_add_le_of_bounds abs_sub_le_of_bounds abs_mul_le_of_bounds
  from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
open private faceURPartial_differentiable from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem urPartial_smooth {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hS : IsOpen S) (hf : ContDiffOn ℝ (n+1 : ℕ) f S) (i : Fin 2) :
    ContDiffOn ℝ n (faceURPartial i f) S :=
  (hf.fderiv_of_isOpen hS (by norm_cast)).clm_apply contDiffOn_const

private theorem compactURJet {S K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : IsOpen S) (hK : IsCompact K) (hsub : K ⊆ S) (hf : ContDiffOn ℝ 2 f S) :
    ∃ C ≥ 0, ∀ p ∈ K, FaceURAmplitudeJet f p C C C := by
  obtain ⟨B,hB,hV⟩ := compact_common_abs (ι := Unit) hK
    (fun _ => hf.continuousOn.mono hsub)
  have hd (i : Fin 2) := urPartial_smooth (n := 1) hS (by exact hf) i
  obtain ⟨D,hD,hfirst⟩ := compact_common_abs hK (fun i => (hd i).continuousOn.mono hsub)
  obtain ⟨E,hE,hsecond⟩ := compact_common_abs (ι := Fin 2 × Fin 2) hK
    (fun ij => (urPartial_smooth (n := 0) hS (by exact hd ij.1) ij.2).continuousOn.mono hsub)
  refine ⟨B+D+E,by positivity,fun p hp => ⟨?_,?_,?_,hf.contDiffAt (hS.mem_nhds (hsub hp))⟩⟩
  · exact (hV p hp ()).trans (by linarith)
  · exact fun i => (hfirst p hp i).trans (by linarith)
  · exact fun i j => (hsecond p hp (i,j)).trans (by linarith)

private theorem urSlice_transverse {f : ℝ × ℝ → ℝ} {u r : ℝ}
    (hf : DifferentiableAt ℝ f (u,r)) :
    HasDerivAt (fun s => f (s,r)) (faceURPartial 0 f (u,r)) u :=
  hf.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u r))

private theorem urSlice_radial {f : ℝ × ℝ → ℝ} {u r : ℝ}
    (hf : DifferentiableAt ℝ f (u,r)) :
    HasDerivAt (fun s => f (u,s)) (faceURPartial 1 f (u,r)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r u).prodMk (hasDerivAt_id r))

private theorem rimTransverseJet_of_smooth {U I : Set ℝ} {uL uR R : ℝ}
    {f : ℝ × ℝ → ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (hu : Icc uL uR ⊆ U) (hr : Icc 0 R ⊆ I) (hf : ContDiffOn ℝ 2 f (U ×ˢ I)) :
    FaceRimTransverseJet uL uR R (Function.curry f)
      (Function.curry (faceURPartial 0 f))
      (Function.curry (faceURPartial 0 (faceURPartial 0 f))) := by
  have hs : Icc uL uR ×ˢ Ioc 0 R ⊆ U ×ˢ I :=
    fun _ h => ⟨hu h.1, hr (Ioc_subset_Icc_self h.2)⟩
  have hO := hU.prod hI
  have hd := urPartial_smooth (n := 1) hO (by exact hf) 0
  have hdd := urPartial_smooth (n := 0) hO (by exact hd) 0
  refine ⟨hf.continuousOn.mono hs,hd.continuousOn.mono hs,hdd.continuousOn.mono hs,?_,?_⟩
  · intro u hu r hr
    have hm : (u,r) ∈ Icc uL uR ×ˢ Ioc 0 R := ⟨Ioo_subset_Icc_self hu,hr⟩
    exact urSlice_transverse ((hf.contDiffAt (hO.mem_nhds (hs hm))).differentiableAt two_ne_zero)
  · intro u hu r hr
    have hm : (u,r) ∈ Icc uL uR ×ˢ Ioc 0 R := ⟨Ioo_subset_Icc_self hu,hr⟩
    exact urSlice_transverse ((hd.contDiffAt (hO.mem_nhds (hs hm))).differentiableAt one_ne_zero)

private def rimWeight (R : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 * ∫ s in R..q.2, f (q.1,s)/s^2

private theorem rimWeight_jet {U I : Set ℝ} {uL uR R r C : ℝ} {f : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hord : OrdConnected I)
    (hUC : Icc uL uR ⊆ U) (hIR : Icc 0 R ⊆ I) (h0 : (0 : ℝ) ∈ Ioo uL uR)
    (hf : ContDiffOn ℝ 2 f (U ×ˢ I)) (hr : r ∈ Ioo 0 R) (hr₁ : r ≤ 1) (hC : 0 ≤ C)
    (hF : ∀ t ∈ Icc 0 R, FaceURAmplitudeJet f (0,t) C C C) :
    FaceURAmplitudeJet (rimWeight R f) (0,r) (2*C) (2*C/r) (2*C/r^2) := by
  let Y := rimWeight R f
  let y := fun t => ∫ s in R..t, f (0,s)/s^2
  have hR : 0 < R := hr.1.trans hr.2
  have hU0 := hUC (Ioo_subset_Icc_self h0)
  have hO := hU.prod hI
  have hS : IsOpen (I ∩ Ioi (0 : ℝ)) := hI.inter isOpen_Ioi
  have hR' : R ∈ I ∩ Ioi (0 : ℝ) := ⟨hIR ⟨hR.le,le_rfl⟩,hR⟩
  have hr' : r ∈ I ∩ Ioi (0 : ℝ) := ⟨hIR (Ioo_subset_Icc_self hr),hr.1⟩
  have hdiv : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q/q.2^2) (U ×ˢ (I ∩ Ioi 0)) :=
    (hf.mono (prod_mono_right inter_subset_left)).div (contDiffOn_snd.pow 2)
      (fun q hq => pow_ne_zero 2 hq.2.2.ne')
  have hY : ContDiffAt ℝ 2 Y (0,r) :=
    ((contDiffOn_snd.mul (faceRimCartesian_contDiffOn_primitive hU hS
      (hord.inter (ordConnected_Ioi : OrdConnected (Ioi (0 : ℝ)))) hR' hdiv)).contDiffAt
      ((hU.prod hS).mem_nhds ⟨hU0,hr'⟩))
  have hfc : ContinuousOn (fun t => f (0,t)) (Ioc 0 R) :=
    hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hU0,hIR (Ioc_subset_Icc_self ht)⟩)
  have hdivc := hfc.div (continuousOn_id.pow 2) (fun _ ht => pow_ne_zero 2 ht.1.ne')
  have hy (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt y (f (0,t)/t^2) t :=
    faceRim_hasDerivAt_primitive hdivc ht
  have hYr (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (fun s => Y (0,s)) (y t + f (0,t)/t) t := by
    have he : t * (f (0,t)/t^2) = f (0,t)/t := by field_simp [ht.1.ne']
    have hm := (hasDerivAt_id' t).mul (hy t ht)
    change HasDerivAt _ (1*y t + t*(f (0,t)/t^2)) t at hm
    rw [one_mul,he] at hm
    exact hm.congr_of_eventuallyEq (.of_forall (fun _ => rfl))
  have hYrr : HasDerivAt (deriv (fun s => Y (0,s))) (faceURPartial 1 f (0,r)/r) r := by
    have hnear : deriv (fun s => Y (0,s)) =ᶠ[𝓝 r] fun t => y t + f (0,t)/t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      exact (hYr t ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hnear
    have hfr := urSlice_radial ((hF r (Ioo_subset_Icc_self hr)).smooth.differentiableAt two_ne_zero)
    convert (hy r hr).add (hfr.div (hasDerivAt_id' r) hr.1.ne') using 1
    simp only [mul_one]
    field_simp [hr.1.ne']
    ring
  have hyV := faceRim_abs_weighted_integral_le hr.1 hr.2.le
    (hdivc.mono fun _ ht => ⟨hr.1.trans_le ht.1,ht.2⟩)
    (fun t ht => (hF t ⟨hr.1.le.trans ht.1,ht.2⟩).value)
  have hV : |Y (0,r)| ≤ C := by
    change |r*y r| ≤ C
    rw [abs_mul,abs_of_pos hr.1]
    refine (mul_le_mul_of_nonneg_left hyV hr.1.le).trans ?_
    calc
      _ ≤ r*(C*(1/r)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_nonneg.mpr hR.le)) hC) hr.1.le
      _ = C := by field_simp [hr.1.ne']
  have hDr : |deriv (fun s => Y (0,s)) r| ≤ 2*C/r := by
    rw [(hYr r hr).deriv]
    have hYV := hyV.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (one_div_nonneg.mpr hR.le)) hC)
    have hFr : |f (0,r)/r| ≤ C/r := by
      rw [abs_div,abs_of_pos hr.1]
      exact div_le_div_of_nonneg_right (hF r (Ioo_subset_Icc_self hr)).value hr.1.le
    exact (abs_add_le_of_bounds hYV hFr).trans_eq (by ring)
  have hDrr : |deriv (deriv (fun s => Y (0,s))) r| ≤ C/r := by
    rw [hYrr.deriv,abs_div,abs_of_pos hr.1]
    exact div_le_div_of_nonneg_right ((hF r (Ioo_subset_Icc_self hr)).first 1) hr.1.le
  obtain ⟨hDu0,hDuu0,hDur,hDru⟩ :=
    faceRimWeightedTransverse_prices (rimTransverseJet_of_smooth hU hI hUC hIR hf) h0 hr
      (fun t ht => (hF t ⟨hr.1.le.trans ht.1,ht.2⟩).first 0)
      (fun t ht => (hF t ⟨hr.1.le.trans ht.1,ht.2⟩).second 0 0)
  have hSmall : C*(1-r/R) ≤ C := by
    exact (mul_le_mul_of_nonneg_left
      (sub_le_self _ (div_nonneg hr.1.le hR.le)) hC).trans_eq (mul_one C)
  have hOne : C ≤ C/r := (le_div_iff₀ hr.1).2 (mul_le_of_le_one_right hC hr₁)
  have hTwo : 2*C/r ≤ 2*C/r^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr.1)
    simpa [pow_two] using mul_le_of_le_one_right hr.1.le hr₁
  refine faceURAmplitudeJet_of_slices hY (hV.trans (by linarith)) ?_ ?_
  · intro i
    fin_cases i
    · exact (hDu0.trans hSmall).trans (hOne.trans (div_le_div_of_nonneg_right (by linarith) hr.1.le))
    · exact hDr
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (hDuu0.trans hSmall).trans
        (hOne.trans ((div_le_div_of_nonneg_right (by linarith) hr.1.le).trans hTwo))
    · exact hDur.trans hTwo
    · exact hDru.trans hTwo
    · exact hDrr.trans ((div_le_div_of_nonneg_right (by linarith) hr.1.le).trans hTwo)

private theorem urPartial_linear {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (i : Fin 2) :
    faceURPartial i (fun p => a*f p - g p) q =
      a*faceURPartial i f q - faceURPartial i g q := by
  unfold faceURPartial
  change (fderiv ℝ ((fun p => a*f p) - g) q) _ = _
  rw [((hf.hasFDerivAt.const_mul a).sub hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]

private theorem urJet_linear {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {a r C D : ℝ}
    (hf : FaceURAmplitudeJet f q C (C/r) (C/r^2))
    (hg : FaceURAmplitudeJet g q D (D/r) (D/r^2)) :
    let B := |a| * C+D
    FaceURAmplitudeJet (fun p => a*f p - g p) q B (B/r) (B/r^2) := by
  intro B
  have hf₀ := hf.smooth.differentiableAt two_ne_zero
  have hg₀ := hg.smooth.differentiableAt two_ne_zero
  refine ⟨abs_sub_le_of_bounds (abs_mul_le_of_bounds le_rfl hf.value) hg.value,?_,?_,
    (contDiffAt_const.mul hf.smooth).sub hg.smooth⟩
  · intro i
    rw [urPartial_linear hf₀ hg₀]
    exact (abs_sub_le_of_bounds (abs_mul_le_of_bounds le_rfl (hf.first i)) (hg.first i)).trans_eq
      (by dsimp [B]; ring)
  · intro i j
    have hNearF := hf.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)
    have hNearG := hg.smooth.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)
    have hEq : faceURPartial i (fun p => a*f p-g p) =ᶠ[𝓝 q]
        fun p => a*faceURPartial i f p - faceURPartial i g p := by
      filter_upwards [hNearF,hNearG] with p hp hp'
      exact urPartial_linear (hp.differentiableAt two_ne_zero) (hp'.differentiableAt two_ne_zero) i
    have he := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ =>
      L (Fin.cases (1,0) (fun _ => (0,1)) j)) hEq.fderiv_eq
    change faceURPartial j (faceURPartial i (fun p => a*f p-g p)) q =
      faceURPartial j (fun p => a*faceURPartial i f p - faceURPartial i g p) q at he
    rw [he, urPartial_linear (faceURPartial_differentiable hf.smooth i)
      (faceURPartial_differentiable hg.smooth i)]
    exact (abs_sub_le_of_bounds (abs_mul_le_of_bounds le_rfl (hf.second i j)) (hg.second i j)).trans_eq
      (by dsimp [B]; ring)

private theorem urJet_enlarge {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {r C D : ℝ}
    (hr : 0 < r) (h : C ≤ D) (hf : FaceURAmplitudeJet f q C (C/r) (C/r^2)) :
    FaceURAmplitudeJet f q D (D/r) (D/r^2) :=
  ⟨hf.value.trans h,fun i => (hf.first i).trans (div_le_div_of_nonneg_right h hr.le),
    fun i j => (hf.second i j).trans (div_le_div_of_nonneg_right h (sq_nonneg r)),hf.smooth⟩

private theorem urJet_weaken {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {r C : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hC : 0 ≤ C) (hf : FaceURAmplitudeJet f q C C C) :
    FaceURAmplitudeJet f q C (C/r) (C/r^2) :=
  ⟨hf.value,fun i => (hf.first i).trans
    ((le_div_iff₀ hr).2 (mul_le_of_le_one_right hC hr₁)),fun i j => (hf.second i j).trans
    ((le_div_iff₀ (sq_pos_of_pos hr)).2 (mul_le_of_le_one_right hC (pow_le_one₀ hr.le hr₁))),hf.smooth⟩

/-- The literal rim integrals on the punctured cone obey the uniform
Cartesian compact-move jet bounds. The unweighted forcings are smooth
on the signed strip and the coefficient `k` is nonzero there. -/
theorem faceRimFixedHarmonicCartesian_of_smooth_forcing (l : ℕ) (j : Fin (2*l+1))
    {U I : Set ℝ} {uL uR R : ℝ} (hR : 0 < R)
    {k h m τ : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hord : OrdConnected I)
    (hUC : Icc uL uR ⊆ U) (hIR : Icc 0 R ⊆ I) (h0 : (0 : ℝ) ∈ Ioo uL uR)
    (hk : ContDiffOn ℝ 2 (Function.uncurry k) (U ×ˢ I))
    (hh : ContDiffOn ℝ 2 (Function.uncurry h) (U ×ˢ I))
    (hm : ContDiffOn ℝ 2 (Function.uncurry m) (U ×ˢ I))
    (hτ : ContDiffOn ℝ 2 (Function.uncurry τ) (U ×ˢ I))
    (hKn : ∀ q : ℝ × ℝ, q ∈ U ×ˢ I → k q.1 q.2 ≠ 0) :
    ∃ C ≥ 0, ∀ r ∈ Ioo 0 R, r ≤ 1 → ∀ n : Angle,
      FaceMoveDisplacementCoordinateBound (faceRimFixedHarmonicCartesian l j R k h m τ)
        (0,r • n.val) C (C/r) (C/r^2) := by
  let a : ℝ := (l : ℝ)*(l+1)
  let A (q : ℝ × ℝ) := faceRimAlpha R (k q.1) (h q.1) q.2
  let F (q : ℝ × ℝ) := faceRimAngularSource R (k q.1) (h q.1) (m q.1) q.2
  let T (q : ℝ × ℝ) := q.2 * τ q.1 q.2 / 4
  let Y := rimWeight R F
  have hA : ContDiffOn ℝ 2 A (U ×ˢ I) :=
    faceRimCartesian_contDiffOn_primitive hU hI hord (hIR ⟨hR.le,le_rfl⟩)
      (hh.div (contDiffOn_const.mul hk) (fun q hq => mul_ne_zero two_ne_zero (hKn q hq)))
  have hF : ContDiffOn ℝ 2 F (U ×ˢ I) := (hk.mul hA).sub hm
  have hT : ContDiffOn ℝ 2 T (U ×ˢ I) := (contDiffOn_snd.mul hτ).div_const 4
  let E : Set (ℝ × ℝ) := {0} ×ˢ Icc 0 R
  have hE : IsCompact E := isCompact_singleton.prod isCompact_Icc
  have hSub : E ⊆ U ×ˢ I := by
    rintro ⟨u,r⟩ ⟨hu,hr⟩
    have hu0 : u = 0 := hu
    exact ⟨hu0.symm ▸ hUC (Ioo_subset_Icc_self h0),hIR hr⟩
  obtain ⟨CA,hCA,hAjet⟩ := compactURJet (hU.prod hI) hE hSub hA
  obtain ⟨CF,hCF,hFjet⟩ := compactURJet (hU.prod hI) hE hSub hF
  obtain ⟨CT,hCT,hTjet⟩ := compactURJet (hU.prod hI) hE hSub hT
  obtain ⟨N,hN,hρ⟩ := faceCartesian_radius_jet
  obtain ⟨CH,hCH,hH⟩ := faceAngular_fixed_harmonic_coordinate_jet QG.Scalar.Barriers.modes l j
  let V := CA+CT+2*CF + |a/2| * (2*CF)
  let D := (1+N)*V
  let W := (1+N)^2*V+N*V
  let C := 2*CH*(W+2*D+V)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨C,by dsimp [C]; positivity,fun r hr hr₁ n => ?_⟩
  have hEr : (0,r) ∈ E := ⟨rfl,Ioo_subset_Icc_self hr⟩
  have hYA := rimWeight_jet hU hI hord hUC hIR h0 hF hr hr₁ hCF
    (fun t ht => hFjet (0,t) ⟨rfl,ht⟩)
  have hβA := urJet_linear (a := a/2) hYA (urJet_weaken hr.1 hr₁ hCT (hTjet _ hEr))
  have hM₀ : 0 ≤ |a/2| * (2*CF) := by positivity
  have hα := urJet_enlarge hr.1 (show CA ≤ V by dsimp [V]; linarith)
    (urJet_weaken hr.1 hr₁ hCA (hAjet _ hEr))
  have hy := urJet_enlarge hr.1 (show 2*CF ≤ V by dsimp [V]; linarith) hYA
  have hβ := urJet_enlarge hr.1 (show |a/2| * (2*CF)+CT ≤ V by dsimp [V]; linarith) hβA
  let q : Four := (0,r • n.val)
  have hn : ‖q.2‖ = r := by
    simp [q,norm_smul,Real.norm_of_nonneg hr.1.le,mem_sphere_zero_iff_norm.mp n.property]
  have hq : q.2 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.1.ne')
  have hqUR : faceCartesianUR q = (0,r) := Prod.ext rfl hn
  have hJet := faceFixedHarmonicCartesian_jet hq (hρ q hq) (hH q hq)
    (by simpa only [hqUR,hn] using hα)
    (by simpa only [hqUR,hn] using hβ)
    (by simpa only [hqUR,hn] using hy)
  change FaceMoveDisplacementCoordinateBound (faceRimFixedHarmonicCartesian l j R k h m τ) q
    (2*CH*V) (2*CH*(D+V)/‖q.2‖) (C/‖q.2‖^2) at hJet
  rw [hn] at hJet
  refine ⟨fun i => (hJet.value i).trans ?_,fun i j => (hJet.first i j).trans ?_,
    hJet.second,hJet.smooth⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · apply div_le_div_of_nonneg_right _ hr.1.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith

end QG.Scalar.Laboratory
