import QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
import QG.Scalar.Measurements.NullFaces.Charts.FacePastTipReflection

/-! The reflected characteristic of the original marked upper Bondi cone. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology InnerProductSpace NNReal

namespace QG.Scalar.Laboratory
open NativePilotAdmission

open private bondi_components_smooth bondi_null_square bondi_rim_coordinates
  positive_on_Ioc norm_radial unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private compactTube_vectorField from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

private theorem upper_components_smooth {s : ℝ} (hs : s ∈ Icc 0 D.rim) (m : ℕ) :
    ContDiffAt ℝ m (pilotBondiTime D) s ∧ ContDiffAt ℝ m (pilotBondiRadius D) s := by
  rcases hs.1.eq_or_lt with he | h
  · subst s
    obtain ⟨δ,hδ,_,hU,_⟩ := D.upper.vertex
    have hP : ((0,0) : QuotientPoint) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
      ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,⟨neg_lt_zero.mpr hδ,hδ⟩⟩
    have hq := ((hU m).1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hP)).comp 0
      (show ContDiffAt ℝ m (fun s : ℝ => ((0 : ℝ),s)) 0 by fun_prop)
    exact ⟨hq.fst,hq.snd⟩
  · exact bondi_components_smooth (D.chart.2.1 ⟨h,hs.2⟩) m

/-- The original canonical radial label is the area radius at every
positive cut on the covered upper arc. -/
theorem facePast_upperArealLabel (A : PilotRadialADM D) {s : ℝ} (hs : s ∈ Ioc 0 D.rim)
    (hA : (pilotBondiTime D s,pilotBondiRadius D s) ∈ A.region) :
    facePast_radius A (pilotBondiTime D s,pilotBondiRadius D s) = s := by
  let n := axis (0 : Axis)
  let Y := axis (1 : Axis)
  let p := (pilotBondiTime D s,pilotBondiRadius D s)
  have hn : ‖n‖ = 1 := by simp [n,axis]
  have hY : ‖Y‖ = 1 := by simp [Y,axis]
  have hOrth : ⟪n,Y⟫_ℝ = 0 := by simp [n,Y,axis,EuclideanSpace.inner_single_right]
  have hYY : ⟪Y,Y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hY,one_pow]
  have hp := D.chart.2.1 hs
  have hr : 0 < p.2 := (D.upper.oriented (0,s) hp).2.1
  have hChart := ((D.chart.2.2.2 (0,s) hp).2.2.2.2 n hn).2
    (0 : QuotientPoint) (0 : QuotientPoint) Y Y
  have hX : polarFrame D.q (0,s) n 0 Y = (0,p.2 • Y) := by
    simp [polarFrame,hOrth,p,pilotBondiRadius]
  have hMetric := A.metric p.1 (p.2 • n) (by rwa [norm_radial hn hr]) (by rwa [norm_radial hn hr])
  rw [norm_radial hn hr,unit_radial hn hr] at hMetric
  have hIso := radialADMBilinear (A.ψ p) (A.lapse p) (A.shift p) p.2 hn (0,0) (0,0) Y Y
  simp only [hX,radialMap,hOrth,hYY,Prod.fst_zero,Prod.snd_zero,
    mul_zero,add_zero,sub_zero,zero_add,mul_one] at hChart
  have hAngular : metricPair (D.g (p.1,p.2 • n)) (0,p.2 • Y) (0,p.2 • Y) = s^2 := hChart
  rw [hMetric] at hAngular
  simp only [zero_smul,hOrth,sub_zero,zero_add,mul_zero,hYY,mul_one,add_zero] at hIso
  have he : (A.ψ p ^ 2*p.2)^2 = s^2 := by rw [← hAngular,hIso]; ring
  exact (sq_eq_sq₀ (mul_nonneg (sq_nonneg _) hr.le) hs.1.le).mp he

private theorem upper_radial_rate (A : PilotRadialADM D)
    (hA : ∀ s ∈ Icc 0 D.rim, (pilotBondiTime D s,pilotBondiRadius D s) ∈ A.region)
    {s : ℝ} (hs : s ∈ Ioc 0 D.rim) :
    deriv (pilotBondiRadius D) s =
      -(A.lightSpeed (pilotBondiTime D s,pilotBondiRadius D s) +
        A.shift (pilotBondiTime D s,pilotBondiRadius D s)) * deriv (pilotBondiTime D) s := by
  let f := pilotBondiTime D
  let ρ := pilotBondiRadius D
  let p (s : ℝ) := (f s,ρ s)
  let j (s : ℝ) := deriv ρ s + A.shift (p s) * deriv f s
  have hRim := D.regular.2.2.2.2.2.1
  have h0 : p 0 = (D.future,0) := D.ends.2.2.1
  have hTipDate : D.future ∈ D.slab := D.regular.2.1
    ⟨D.regular.2.2.1.le.trans D.regular.2.2.2.1.le,le_rfl⟩
  have hp0 : p 0 ∈ A.region := hA 0 ⟨le_rfl,hRim.le⟩
  have hShift0 : A.shift (p 0) = 0 := by
    rw [h0]
    exact (facePast_centreADM A hTipDate (h0 ▸ hp0)).1
  have hSpeed0 : 0 < A.lightSpeed (p 0) :=
    div_pos (A.lapse_pos _ hp0) (sq_pos_of_pos (A.ψ_pos _ hp0))
  have hPC : ContinuousAt p 0 := by
    obtain ⟨hf,hρ⟩ := upper_components_smooth (D := D) ⟨le_rfl,hRim.le⟩ 1
    exact hf.continuousAt.prodMk hρ.continuousAt
  have hN := A.open_region.mem_nhds hp0
  have hSpeedC : ContinuousAt A.lightSpeed (p 0) :=
    (A.lapse_smooth.contDiffAt hN).continuousAt.div
      ((A.ψ_smooth.contDiffAt hN).continuousAt.pow 2) (pow_ne_zero 2 (A.ψ_pos _ hp0).ne')
  have hV : ContinuousAt (A.lightSpeed ∘ p) 0 := hSpeedC.comp hPC
  have hS0 : ContinuousAt A.shift (p 0) := (A.shift_smooth.contDiffAt hN).continuousAt
  have hShiftC : ContinuousAt (fun u => |A.shift (p u)|) 0 := (hS0.comp hPC).abs
  have hShift : ∀ᶠ u in 𝓝[>] (0 : ℝ), |A.shift (p u)| < A.lightSpeed (p u) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (hShiftC.eventually_lt hV) (by simpa only [Function.comp_apply,hShift0,abs_zero] using hSpeed0)
  have hAtRim := pilotBondi_rim_inward_of_tip A (fun u hu => hA _ (Ioc_subset_Icc_self hu)) hShift
  have hJrim : 0 < j D.rim := by simpa only [j,show p D.rim = (0,b) from bondi_rim_coordinates D] using hAtRim
  have hSq (u : ℝ) (hu : u ∈ Ioc 0 D.rim) :
      j u ^ 2 = (A.lightSpeed (p u) * deriv f u)^2 ∧ deriv f u ≠ 0 :=
    bondi_null_square A (D.chart.2.1 hu) (hA _ (Ioc_subset_Icc_self hu))
      (D.upper.oriented (0,u) (D.chart.2.1 hu)).2.1
  have hSpeed (u : ℝ) (hu : u ∈ Ioc 0 D.rim) : 0 < A.lightSpeed (p u) := by
    have hAu := hA _ (Ioc_subset_Icc_self hu)
    exact div_pos (A.lapse_pos _ hAu) (sq_pos_of_pos (A.ψ_pos _ hAu))
  have hJne (u : ℝ) (hu : u ∈ Ioc 0 D.rim) : j u ≠ 0 := by
    have h := (hSq u hu).1
    exact fun hj => (pow_ne_zero 2 (mul_ne_zero (hSpeed u hu).ne' (hSq u hu).2)) (by simpa [hj] using h.symm)
  have hJcont : ContinuousOn j (Ioc 0 D.rim) := by
    intro u hu
    have hAu : p u ∈ A.region := hA _ (Ioc_subset_Icc_self hu)
    obtain ⟨hFu,hRu⟩ := upper_components_smooth (Ioc_subset_Icc_self hu) 2
    have hPu : ContinuousAt p u := hFu.continuousAt.prodMk hRu.continuousAt
    have hSu₀ : ContinuousAt A.shift (p u) :=
      (A.shift_smooth.contDiffAt (A.open_region.mem_nhds hAu)).continuousAt
    have hSu : ContinuousAt (fun s => A.shift (p s)) u := hSu₀.comp hPu
    have hF' := (hFu.derivWithin (m := 1) (by norm_num)).continuousAt
    have hR' := (hRu.derivWithin (m := 1) (by norm_num)).continuousAt
    exact (hR'.add (hSu.mul hF')).continuousWithinAt
  have hj := positive_on_Ioc hJcont hJne hJrim s hs
  have hf : deriv f s < 0 := (D.upper.oriented (0,s) (D.chart.2.1 hs)).2.2
  have he : j s = -(A.lightSpeed (p s) * deriv f s) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hSq s hs).1 with h | h
    · linarith only [h,hj,mul_neg_of_pos_of_neg (hSpeed s hs) hf]
    · exact h
  change deriv ρ s = -(A.lightSpeed (p s) + A.shift (p s)) * deriv f s
  dsimp only [j] at he
  linarith only [he]

/-- The characteristic is posed on the actual reflected chart. The input
tube covers both cuts, including their axes. The three field relations
are only needed along the positive-radius cuts. -/
structure FacePastReflectedTube (D : QG.Canonical.Null.Diamond e b z) where
  adm : PilotRadialADM D
  psi_smooth : ContDiffOn ℝ 4 adm.ψ adm.region
  lapse_smooth : ContDiffOn ℝ 4 adm.lapse adm.region
  shift_smooth : ContDiffOn ℝ 4 adm.shift adm.region
  upper_mem : ∀ s ∈ Icc 0 D.rim, (pilotBondiTime D s,pilotBondiRadius D s) ∈ adm.region
  lower_mem : ∀ s ∈ Icc 0 D.rim, (-pilotBondiTime D s,pilotBondiRadius D s) ∈ adm.region
  reflect : ∀ s ∈ Ioc 0 D.rim,
    let p := (pilotBondiTime D s,pilotBondiRadius D s)
    let q := (-p.1,p.2)
    adm.ψ q = adm.ψ p ∧ adm.lapse q = adm.lapse p ∧ adm.shift q = -adm.shift p

private theorem reflected_rate (F : FacePastReflectedTube D) {s : ℝ} (hs : s ∈ Icc 0 D.rim) :
    deriv (pilotBondiRadius D) s = deriv (fun u => -pilotBondiTime D u) s *
      facePast_speed F.adm (-pilotBondiTime D s,pilotBondiRadius D s) := by
  have hPos (s : ℝ) (hs : s ∈ Ioc 0 D.rim) :
      deriv (pilotBondiRadius D) s = deriv (fun u => -pilotBondiTime D u) s *
        facePast_speed F.adm (-pilotBondiTime D s,pilotBondiRadius D s) := by
    obtain ⟨hψ,hα,hβ⟩ := F.reflect s hs
    have hD := (upper_components_smooth (Ioc_subset_Icc_self hs) 1).1.differentiableAt one_ne_zero
    have hNeg : HasDerivAt (fun u => -pilotBondiTime D u) (-deriv (pilotBondiTime D) s) s := hD.hasDerivAt.neg
    change F.adm.ψ (-pilotBondiTime D s,pilotBondiRadius D s) = _ at hψ
    change F.adm.lapse (-pilotBondiTime D s,pilotBondiRadius D s) = _ at hα
    change F.adm.shift (-pilotBondiTime D s,pilotBondiRadius D s) = _ at hβ
    rw [upper_radial_rate F.adm F.upper_mem hs,hNeg.deriv]
    unfold facePast_speed PilotRadialADM.lightSpeed
    rw [hψ,hα,hβ]
    simp only [sub_neg_eq_add]
    ring
  rcases hs.1.eq_or_lt with he | hp
  · subst s
    have hRim := D.regular.2.2.2.2.2.1
    obtain ⟨hT,hR⟩ := upper_components_smooth (D := D) ⟨le_rfl,hRim.le⟩ 2
    let f (u : ℝ) := -pilotBondiTime D u
    let ρ := pilotBondiRadius D
    let p (u : ℝ) := (f u,ρ u)
    have hp : ContinuousAt p 0 := hT.continuousAt.neg.prodMk hR.continuousAt
    have hAt : p 0 ∈ F.adm.region := F.lower_mem 0 ⟨le_rfl,hRim.le⟩
    have hn := F.adm.open_region.mem_nhds hAt
    have hv₀ : ContinuousAt (facePast_speed F.adm) (p 0) :=
      ((F.lapse_smooth.contDiffAt hn).continuousAt.div
        ((F.psi_smooth.contDiffAt hn).continuousAt.pow 2)
        (pow_ne_zero 2 (F.adm.ψ_pos _ hAt).ne')).sub
        (F.shift_smooth.contDiffAt hn).continuousAt
    have hv : ContinuousAt (fun u => facePast_speed F.adm (p u)) 0 := hv₀.comp hp
    have hF' := (hT.neg.derivWithin (m := 1) (by norm_num)).continuousAt
    have hR' : ContinuousAt (deriv ρ) 0 := (hR.derivWithin (m := 1) (by norm_num)).continuousAt
    have hNear : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc 0 D.rim := Ioc_mem_nhdsGT hRim
    have he : (fun u => deriv ρ u) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun u => deriv f u * facePast_speed F.adm (p u)) :=
      hNear.mono (fun u hu => hPos u hu)
    have hL : Tendsto (fun u => deriv ρ u) (𝓝[>] (0 : ℝ)) (𝓝 (deriv ρ 0)) :=
      hR'.mono_left nhdsWithin_le_nhds
    have hU : Tendsto (fun u => deriv f u * facePast_speed F.adm (p u))
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv f 0 * facePast_speed F.adm (p 0))) :=
      (hF'.mul hv).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hL (hU.congr' he.symm)
  · exact hPos s ⟨hp,hs.2⟩

/-- Build the outgoing reference on the original marked past cone. The
compact ODE continuation agrees with the full reflected canonical arc. -/
theorem facePast_reference_of_tip_eq_with_hit (F : FacePastReflectedTube D)
    (hTip : D.past = -D.future) :
    ∃ R : FacePastADMReference D, ∀ s ∈ Ioc 0 D.rim,
      let q := (-pilotBondiTime D s,pilotBondiRadius D s)
      q.1 ∈ Ioc D.past 0 ∧ R.ray q.1 = q.2 ∧ facePast_radius R.adm q = s := by
  let A := F.adm
  let f (s : ℝ) := -pilotBondiTime D s
  let ρ := pilotBondiRadius D
  let p (s : ℝ) := (f s,ρ s)
  let I := Icc (0 : ℝ) D.rim
  have hRim := D.regular.2.2.2.2.2.1
  have hPast := D.regular.2.2.1
  have hf₀ : f 0 = D.past := (congrArg (fun q : QuotientPoint => -q.1) D.ends.2.2.1).trans hTip.symm
  have hf₁ : f D.rim = 0 := by
    change -(D.q (0,D.rim)).1 = 0
    rw [D.ends.2.2.2]
    exact neg_zero
  have hρ₀ : ρ 0 = 0 := congrArg Prod.snd D.ends.2.2.1
  have hρ₁ : ρ D.rim = b := congrArg Prod.snd D.ends.2.2.2
  have hFs (s : ℝ) (hs : s ∈ I) : ContDiffAt ℝ 2 f s :=
    (upper_components_smooth hs 2).1.neg
  have hRs (s : ℝ) (hs : s ∈ I) : ContDiffAt ℝ 2 ρ s :=
    (upper_components_smooth hs 2).2
  have hFc : ContinuousOn f I := fun s hs => (hFs s hs).continuousAt.continuousWithinAt
  have hPc : ContinuousOn p I := hFc.prodMk (fun s hs => (hRs s hs).continuousAt.continuousWithinAt)
  have hSlope (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : 0 < deriv f s := by
    have h := (D.upper.oriented (0,s) (D.chart.2.1 hs)).2.2
    have hT : HasDerivAt (fun u => -pilotBondiTime D u) (-deriv (pilotBondiTime D) s) s :=
      ((upper_components_smooth (Ioc_subset_Icc_self hs) 1).1.differentiableAt
        one_ne_zero).hasDerivAt.neg
    change 0 < deriv (fun u => -pilotBondiTime D u) s
    rw [hT.deriv]
    exact neg_pos.mpr h
  have hMono : StrictMonoOn f I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hFc
    intro s hs
    rw [interior_Icc] at hs
    exact hSlope s (Ioo_subset_Ioc_self hs)
  have hImage : f '' I = Icc D.past 0 := by
    rw [hFc.image_Icc_of_monotoneOn hRim.le hMono.monotoneOn,hf₀,hf₁]
  let W (q : ℝ × ℝ) := ((1 : ℝ),facePast_speed A q)
  have hW : ContDiffOn ℝ 4 W A.region :=
    contDiffOn_const.prodMk ((F.lapse_smooth.div (F.psi_smooth.pow 2)
      (fun q hq => pow_ne_zero 2 (A.ψ_pos q hq).ne')).sub F.shift_smooth)
  have hpA (s : ℝ) (hs : s ∈ I) : p s ∈ A.region := F.lower_mem s hs
  have hpD (s : ℝ) (hs : s ∈ I) : HasDerivAt p (deriv f s • W (p s)) s := by
    have hT := ((hFs s hs).differentiableAt (by norm_num)).hasDerivAt
    have hR := ((hRs s hs).differentiableAt (by norm_num)).hasDerivAt
    have h := reflected_rate F hs
    change deriv ρ s = deriv f s * facePast_speed A (p s) at h
    simpa only [W,Prod.smul_mk,smul_eq_mul,mul_one,← h] using hT.prodMk hR
  let K := p '' I
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hPc
  have hKA : K ⊆ A.region := by rintro q ⟨s,hs,rfl⟩; exact hpA s hs
  obtain ⟨O,B,L,M,hO,hKO,hOA,hBW,hB,hL,hM⟩ :=
    compactTube_vectorField (by decide : (1 : ℕ) ≤ 4) A.open_region hK hKA hW
  let G (q : ℝ × ℝ) := ((1 : ℝ),(B q).2)
  have hGW : EqOn G W O := by
    intro q hq
    have h := congrArg Prod.snd (hBW hq)
    exact Prod.ext rfl h
  have hG : ContDiff ℝ 4 G := contDiff_const.prodMk hB.snd
  have hLG : ∀ q, ‖G q‖ ≤ (max 1 L : ℝ≥0) := by
    intro q
    change ‖((1 : ℝ),(B q).2)‖ ≤ (max 1 L : ℝ≥0)
    rw [Prod.norm_def,norm_one,NNReal.coe_max,NNReal.coe_one]
    exact max_le_max le_rfl ((norm_snd_le (B q)).trans (hL q))
  have hMG : LipschitzWith M G := by
    have h := (LipschitzWith.const (α := ℝ × ℝ) (1 : ℝ)).prodMk
      (LipschitzWith.prod_snd.comp hM)
    rw [one_mul,max_eq_right zero_le] at h
    exact h
  let T := 2 * (-D.past + 1)
  let R := ‖p 0‖ + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hi : p 0 ∈ ball 0 R := by rw [mem_ball,dist_zero_right]; dsimp [R]; linarith
  obtain ⟨Z,hZ,hZprop⟩ := bounded_contDiff_slab_flow (by decide : (1 : ℕ) ≤ 4)
    hG hLG hMG hR hT
  let y (u : ℝ) := Z (p 0,u)
  let J := Ioo (-T) T
  have hJ : IsOpen J := isOpen_Ioo
  have hy (u : ℝ) (hu : u ∈ J) : HasDerivAt y (G (y u)) u := (hZprop _ hi).2 u hu
  have hy₀ : y 0 = p 0 := (hZprop _ hi).1
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hT,hT⟩
  have hyT (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun s => (y s).1) 1 u := (hy u hu).fst
  have hDate : EqOn (fun u => (y u).1) (fun u => D.past+u) J := by
    refine hJ.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun u hu => (hyT u hu).differentiableAt.differentiableWithinAt)
      (fun u _ => ((hasDerivAt_id' u).const_add D.past).differentiableAt.differentiableWithinAt)
      ?_ h0J ?_
    · intro u hu
      have hRight : HasDerivAt (fun s => D.past + s) 1 u := (hasDerivAt_id' u).const_add _
      exact (hyT u hu).deriv.trans hRight.deriv.symm
    · rw [hy₀,add_zero]
      exact hf₀
  let τ (s : ℝ) := f s - D.past
  have hτI (s : ℝ) (hs : s ∈ I) : τ s ∈ Icc 0 (-D.past) := by
    have h := show f s ∈ Icc D.past 0 from hImage ▸ mem_image_of_mem f hs
    exact ⟨sub_nonneg.mpr h.1,by dsimp [τ]; linarith [h.2]⟩
  have hClipI (s : ℝ) (hs : s ∈ I) : τ s ∈ Ioo (-T/2) (T/2) := by
    obtain ⟨h₁,h₂⟩ := hτI s hs
    exact ⟨by dsimp [T]; linarith,by dsimp [T]; linarith⟩
  have hJτ (s : ℝ) (hs : s ∈ I) : τ s ∈ J := by
    obtain ⟨h₁,h₂⟩ := hClipI s hs
    exact ⟨by linarith,by linarith⟩
  have hτD (s : ℝ) (hs : s ∈ I) : HasDerivAt τ (deriv f s) s :=
    ((hFs s hs).differentiableAt (by norm_num)).hasDerivAt.sub_const _
  have hSc : ContinuousOn (fun s => ‖deriv f s‖) I := fun s hs =>
    ((hFs s hs).derivWithin (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hSc
  let C' : ℝ≥0 := ⟨max 0 C,le_max_left _ _⟩
  have hCbound (s : ℝ) (hs : s ∈ I) : ‖deriv f s‖₊ ≤ C' :=
    (hC ⟨s,hs,rfl⟩).trans (le_max_right _ _)
  have hEq : EqOn (y ∘ τ) p I := by
    apply ODE_solution_unique_of_mem_Icc_right
      (K := C' * M) (s := fun _ => univ) (v := fun s q => deriv f s • G q)
    · intro s hs
      exact (((lipschitzWith_smul (deriv f s)).comp hMG).weaken
        (mul_le_mul_left (hCbound s (Ico_subset_Icc_self hs)) _)).lipschitzOnWith
    · intro s hs
      exact ((hy _ (hJτ s hs)).scomp s (hτD s hs)).continuousAt.continuousWithinAt
    · intro s hs
      exact ((hy _ (hJτ s (Ico_subset_Icc_self hs))).scomp s
        (hτD s (Ico_subset_Icc_self hs))).hasDerivWithinAt
    · exact fun _ _ => mem_univ _
    · exact hPc
    · intro s hs
      rw [hGW (hKO ⟨s,Ico_subset_Icc_self hs,rfl⟩)]
      exact (hpD _ (Ico_subset_Icc_self hs)).hasDerivWithinAt
    · exact fun _ _ => mem_univ _
    · simp [τ,hf₀,hy₀]
  let u (t : ℝ) := max (-T/2) (min (T/2) (t-D.past))
  let flow (t : ℝ) := y (u t)
  have hSub : Continuous (fun t : ℝ => t-D.past) := continuous_id.sub continuous_const
  have huC : Continuous u := continuous_const.max (continuous_const.min hSub)
  have huJ (t : ℝ) : u t ∈ J := by
    have h1 : -T/2 ≤ u t := le_max_left _ _
    have h2 : u t ≤ T/2 := max_le (by linarith) (min_le_left _ _)
    exact ⟨by linarith,by linarith⟩
  have hFlowC : Continuous flow := continuous_iff_continuousAt.mpr fun t =>
    (hy _ (huJ t)).continuousAt.comp huC.continuousAt
  let S := ((fun t : ℝ => t-D.past) ⁻¹' Ioo (-T/2) (T/2)) ∩ flow ⁻¹' O
  have hS : IsOpen S := (isOpen_Ioo.preimage hSub).inter (hO.preimage hFlowC)
  have hu (t : ℝ) (ht : t-D.past ∈ Ioo (-T/2) (T/2)) : u t = t-D.past := by
    change max (-T/2) (min (T/2) (t-D.past)) = _
    rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
  have hFlow (s : ℝ) (hs : s ∈ I) : flow (f s) = p s := by
    change y (u (f s)) = p s
    rw [hu _ (hClipI s hs)]
    exact hEq hs
  have hIn (s : ℝ) (hs : s ∈ I) : f s ∈ S :=
    ⟨hClipI s hs,by change flow (f s) ∈ O; rw [hFlow s hs]; exact hKO ⟨s,hs,rfl⟩⟩
  have hFlowD (t : ℝ) (ht : t ∈ S) :
      HasDerivAt flow (W (flow t)) t ∧ (flow t).1 = t := by
    have hN : ∀ᶠ w in 𝓝 t, w-D.past ∈ Ioo (-T/2) (T/2) :=
      hSub.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht.1)
    have hU : u t = t-D.past := hu t ht.1
    have hDJ : t-D.past ∈ J := hU ▸ huJ t
    have hD := (hy _ hDJ).scomp t ((hasDerivAt_id' t).sub_const D.past)
    rw [one_smul] at hD
    have hEqN : flow =ᶠ[𝓝 t] (fun w => y (w-D.past)) := hN.mono fun w hw => by simp [flow,hu w hw]
    have hD' := hD.congr_of_eventuallyEq hEqN
    have hW' : G (y (t-D.past)) = W (flow t) := by
      rw [← hEqN.eq_of_nhds]
      exact hGW ht.2
    refine ⟨hW' ▸ hD',?_⟩
    have hY : (y (t-D.past)).1 = D.past + (t-D.past) := hDate hDJ
    rw [hEqN.eq_of_nhds,hY]
    ring
  let A' : PilotRadialADM D :=
    { A with
      region := A.region ∩ Prod.fst ⁻¹' S
      open_region := A.open_region.inter (hS.preimage continuous_fst)
      rim_mem := ⟨A.rim_mem,hf₁ ▸ hIn _ ⟨hRim.le,le_rfl⟩⟩
      ψ_pos := fun q hq => A.ψ_pos q hq.1
      lapse_pos := fun q hq => A.lapse_pos q hq.1
      ψ_smooth := A.ψ_smooth.mono inter_subset_left
      lapse_smooth := A.lapse_smooth.mono inter_subset_left
      shift_smooth := A.shift_smooth.mono inter_subset_left
      metric := fun t y hq hr => A.metric t y hq.1 hr }
  let ray (t : ℝ) := (flow t).2
  have hMark (s : ℝ) (hs : s ∈ I) : ray (f s) = ρ s := by
    have h := congrArg Prod.snd (hFlow s hs)
    exact h
  have hPoint (s : ℝ) (hs : s ∈ I) : (f s,ray (f s)) = p s := Prod.ext rfl (hMark s hs)
  have hTube (t : ℝ) (ht : t ∈ Icc D.past 0) : (t,ray t) ∈ A'.region := by
    obtain ⟨s,hs,he⟩ := hImage.symm ▸ ht
    rw [← he,hPoint s hs]
    exact ⟨hpA s hs,hIn s hs⟩
  refine ⟨⟨A',F.psi_smooth.mono inter_subset_left,F.lapse_smooth.mono inter_subset_left,
    F.shift_smooth.mono inter_subset_left,ray,hFlowC.snd,hf₀ ▸ (hMark 0 ⟨le_rfl,hRim.le⟩ |>.trans hρ₀),
    hf₁ ▸ (hMark D.rim ⟨hRim.le,le_rfl⟩ |>.trans hρ₁),hTube,?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨hd,hFirst⟩ := hFlowD t ht.2
    have he : flow t = (t,ray t) := Prod.ext hFirst rfl
    have h := hd.snd
    rw [he] at h
    exact h
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := hImage.symm ▸ Ioc_subset_Icc_self ht
    have hs' : s ∈ Ioc 0 D.rim := by
      refine ⟨lt_of_le_of_ne hs.1 (fun he => ?_),hs.2⟩
      exact ht.1.ne' (he.symm ▸ hf₀)
    let R (t : ℝ) := facePast_radius A' (t,ray t)
    have hRline : EqOn (R ∘ f) id I := by
      intro s hs
      rcases hs.1.eq_or_lt with he | h
      · subst s
        change facePast_radius A (f 0,ray (f 0)) = 0
        rw [hMark 0 hs,hρ₀]
        simp [facePast_radius]
      · change facePast_radius A (f s,ray (f s)) = s
        rw [hPoint s hs]
        have hParity := (F.reflect s ⟨h,hs.2⟩).1
        change A.ψ (p s) = A.ψ (pilotBondiTime D s,pilotBondiRadius D s) at hParity
        unfold facePast_radius
        rw [hParity]
        exact facePast_upperArealLabel A ⟨h,hs.2⟩ (F.upper_mem s hs)
    have hC : ContDiffAt ℝ 1 (facePast_radius A) (f s,ray (f s)) := by
      have hp := A.open_region.mem_nhds (hTube (f s) (Ioc_subset_Icc_self ht)).1
      exact ((((F.psi_smooth.contDiffAt hp).pow 2).mul contDiffAt_snd).of_le (by norm_num))
    have hRayD : HasDerivAt ray (W (flow (f s))).2 (f s) := (hFlowD (f s) (hIn s hs)).1.snd
    have hPairD : DifferentiableAt ℝ (fun t => (t,ray t)) (f s) :=
      differentiableAt_id.prodMk hRayD.differentiableAt
    have hRD : DifferentiableAt ℝ R (f s) := by
      change DifferentiableAt ℝ (facePast_radius A ∘ fun t => (t,ray t)) (f s)
      have hCD : DifferentiableAt ℝ (facePast_radius A) (f s,ray (f s)) :=
        hC.differentiableAt one_ne_zero
      exact hCD.comp (f s) hPairD
    have hF := ((hFs s hs).differentiableAt (by norm_num)).hasDerivAt
    have hComp := hRD.hasDerivAt.scomp s hF
    have hUn : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc hRim s hs
    have hdId : HasDerivWithinAt id (deriv f s • deriv R (f s)) I s :=
      hComp.hasDerivWithinAt.congr (fun u hu => (hRline hu).symm) (hRline hs).symm
    have hD := (hdId.derivWithin hUn).symm.trans ((hasDerivAt_id' s).hasDerivWithinAt.derivWithin hUn)
    have he : deriv R (f s) = (deriv f s)⁻¹ := by
      rw [smul_eq_mul] at hD
      rw [← one_div]
      exact (eq_div_iff (hSlope s hs').ne').mpr (by simpa only [mul_comm] using hD)
    change 0 < deriv R (f s)
    rw [he]
    exact inv_pos.mpr (hSlope s hs')

  · intro s hs
    have hsI : s ∈ I := Ioc_subset_Icc_self hs
    have hzero : (0 : ℝ) ∈ I := ⟨le_rfl,hRim.le⟩
    have hrim : D.rim ∈ I := ⟨hRim.le,le_rfl⟩
    have hLower := hMono hzero hsI hs.1
    have hUpper := hMono.monotoneOn hsI hrim hs.2
    rw [hf₀] at hLower
    rw [hf₁] at hUpper
    refine ⟨⟨hLower,hUpper⟩,hMark s hsI,?_⟩
    change A.ψ (p s)^2 * ρ s = s
    rw [show A.ψ (p s) = A.ψ (pilotBondiTime D s,pilotBondiRadius D s) from (F.reflect s hs).1]
    exact facePast_upperArealLabel A hs (F.upper_mem s hsI)

/-- Build the reference on the actual reflected lower frontier. -/
theorem facePast_reference_of_tip_eq (F : FacePastReflectedTube D)
    (hTip : D.past = -D.future) : Nonempty (FacePastADMReference D) := by
  obtain ⟨R,_⟩ := facePast_reference_of_tip_eq_with_hit F hTip
  exact ⟨R⟩

/-- Supply the reference using the actual reflected lower frontier and the
covered reflected spherical tube. -/
theorem facePast_reference_of_reflection (F : FacePastReflectedTube D)
    (hReflect : ∀ p : Four, p.1 ∈ D.slab → -p.1 ∈ D.slab → ∀ v : Four,
      metricPair (D.g (reflectADML p)) (-reflectADML v) (-reflectADML v) =
        metricPair (D.g p) v v) : Nonempty (FacePastADMReference D) :=
  facePast_reference_of_tip_eq F (facePast_tip_eq_neg_future hReflect)

/-- The complete outgoing chart construction from the reflected tube, with
the original areal rim. -/
theorem facePast_canonicalArealChart_of_reflection (F : FacePastReflectedTube D)
    (hReflect : ∀ p : Four, p.1 ∈ D.slab → -p.1 ∈ D.slab → ∀ v : Four,
      metricPair (D.g (reflectADML p)) (-reflectADML v) (-reflectADML v) =
        metricPair (D.g p) v v) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim := by
  obtain ⟨R⟩ := facePast_reference_of_reflection F hReflect
  exact facePast_canonicalArealChart_exists R

end QG.Scalar.Laboratory
