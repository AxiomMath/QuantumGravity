import QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet
import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiPastCharacteristic
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCompactReferenceSlab
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadiusInverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Outgoing past areal coordinates in the original ADM metric. -/

noncomputable section
open Filter Set MeasureTheory Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open NativePilotAdmission
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private fiberEquiv from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadiusInverse
open private faceSignedArealAverage_eq from QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet
open private radialADM_pair norm_radial unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

private theorem primitive_deriv {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hC : J.OrdConnected) (hf : ContinuousOn f J) {a t : ℝ} (ha : a ∈ J) (ht : t ∈ J) :
    HasDerivAt (fun d => ∫ s in a..d, f s) (f t) t := by
  have hfc := hf.continuousAt (hJ.mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hC.uIcc_subset ha ht)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter hJ hf t ht) hfc

/-- Invert minus elapsed proper time along the regular centre. -/
theorem facePast_properTime (A : PilotRadialADM D)
    (hTip : (D.past,0) ∈ A.region)
    (hLapse : ContDiffOn ℝ 4 A.lapse A.region) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∃ T : ℝ → ℝ,
      ContDiffOn ℝ 4 T U ∧ T 0 = D.past ∧
      ∀ u ∈ U, (T u,0) ∈ A.region ∧
        -(∫ s in D.past..T u, A.lapse (s,0)) = u ∧
        HasDerivAt T (-(A.lapse (T u,0))⁻¹) u := by
  let α (t : ℝ) := A.lapse (t,0)
  let f (t : ℝ) := -(∫ s in D.past..t, α s)
  have hopen : IsOpen ((fun s : ℝ => (s,(0 : ℝ))) ⁻¹' A.region) :=
    A.open_region.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨l,h,⟨hl,hh⟩,hJ⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hTip)
  let J := Ioo l h
  have hp : D.past ∈ J := ⟨hl,hh⟩
  have hα : ContDiffOn ℝ 4 α J := hLapse.comp (by fun_prop) (fun s hs => hJ hs)
  have hF (s : ℝ) (hs : s ∈ J) : HasDerivAt f (-α s) s :=
    (primitive_deriv isOpen_Ioo ordConnected_Ioo hα.continuousOn hp hs).neg
  have hf : ContDiffOn ℝ 4 f J := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 3) isOpen_Ioo).mpr
    refine ⟨fun s hs => (hF s hs).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (hα.of_le (by decide : (3 : ℕ∞ω) ≤ 4)).neg.congr (fun s hs => (hF s hs).deriv)
  have hf0 : f D.past = 0 := by simp [f]
  have hD := (hf.contDiffAt (isOpen_Ioo.mem_nhds hp)).hasStrictDerivAt' (hF D.past hp) (by decide)
  have hne : -α D.past ≠ 0 := neg_ne_zero.mpr (A.lapse_pos _ hTip).ne'
  have hE := hD.hasStrictFDerivAt_equiv hne
  let H := hE.toOpenPartialHomeomorph f
  let T := H.symm
  have hTar : (0 : ℝ) ∈ H.target := hf0 ▸ hE.image_mem_toOpenPartialHomeomorph_target
  have hT0 : T 0 = D.past := hf0 ▸ hE.localInverse_apply_image
  let U := H.target ∩ T ⁻¹' J
  have hU : IsOpen U := H.continuousOn_symm.isOpen_inter_preimage H.open_target isOpen_Ioo
  have hEq (u : ℝ) (hu : u ∈ U) : f (T u) = u := H.right_inv hu.1
  have hTL (u : ℝ) (hu : u ∈ U) :
      ∀ᶠ t in 𝓝 (T u), T (f t) = t :=
    by
      filter_upwards [H.open_source.mem_nhds (H.map_target hu.1)] with t ht
      exact H.left_inv ht
  refine ⟨U,hU,⟨hTar,by simpa only [mem_preimage,hT0] using hp⟩,T,?_,hT0,?_⟩
  · intro u hu
    have hfu := hf.contDiffAt (isOpen_Ioo.mem_nhds hu.2)
    have hdu := hF (T u) hu.2
    have hneq : -α (T u) ≠ 0 := neg_ne_zero.mpr (A.lapse_pos _ (hJ hu.2)).ne'
    let B := (hfu.hasStrictDerivAt' hdu (by decide)).hasStrictFDerivAt_equiv hneq
    have hInv : ContDiffAt ℝ 4 (hfu.localInverse B.hasFDerivAt (by decide)) (f (T u)) :=
      hfu.to_localInverse B.hasFDerivAt (by decide)
    have hSame : T =ᶠ[𝓝 (f (T u))] hfu.localInverse B.hasFDerivAt (by decide) :=
      B.localInverse_unique (hTL u hu)
    exact ((hEq u hu) ▸ (hInv.congr_of_eventuallyEq hSame)).contDiffWithinAt
  · intro u hu
    refine ⟨hJ hu.2,hEq u hu,?_⟩
    have hInv := HasDerivAt.of_local_left_inverse (H.continuousAt_symm hu.1)
      (show HasDerivAt f (-α (T u)) (T u) from hF _ hu.2)
      (neg_ne_zero.mpr (A.lapse_pos _ (hJ hu.2)).ne')
      (by filter_upwards [hU.mem_nhds hu] with s hs; exact hEq s hs)
    simpa [α] using hInv

/-- Outgoing radial coordinate velocity in the isotropic ADM quotient. -/
def facePast_speed (A : PilotRadialADM D) (p : ℝ × ℝ) : ℝ :=
  A.lightSpeed p - A.shift p

/-- The physical sphere radius of the original radial ADM representative. -/
def facePast_radius (A : PilotRadialADM D) (p : ℝ × ℝ) : ℝ :=
  A.ψ p ^ 2 * p.2

/-- Smooth dependence through a compact outgoing reference arc, expressed in
ADM time. The origin of the flow parameter is the actual date of each tip. -/
theorem facePast_outgoingFamily (A : PilotRadialADM D)
    (hSpeed : ContDiffOn ℝ 4 (facePast_speed A) A.region)
    {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) {T : ℝ → ℝ}
    (hT : ContDiffOn ℝ 4 T U) (hT0 : T 0 = D.past)
    {ρ₀ : ℝ → ℝ} (hRefC : Continuous ρ₀) (hRef0 : ρ₀ D.past = 0)
    (hRef : ∀ t ∈ Icc D.past 0, (t,ρ₀ t) ∈ A.region)
    (hRefD : ∀ t, (t,ρ₀ t) ∈ A.region →
      HasDerivAt ρ₀ (facePast_speed A (t,ρ₀ t)) t) :
    ∃ P : Set ℝ, IsOpen P ∧ 0 ∈ P ∧ P ⊆ U ∧ ∃ δ > (0 : ℝ),
      ∃ ρ : ℝ × ℝ → ℝ,
        let J := Ioo (D.past-δ) δ
        ContDiffOn ℝ 4 ρ (P ×ˢ J) ∧
        (∀ u ∈ P, T u ∈ J ∧ ρ (u,T u) = 0) ∧
        (∀ u ∈ P, ∀ t ∈ J, (t,ρ (u,t)) ∈ A.region ∧
          HasDerivAt (fun s => ρ (u,s)) (facePast_speed A (t,ρ (u,t))) t) ∧
        ∀ t ∈ J, ρ (0,t) = ρ₀ t := by
  let f (p : ℝ × ℝ) := ((1 : ℝ),facePast_speed A p)
  let initial (p : ℝ × Space3) := (T p.1,(0 : ℝ))
  let ref (_ : Space3) (s : ℝ) := (D.past+s,ρ₀ (D.past+s))
  have hB : 0 < -D.past := neg_pos.mpr D.regular.2.2.1
  have hi : ContDiffOn ℝ 4 initial (U ×ˢ univ) :=
    (hT.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiffOn_const
  obtain ⟨ε,hε,d,hd,N,_,hN,_,Z,hZ,hInit,hODE,hAgree⟩ :=
    contDiff_slab_of_compact_reference (m := 4) (by decide) A.open_region
      (contDiffOn_const.prodMk hSpeed) hB (hU.prod isOpen_univ)
      (fun _ hp => ⟨(mem_singleton_iff.mp hp.1).symm ▸ h0,mem_univ _⟩) hi
      (show Continuous (fun p : Space3 × ℝ => ref p.1 p.2) from
        (continuous_const.add continuous_snd).prodMk
          (hRefC.comp (continuous_const.add continuous_snd)))
      (fun _ => by simp [initial,ref,hT0,hRef0])
      (fun _ _ s hs => hRef _ ⟨by linarith [hs.1],by linarith [hs.2]⟩)
      (fun _ s hs => by
        have h₁ : HasDerivAt (fun s : ℝ => D.past+s) 1 s :=
          (hasDerivAt_id s).const_add _
        have h₂ := (hRefD _ hs).scomp s h₁
        rw [one_smul] at h₂
        exact h₁.prodMk h₂)
  let n := axis (0 : Axis)
  have hn : n ∈ N := hN (by simp [n,axis])
  let δ := d/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let P := (U ∩ Ioo (-ε) ε) ∩ T ⁻¹' Ioo (D.past-δ) (D.past+δ)
  have hP : IsOpen P := (hT.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hU.inter isOpen_Ioo) isOpen_Ioo
  have hP0 : (0 : ℝ) ∈ P := ⟨⟨h0,neg_lt_zero.mpr hε,hε⟩, by
    change T 0 ∈ Ioo (D.past-δ) (D.past+δ)
    rw [hT0]; exact ⟨by linarith,by linarith⟩⟩
  let J := Ioo (D.past-δ) δ
  let arg (p : ℝ × ℝ) := ((p.1,n),p.2-T p.1)
  let ρ (p : ℝ × ℝ) := (Z (arg p)).2
  have hArg (p : ℝ × ℝ) (hp : p ∈ P ×ˢ J) :
      arg p ∈ (Ioo (-ε) ε ×ˢ N) ×ˢ Ioo (-d) (-D.past+d) := by
    have ht : T p.1 ∈ Ioo (D.past-δ) (D.past+δ) := hp.1.2
    refine ⟨⟨hp.1.1.2,hn⟩,?_⟩
    change p.2 - T p.1 ∈ Ioo (-d) (-D.past+d)
    exact ⟨by linarith [hp.2.1,ht.2,show δ = d/2 from rfl],
      by linarith [hp.2.2,ht.1,show δ = d/2 from rfl]⟩
  refine ⟨P,hP,hP0,fun _ hu => hu.1.1,δ,hδ,ρ,?_,?_,?_,?_⟩
  · have hTP : ContDiffOn ℝ 4 (fun p : ℝ × ℝ => T p.1) (P ×ˢ J) :=
      hT.comp contDiff_fst.contDiffOn (fun _ hp => hp.1.1.1)
    exact (hZ.comp ((contDiff_fst.contDiffOn.prodMk contDiffOn_const).prodMk
      (contDiff_snd.contDiffOn.sub hTP)) hArg).snd
  · intro u hu
    have ht : T u ∈ Ioo (D.past-δ) (D.past+δ) := hu.2
    exact ⟨⟨ht.1,ht.2.trans (add_lt_of_neg_left _ D.regular.2.2.1)⟩, by
      simp only [ρ,arg,sub_self,hInit u hu.1.2 n hn,initial]⟩
  · intro u hu t ht
    have ha := (hArg (u,t) ⟨hu,ht⟩).2
    have he (s : ℝ) (hs : s ∈ Ioo (-d) (-D.past+d)) :
        HasDerivAt (fun w => (Z ((u,n),w)).1 - w) 0 s := by
      have hD₁ : HasDerivAt (fun w => (Z ((u,n),w)).1) 1 s :=
        (hODE u hu.1.2 n hn s hs).2.fst
      have hD' := hD₁.sub (hasDerivAt_id s)
      rw [sub_self] at hD'
      exact hD'
    have hI0 : (0 : ℝ) ∈ Ioo (-d) (-D.past+d) :=
      ⟨neg_lt_zero.mpr hd,add_pos hB hd⟩
    have hv := (convex_Ioo (-d) (-D.past+d)).is_const_of_fderivWithin_eq_zero
      (f := fun w => (Z ((u,n),w)).1 - w)
      (fun s hs => (he s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (he s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioo.uniqueDiffWithinAt hs) |>.trans (by simp))
      ha hI0
    have hDate : (Z ((u,n),t-T u)).1 = t := by
      rw [hInit u hu.1.2 n hn] at hv
      change (Z ((u,n),t-T u)).1 - (t-T u) = T u - 0 at hv
      linarith
    have heq : Z ((u,n),t-T u) = (t,ρ (u,t)) := Prod.ext hDate rfl
    have hO := hODE u hu.1.2 n hn (t-T u) ha
    refine ⟨heq ▸ hO.1,?_⟩
    have hsub : HasDerivAt (fun s : ℝ => s-T u) 1 t := (hasDerivAt_id t).sub_const _
    have hD₂ : HasDerivAt (fun w => (Z ((u,n),w)).2)
        (facePast_speed A (Z ((u,n),t-T u))) (t-T u) := hO.2.snd
    rw [heq] at hD₂
    have hD' := hD₂.scomp t hsub
    rw [one_smul] at hD'
    exact hD'
  · intro t ht
    have ha := (hArg (0,t) ⟨hP0,ht⟩).2
    change (Z ((0,n),t-T 0)).2 = ρ₀ t
    rw [hAgree n hn _ ha]
    change ρ₀ (D.past+(t-T 0)) = ρ₀ t
    rw [hT0]
    congr 1
    ring

/-- A single areal inverse on an open product containing both endpoints.
Only the central-slab slope and endpoint radii enter the neighbourhood selection. -/
theorem facePast_arealInverse {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 4 R O)
    {a m : ℝ} (ha : a < 0) (hm : 0 < m)
    (hCore : ({0} : Set ℝ) ×ˢ Icc a 0 ⊆ O)
    (hSlope : ∀ t ∈ Icc a 0, 0 < radialSliceDeriv R (0,t))
    (hStart : R (0,a) = 0) (hFinish : R (0,0) = m) :
    ∃ U S : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ IsOpen S ∧ Icc 0 m ⊆ S ∧
      ∃ τ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 4 τ (U ×ˢ S) ∧
        (∀ u ∈ U, ∀ r ∈ S,
          (u,τ (u,r)) ∈ O ∧ R (u,τ (u,r)) = r ∧
          HasDerivAt (fun r => τ (u,r)) (radialSliceDeriv R (u,τ (u,r)))⁻¹ r ∧
          0 < radialSliceDeriv τ (u,r)) ∧
        (∀ᶠ p in 𝓝 ((0,a) : ℝ × ℝ), τ (p.1,R p) = p.2) ∧
        τ (0,0) = a ∧ τ (0,m) = 0 ∧
        ∀ r ∈ Ioc 0 m, τ (0,r) ∈ Ioc a 0 := by
  let slope (q : ℝ × ℝ) := fderiv ℝ R q (0,1)
  have hC : ContinuousOn slope O := fun q hq =>
    (((hR.contDiffAt (hO.mem_nhds hq)).continuousAt_fderiv (by decide)).clm_apply
      continuousAt_const).continuousWithinAt
  let V := O ∩ slope ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hC.isOpen_inter_preimage hO isOpen_Ioi
  have hCoreV : ({0} : Set ℝ) ×ˢ Icc a 0 ⊆ V := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    change u = 0 at hu
    subst u
    have hp := hCore (show ((0,t) : ℝ × ℝ) ∈ _ from ⟨rfl,ht⟩)
    exact ⟨hp, by
      change 0 < fderiv ℝ R (0,t) (0,1)
      rw [← radialSliceDeriv_eq ((hR.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide))]
      exact hSlope t ht⟩
  obtain ⟨U₀,J,hU₀,hJ,hU0,hJ0,hBox⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc : IsCompact (Icc a 0)) hV hCoreV
  have hZero : (0 : ℝ) ∈ U₀ := hU0 rfl
  obtain ⟨l,_,hLa,hBal⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds (hJ0 ⟨le_rfl,ha.le⟩))
  obtain ⟨_,h,hh0,hBah⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds (hJ0 ⟨ha.le,le_rfl⟩))
  let L := (l+a)/2
  let H := h/2
  have hL : L < a := by dsimp [L]; linarith [hLa.1]
  have hH : 0 < H := by dsimp [H]; linarith [hh0.2]
  have hLH : L < H := hL.trans (ha.trans hH)
  have hInside : Icc L H ⊆ J := by
    intro t ht
    by_cases htL : t < a
    · apply hBal
      exact ⟨by dsimp [L] at ht; linarith [ht.1,hLa.1], htL.trans hLa.2⟩
    by_cases htH : t ≤ 0
    · exact hJ0 ⟨le_of_not_gt htL,htH⟩
    · apply hBah
      exact ⟨hh0.1.trans_le (le_of_not_ge htH),by dsimp [H] at ht; linarith [ht.2,hh0.2]⟩
  have hB (u : ℝ) (hu : u ∈ U₀) (t : ℝ) (ht : t ∈ Icc L H) : (u,t) ∈ V :=
    hBox ⟨hu,hInside ht⟩
  have hDer (u : ℝ) (hu : u ∈ U₀) (t : ℝ) (ht : t ∈ Ioo L H) :
      0 < deriv (fun s => R (u,s)) t := by
    have hp := hB u hu t (Ioo_subset_Icc_self ht)
    change 0 < radialSliceDeriv R (u,t)
    rw [radialSliceDeriv_eq ((hR.contDiffAt (hO.mem_nhds hp.1)).differentiableAt (by decide))]
    exact hp.2
  have hMono : StrictMonoOn (fun t => R (0,t)) (Icc L H) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => (hB 0 hZero _ ht).1)
    · intro t ht
      rw [interior_Icc] at ht
      exact hDer 0 hZero t ht
  have hLo : R (0,L) < 0 :=
    (hMono (show L ∈ Icc L H from ⟨le_rfl,hLH.le⟩)
      (show a ∈ Icc L H from ⟨hL.le,(ha.trans hH).le⟩) hL).trans_le hStart.le
  have hHi : m < R (0,H) :=
    hFinish.ge.trans_lt (hMono (show (0 : ℝ) ∈ Icc L H from ⟨(hL.trans ha).le,hH.le⟩)
      (show H ∈ Icc L H from ⟨hLH.le,le_rfl⟩) hH)
  let C := R (0,L) / 2
  let E := (R (0,H)+m)/2
  have hC₀ : C < 0 := div_neg_of_neg_of_pos hLo (by norm_num)
  have hE₀ : m < E := by dsimp [E]; linarith
  let U := (U₀ ∩ (fun u => R (u,L)) ⁻¹' Iio C) ∩ (fun u => R (u,H)) ⁻¹' Ioi E
  have hCL : ContinuousOn (fun u => R (u,L)) U₀ :=
    hR.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => (hB u hu L ⟨le_rfl,hLH.le⟩).1)
  have hCH : ContinuousOn (fun u => R (u,H)) U₀ :=
    hR.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => (hB u hu H ⟨hLH.le,le_rfl⟩).1)
  have hU' : IsOpen (U₀ ∩ (fun u => R (u,L)) ⁻¹' Iio C) :=
    hCL.isOpen_inter_preimage hU₀ isOpen_Iio
  have hU : IsOpen U := (hCH.mono inter_subset_left).isOpen_inter_preimage hU' isOpen_Ioi
  have h0 : (0 : ℝ) ∈ U := ⟨⟨hZero,show R (0,L) < C from by dsimp [C]; linarith⟩,
    show E < R (0,H) from by dsimp [E]; linarith⟩
  obtain ⟨τ,hτ,hInv⟩ := affineRadius_inverse_of_bracket (m := 4) (by decide) hO hR hU hLH
    (fun (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Icc L H) => (hB p.1 hp.1.1.1 p.2 hp.2).1)
    (fun u hu => hDer u hu.1.1)
    (fun u hu => ⟨(show R (u,L) < C from hu.1.2).le,(show E < R (u,H) from hu.2).le⟩)
  have hS : Icc 0 m ⊆ Ioo C E := fun r hr =>
    ⟨hC₀.trans_le hr.1,hr.2.trans_lt hE₀⟩
  have hτ₀ := (hInv 0 h0 0 (hS ⟨le_rfl,hm.le⟩)).2.2.1 a
    ⟨hL,ha.trans hH⟩ hStart
  have hτm := (hInv 0 h0 m (hS ⟨hm.le,le_rfl⟩)).2.2.1 0
    ⟨hL.trans ha,hH⟩ hFinish
  refine ⟨U,Ioo C E,hU,h0,isOpen_Ioo,hS,τ,hτ,?_,?_,hτ₀,hτm,?_⟩
  · intro u hu r hr
    obtain ⟨ht,he,_,hd⟩ := hInv u hu r hr
    refine ⟨(hB u hu.1.1 _ (Ioo_subset_Icc_self ht)).1,he,hd,?_⟩
    change 0 < deriv (fun s => τ (u,s)) r
    rw [hd.deriv]
    exact inv_pos.mpr (hDer u hu.1.1 _ ht)
  · have p₀ : ((0,a) : ℝ × ℝ) ∈ O := hCore ⟨rfl,le_rfl,ha.le⟩
    have hOpen : IsOpen (U ×ˢ Ioo L H) := hU.prod isOpen_Ioo
    have hEnd : (0,a) ∈ U ×ˢ Ioo L H := ⟨h0,hL,ha.trans hH⟩
    have hLim := (hR.contDiffAt (hO.mem_nhds p₀)).continuousAt
    have hRS : Ioo C E ∈ 𝓝 (R (0,a)) :=
      isOpen_Ioo.mem_nhds (by rw [hStart]; exact hS ⟨le_rfl,hm.le⟩)
    filter_upwards [hOpen.mem_nhds hEnd,hLim.preimage_mem_nhds hRS] with p hp hRp
    exact (hInv p.1 hp.1 (R p) hRp).2.2.1 p.2 hp.2 rfl
  · intro r hr
    obtain ⟨ht,he,-⟩ := hInv 0 h0 r (hS ⟨hr.1.le,hr.2⟩)
    refine ⟨lt_of_not_ge (fun h => ?_),le_of_not_gt (fun h => ?_)⟩
    · have hle := hMono.monotoneOn (Ioo_subset_Icc_self ht)
        ⟨hL.le,(ha.trans hH).le⟩ h
      rw [he,hStart] at hle
      exact hr.1.not_ge hle
    · have hlt := hMono (show (0 : ℝ) ∈ Icc L H from ⟨(hL.trans ha).le,hH.le⟩)
        (Ioo_subset_Icc_self ht) h
      change R (0,0) < R (0,τ (0,r)) at hlt
      rw [he,hFinish] at hlt
      exact hr.2.not_gt hlt

private theorem constant_on_of_deriv_zero {f : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hC : Convex ℝ J)
    (hf : ∀ s ∈ J, HasDerivAt f 0 s) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    f s = f t :=
  hC.is_const_of_fderivWithin_eq_zero
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (hJ.uniqueDiffWithinAt hs) |>.trans (by simp)) hs ht

private theorem linear_variation_pos {J : Set ℝ} (hJ : IsOpen J) (hC : Convex ℝ J)
    {w B : ℝ → ℝ} (hB : ContinuousOn B J)
    (hD : ∀ t ∈ J, HasDerivAt w (B t*w t) t)
    {a : ℝ} (ha : a ∈ J) (hw : 0 < w a) {t : ℝ} (ht : t ∈ J) :
    0 < w t := by
  let F (t : ℝ) := ∫ s in a..t, B s
  have hD₀ (s : ℝ) (hs : s ∈ J) :
      HasDerivAt (fun t => w t * Real.exp (-F t)) 0 s := by
    have hF := primitive_deriv hJ hC.ordConnected hB ha hs
    convert (hD s hs).mul hF.neg.exp using 1; ring
  have hEq := constant_on_of_deriv_zero hJ hC hD₀ ht ha
  have hP := mul_pos hw (Real.exp_pos (-F a))
  rw [← hEq] at hP
  rcases (mul_pos_iff.mp hP) with h | h
  · exact h.1
  · exact (h.2.not_gt (Real.exp_pos _)).elim

/-- The transverse variation at fixed ADM date keeps the orientation set at
the axis. Its equation is the scalar variational equation of the ray. -/
theorem facePast_outgoingVariation_pos (A : PilotRadialADM D)
    {P : Set ℝ} (hP : IsOpen P) {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ 4 ρ (P ×ˢ J))
    (hODE : ∀ u ∈ P, ∀ t ∈ J, (t,ρ (u,t)) ∈ A.region ∧
      HasDerivAt (fun s => ρ (u,s)) (facePast_speed A (t,ρ (u,t))) t)
    (hSpeed : ContDiffOn ℝ 4 (facePast_speed A) A.region)
    {T : ℝ → ℝ} (hInit : ∀ u ∈ P, T u ∈ J ∧ ρ (u,T u) = 0)
    {u : ℝ} (hu : u ∈ P) (hT : HasDerivAt T (-(A.lapse (T u,0))⁻¹) u)
    (hStart : 0 < facePast_speed A (T u,0)) {t : ℝ} (ht : t ∈ J) :
    0 < angularSliceDeriv ρ (u,t) := by
  let w (t : ℝ) := angularSliceDeriv ρ (u,t)
  let B (t : ℝ) := radialSliceDeriv (facePast_speed A) (t,ρ (u,t))
  have hw (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (angularSliceDeriv ρ) (u,t) := by
    have hq := hρ.contDiffAt ((hP.prod hJ).mem_nhds (show (u,t) ∈ P ×ˢ J from ⟨hu,ht⟩))
    have hF : ContDiffAt ℝ 1 (fderiv ℝ ρ) (u,t) := hq.fderiv_right (by decide)
    apply (hF.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))).congr_of_eventuallyEq
    filter_upwards [hq.eventually (by decide)] with p hp
    exact angularSliceDeriv_eq (hp.differentiableAt (by decide))
  have hB : ContinuousOn B J := by
    intro t ht
    have hq := hρ.contDiffAt ((hP.prod hJ).mem_nhds (show (u,t) ∈ P ×ˢ J from ⟨hu,ht⟩))
    have hs := hSpeed.contDiffAt (A.open_region.mem_nhds (hODE u hu t ht).1)
    have hd : ContDiffAt ℝ (1 : ℕ) (radialSliceDeriv (facePast_speed A)) (t,ρ (u,t)) :=
      radialSliceDeriv_contDiffAt (hs.of_le (by decide : ((1 + 1 : ℕ) : ℕ∞ω) ≤ 4))
    have hCurve : ContinuousAt (fun s : ℝ => (s,ρ (u,s))) t :=
      continuous_id.continuousAt.prodMk
        (hq.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt)
    exact (hd.continuousAt.comp (f := fun s : ℝ => (s,ρ (u,s))) hCurve).continuousWithinAt
  have hVar (t : ℝ) (ht : t ∈ J) : HasDerivAt w (B t*w t) t := by
    have hq := hρ.contDiffAt ((hP.prod hJ).mem_nhds (show (u,t) ∈ P ×ˢ J from ⟨hu,ht⟩))
    have hs := hSpeed.contDiffAt (A.open_region.mem_nhds (hODE u hu t ht).1)
    have hLine : HasDerivAt (fun v => ρ (v,t)) (w t) u :=
      (((hq.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t)))).congr_deriv
          (angularSliceDeriv_eq (hq.differentiableAt (by decide))).symm
    have hCoeff : HasDerivAt (fun r => facePast_speed A (t,r)) (B t) (ρ (u,t)) :=
      (((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (ρ (u,t))
        ((hasDerivAt_const (ρ (u,t)) t).prodMk (hasDerivAt_id' (ρ (u,t)))))).congr_deriv
          (radialSliceDeriv_eq (hs.differentiableAt (by decide))).symm
    have hEq : (fun v => radialSliceDeriv ρ (v,t)) =ᶠ[𝓝 u]
        (fun v => facePast_speed A (t,ρ (v,t))) :=
      by
        filter_upwards [hP.mem_nhds hu] with v hv
        exact (hODE v hv t ht).2.deriv
    have hComm := radial_angular_comm (hq.of_le (by decide : (2 : ℕ∞ω) ≤ 4))
    have hd : deriv w t = B t*w t := by
      change radialSliceDeriv (angularSliceDeriv ρ) (u,t) = B t*w t
      rw [hComm]
      change deriv (fun v => radialSliceDeriv ρ (v,t)) u = _
      rw [hEq.deriv_eq]
      exact (hCoeff.comp u hLine).deriv
    have hWD : DifferentiableAt ℝ w t :=
      ((hw t ht).comp t ((contDiffAt_const (c := u)).prodMk contDiffAt_id)).differentiableAt one_ne_zero
    exact hWD.hasDerivAt.congr_deriv hd
  have ht₀ := (hInit u hu).1
  have hρ₀ := hρ.contDiffAt ((hP.prod hJ).mem_nhds (show (u,T u) ∈ P ×ˢ J from ⟨hu,ht₀⟩))
  have hρD := (hρ₀.differentiableAt (by decide)).hasFDerivAt
  have hStartD := hρD.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk hT)
  have hZero : HasDerivAt (fun v => ρ (v,T v)) 0 u :=
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hP.mem_nhds hu] with v hv
      exact (hInit v hv).2)
  have he := hStartD.unique hZero
  have heDir : ((1,-(A.lapse (T u,0))⁻¹) : ℝ × ℝ) =
      (1,0) + (-(A.lapse (T u,0))⁻¹) • (0,1) := by simp
  rw [heDir,map_add,map_smul,← angularSliceDeriv_eq (hρ₀.differentiableAt (by decide)),
    ← radialSliceDeriv_eq (hρ₀.differentiableAt (by decide))] at he
  have hρ₀t := (hODE u hu (T u) ht₀).2.deriv
  change radialSliceDeriv ρ (u,T u) = _ at hρ₀t
  rw [hρ₀t,(hInit u hu).2,smul_eq_mul] at he
  have hLapse := A.lapse_pos _ (by simpa only [(hInit u hu).2] using (hODE u hu (T u) ht₀).1)
  have hw₀ : 0 < w (T u) := by
    change 0 < angularSliceDeriv ρ (u,T u)
    linarith only [he, mul_pos (inv_pos.mpr hLapse) hStart]
  exact linear_variation_pos hJ hJc hB hVar ht₀ hw₀ ht

/-- The outgoing coefficient of the mixed areal term, with the transverse
label increasing to the past. -/
def facePast_k (A : PilotRadialADM D) (ρ τ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let q := (τ p,ρ (p.1,τ p))
  A.lapse q * A.ψ q ^ 2 * radialSliceDeriv τ p * angularSliceDeriv ρ (p.1,τ p)

/-- The negative of the double-transverse component. In the areal gauge
this is the candidate coefficient (kV/r). -/
def facePast_negTimeTime (A : PilotRadialADM D) (ρ τ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let q := (τ p,ρ (p.1,τ p))
  let w := angularSliceDeriv ρ (p.1,τ p)
  0 - A.ψ q ^ 4 * w * (2 * A.lightSpeed q * angularSliceDeriv τ p + w)

private theorem radialADMBilinear (ψ α β d : ℝ) {n : Space3} (hn : ‖n‖ = 1)
    (v w : ℝ × ℝ) (Y Z : Space3) :
    metricPair (pilotRadialADM ψ α β n)
      (v.1,v.2 • n + d • (Y - ⟪n, Y⟫_ℝ • n))
      (w.1,w.2 • n + d • (Z - ⟪n, Z⟫_ℝ • n)) =
    -α^2*v.1*w.1 + ψ^4*((v.2+β*v.1)*(w.2+β*w.1)
      + d^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)) := by
  have hh : (ψ ^ 4 • (1 : Mat3)).IsSymm := by
    ext i j
    simp [Matrix.one_apply,eq_comm]
  rw [pilotRadialADM,QG.Scalar.Fields.adm_metricPair _ _ _ hh]
  let P (Y : Space3) := Y - ⟪n, Y⟫_ℝ • n
  have hCoords (v : ℝ × ℝ) (Y : Space3) :
      (fun j : Axis => (v.2 • n + d • P Y) j) + v.1 • (fun j => β*n j) =
      fun j : Axis => ((v.2+β*v.1) • n + d • P Y) j := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  change -α^2*v.1*w.1 + QG.Scalar.Fields.admSpatialPair (ψ ^ 4 • (1 : Mat3))
    ((fun j => (v.2 • n + d • P Y) j) + v.1 • (fun j => β*n j))
    ((fun j => (w.2 • n + d • P Z) j) + w.1 • (fun j => β*n j)) = _
  rw [hCoords,hCoords]
  simp only [QG.Scalar.Fields.admSpatialPair,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul]
  rw [dotProduct,← grazingInner_coords]
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have horth (Y : Space3) : ⟪n, P Y⟫_ℝ = 0 := by
    simp [P,inner_sub_right,real_inner_smul_right,hn]
  have hback (Y : Space3) : ⟪P Y, n⟫_ℝ = 0 := by rw [real_inner_comm,horth]
  have hProj : ⟪P Y, P Z⟫_ℝ = ⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ := by
    simp only [P,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hnn]
    rw [show ⟪Y, n⟫_ℝ = ⟪n, Y⟫_ℝ from real_inner_comm _ _]
    ring
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hnn,horth,hback,hProj]
  ring

/-- Exact original metric pullback. The characteristic cancels the radial
square and the reconstructed sphere radius fixes the angular coefficient. -/
theorem facePast_arealPullback (A : PilotRadialADM D) {ρ τ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hτ : DifferentiableAt ℝ τ p) (hρ : DifferentiableAt ℝ ρ (p.1,τ p))
    (hRay : HasDerivAt (fun t => ρ (p.1,t))
      (facePast_speed A (τ p,ρ (p.1,τ p))) (τ p))
    (hA : (τ p,ρ (p.1,τ p)) ∈ A.region)
    (hRad : 0 < ρ (p.1,τ p))
    (hR : facePast_radius A (τ p,ρ (p.1,τ p)) = p.2)
    {n : Space3} (hn : ‖n‖ = 1) (v w : ℝ × ℝ) (Y Z : Space3) :
    let q (p : ℝ × ℝ) := (τ p,ρ (p.1,τ p))
    let X := polarFrame q p n
    metricPair (D.g (radialMap q p n)) (X v Y) (X w Z) =
      -facePast_negTimeTime A ρ τ p*v.1*w.1 +
        facePast_k A ρ τ p*(v.1*w.2+v.2*w.1) +
        p.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ) := by
  dsimp only
  let q (s : ℝ × ℝ) := (τ s,ρ (s.1,τ s))
  let d := ρ (p.1,τ p)
  let time (v : ℝ × ℝ) := fderiv ℝ τ p v
  let w₀ := angularSliceDeriv ρ (p.1,τ p)
  let a := facePast_speed A (q p)
  have hρ₂ : radialSliceDeriv ρ (p.1,τ p) = a := hRay.deriv
  have hPartial {f : ℝ × ℝ → ℝ} {s : ℝ × ℝ} (hf : DifferentiableAt ℝ f s)
      (v : ℝ × ℝ) :
      fderiv ℝ f s v = angularSliceDeriv f s*v.1 + radialSliceDeriv f s*v.2 := by
    conv_lhs => rw [show v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) by simp]
    rw [map_add,map_smul,map_smul,← angularSliceDeriv_eq hf,← radialSliceDeriv_eq hf]
    simp only [smul_eq_mul,mul_comm]
  have hFrame (v : ℝ × ℝ) (Y : Space3) :
      polarFrame q p n v Y =
        (time v,(w₀*v.1+a*time v) • n + d • (Y - ⟪n, Y⟫_ℝ • n)) := by
    have hIn := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hτ.hasFDerivAt
    have hOut := hρ.hasFDerivAt.comp p hIn
    have hMap := hτ.hasFDerivAt.prodMk (hOut.smul_const n)
    change fderiv ℝ (fun s => radialMap q s n) p v +
      (0,d • (Y - ⟪n, Y⟫_ℝ • n)) = _
    have hMap' : HasFDerivAt (fun s => radialMap q s n) _ p := hMap
    rw [hMap'.fderiv]
    change (time v,fderiv ℝ ρ (p.1,τ p) (v.1,time v) • n) + _ = _
    rw [hPartial hρ,hρ₂]
    simp [w₀]
  have hG := A.metric (τ p) (d • n) (by rwa [norm_radial hn hRad])
    (by rwa [norm_radial hn hRad])
  rw [norm_radial hn hRad,unit_radial hn hRad] at hG
  change metricPair (D.g (τ p,d • n)) (polarFrame q p n v Y) (polarFrame q p n w Z) = _
  rw [hFrame,hFrame,hG,radialADMBilinear _ _ _ d hn
    (time v,w₀*v.1+a*time v) (time w,w₀*w.1+a*time w) Y Z]
  have hRadius : (A.ψ (q p))^2*d = p.2 := hR
  have hCancel : A.ψ (q p)^4*(A.lightSpeed (q p))^2 = (A.lapse (q p))^2 := by
    have hψ : A.ψ (q p) ≠ 0 := (A.ψ_pos _ hA).ne'
    unfold PilotRadialADM.lightSpeed
    field_simp
  have hCross : A.ψ (q p)^4*A.lightSpeed (q p) =
      A.lapse (q p)*A.ψ (q p)^2 := by
    have hψ : A.ψ (q p) ≠ 0 := (A.ψ_pos _ hA).ne'
    unfold PilotRadialADM.lightSpeed
    field_simp
  have hAngular : A.ψ (q p)^4*d^2 = p.2^2 := by rw [← hRadius]; ring
  change -(A.lapse (q p))^2*time v*time w + A.ψ (q p)^4 *
      ((w₀*v.1+a*time v+A.shift (q p)*time v) *
       (w₀*w.1+a*time w+A.shift (q p)*time w) +
        d^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)) = _
  rw [show a = A.lightSpeed (q p) - A.shift (q p) from rfl]
  unfold time
  rw [hPartial hτ v,hPartial hτ w]
  dsimp only [facePast_k,facePast_negTimeTime]
  change _ = -(0 - A.ψ (q p)^4*w₀*
      (2*A.lightSpeed (q p)*angularSliceDeriv τ p+w₀))*v.1*w.1 +
    (A.lapse (q p)*A.ψ (q p)^2*radialSliceDeriv τ p*w₀)*(v.1*w.2+v.2*w.1) +
    p.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)
  linear_combination
    ((angularSliceDeriv τ p*v.1 + radialSliceDeriv τ p*v.2) *
     (angularSliceDeriv τ p*w.1 + radialSliceDeriv τ p*w.2))*hCancel +
    (w₀*radialSliceDeriv τ p*(v.1*w.2+v.2*w.1))*hCross +
    (⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)*hAngular

private theorem outgoing_reaches_between (A : PilotRadialADM D) {a b : ℝ} (hab : a ≤ b)
    {J : Set ℝ} (hJ : IsOpen J) {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ 1 ρ J)
    (hArc : ∀ t ∈ Icc a b, t ∈ J ∧ t ∈ D.slab ∧ 0 < ρ t ∧ (t,ρ t) ∈ A.region ∧
      HasDerivAt ρ (facePast_speed A (t,ρ t)) t)
    {n : Space3} (hn : ‖n‖ = 1) :
    Reaches D.g D.slab (a,ρ a • n) (b,ρ b • n) := by
  apply Relation.ReflTransGen.single
  let date (s : ℝ) := a + (b-a)*Real.smoothTransition s
  let rad (t : ℝ) : Four := (t,ρ t • n)
  let f := rad ∘ date
  have hDM (s : ℝ) : date s ∈ Icc a b := by
    have h := mul_nonneg (sub_nonneg.mpr hab) (Real.smoothTransition.nonneg s)
    have h' := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one s) (sub_nonneg.mpr hab)
    exact ⟨by dsimp [date]; linarith,by dsimp [date]; linarith⟩
  have hDC : ContDiff ℝ 1 date :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hMon : Monotone date := fun _ _ h => add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h) (sub_nonneg.mpr hab)) _
  have hf : ContDiff ℝ 1 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hr : ContDiffAt ℝ 1 rad (date s) := contDiffAt_id.prodMk
      ((hρ.contDiffAt (hJ.mem_nhds (hArc _ (hDM s)).1)).smul contDiffAt_const)
    exact hr.comp s hDC.contDiffAt
  refine ⟨f,by simp [f,rad,date,Real.smoothTransition.zero],
    by simp [f,rad,date,Real.smoothTransition.one],hf,fun s _ => ?_⟩
  obtain ⟨_,hS,hP,hA,hODE⟩ := hArc _ (hDM s)
  let k := deriv date s
  have hk : 0 ≤ k := hMon.deriv_nonneg
  have hK := (hDC.differentiable one_ne_zero s).hasDerivAt
  let p := (date s,ρ (date s))
  have hRadD : HasDerivAt rad (1,facePast_speed A p • n) (date s) :=
    (hasDerivAt_id (date s)).prodMk (hODE.smul_const n)
  have hDer : deriv f s = (k,(k*facePast_speed A p) • n) := by
    rw [(hRadD.scomp s hK).deriv]
    change (k*1,k • (facePast_speed A p • n)) = _
    rw [mul_one,smul_smul]
  have hG := A.metric p.1 (p.2 • n) (by rwa [norm_radial hn hP]) (by rwa [norm_radial hn hP])
  rw [norm_radial hn hP,unit_radial hn hP] at hG
  refine ⟨hS,by rw [hDer]; exact hk,?_⟩
  rw [hDer,show f s = (p.1,p.2 • n) from rfl,hG,radialADM_pair _ _ _ hn]
  change -(A.lapse p)^2*k^2+A.ψ p^4*(k*facePast_speed A p + A.shift p*k)^2 ≤ 0
  rw [show k*facePast_speed A p+A.shift p*k = k*A.lightSpeed p by unfold facePast_speed; ring]
  have hψ : A.ψ p ≠ 0 := (A.ψ_pos _ hA).ne'
  unfold PilotRadialADM.lightSpeed
  field_simp
  ring_nf
  exact le_rfl

private theorem outgoing_transport_to_rim (A : PilotRadialADM D)
    {P J : Set ℝ} (hP : IsOpen P) (hJ : IsOpen J) (hP0 : (0 : ℝ) ∈ P)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ 4 ρ (P ×ˢ J))
    (hODE : ∀ u ∈ P, ∀ t ∈ J, (t,ρ (u,t)) ∈ A.region ∧
      HasDerivAt (fun s => ρ (u,s)) (facePast_speed A (t,ρ (u,t))) t)
    {s : ℝ} (hs : s < 0) (hJDates : Icc s 0 ⊆ J)
    (hDates : Icc s 0 ⊆ D.slab) (hRad : ∀ t ∈ Icc s 0, 0 < ρ (0,t))
    (hEnd : ρ (0,0) = b) (hw : 0 < angularSliceDeriv ρ (0,0))
    {n : Space3} (hn : ‖n‖ = 1)
    {O : Set Four} (hO : O ∈ 𝓝 ((s,ρ (0,s) • n) : Four)) :
    ∀ᶠ p in 𝓝 ((0,b • n) : Four), ∃ q ∈ O, Reaches D.g D.slab q p := by
  let K := J ∩ D.slab
  have hK : IsOpen K := hJ.inter D.regular.1
  let G := (P ×ˢ K) ∩ ρ ⁻¹' Ioi (0 : ℝ)
  have hCont : ContinuousOn ρ (P ×ˢ K) :=
    hρ.continuousOn.mono (fun _ hp => ⟨hp.1,hp.2.1⟩)
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hP.prod hK) isOpen_Ioi
  have hGCore : ({0} : Set ℝ) ×ˢ Icc s 0 ⊆ G := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    change u = 0 at hu
    subst u
    exact ⟨⟨hP0,hJDates ht,hDates ht⟩,hRad t ht⟩
  obtain ⟨U,L,hU,hL,hUU,hLL,hB⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc : IsCompact (Icc s 0)) hG hGCore
  have h0L : (0 : ℝ) ∈ L := hLL ⟨hs.le,le_rfl⟩
  obtain ⟨l,d,⟨hl,hd⟩,hExt⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hL.mem_nhds h0L)
  have hLong : Ioo s d ⊆ {t : ℝ | Icc s t ⊆ L} := by
    intro t ht z hz
    by_cases h : z ≤ 0
    · exact hLL ⟨hz.1,h⟩
    · exact hExt ⟨hl.trans (lt_of_not_ge h),hz.2.trans_lt ht.2⟩
  let swap (p : ℝ × ℝ) := (p.2,p.1)
  let F (p : ℝ × ℝ) := (p.1,ρ (swap p))
  have hs0 : (0 : ℝ) ∈ J := hJDates ⟨hs.le,le_rfl⟩
  have hρ0 := hρ.contDiffAt ((hP.prod hJ).mem_nhds
    (show ((0,0) : ℝ × ℝ) ∈ P ×ˢ J from ⟨hP0,hs0⟩))
  have hR : ContDiffAt ℝ 4 (ρ ∘ swap) (0,0) := hρ0.comp (0,0) (by fun_prop)
  have hF := (contDiffAt_fst (p := ((0,0) : ℝ × ℝ))).prodMk hR
  have hLs : fderiv ℝ (ρ ∘ swap) (0,0) (0,1) ≠ 0 := by
    have hLine := (hρ0.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,0)) (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have hLine' := ((hR.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (0,t)) (0 : ℝ)
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))))
    have hE := hLine'.unique
      (show HasDerivAt (fun t : ℝ => ρ (t,0)) (fderiv ℝ ρ (0,0) (1,0)) 0 from hLine)
    rw [hE,← angularSliceDeriv_eq (hρ0.differentiableAt (by decide))]
    exact hw.ne'
  let E := fiberEquiv (fderiv ℝ (ρ ∘ swap) (0,0)) hLs
  have hFD : HasFDerivAt F (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (0,0) := by
    simp only [E,fiberEquiv,ContinuousLinearEquiv.coe_ofBijective]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      (hR.differentiableAt (by decide)).hasFDerivAt
  let H := hF.toOpenPartialHomeomorph F hFD (by decide)
  have hEndF : F (0,0) = (0,b) := Prod.ext rfl hEnd
  have hTar : (0,b) ∈ H.target := hEndF ▸ hF.image_mem_toOpenPartialHomeomorph_target hFD (by decide)
  have hInv : H.symm (0,b) = (0,0) := hEndF ▸ hF.localInverse_apply_image hFD (by decide)
  let rim : Four := (0,b • n)
  have hb : 0 < b := D.regular.2.2.2.2.1
  let loc (p : Four) := (p.1,‖p.2‖)
  have hLoc : Continuous loc := continuous_fst.prodMk continuous_snd.norm
  have hEqLoc : loc rim = (0,b) := Prod.ext rfl (norm_radial hn hb)
  let start (p : Four) : Four := (s,ρ ((H.symm (loc p)).2,s) • grazingUnitRadius p.2)
  have hLocus : ContinuousAt (fun p => (H.symm (loc p)).2) rim :=
    (((hEqLoc.symm ▸ H.continuousAt_symm hTar) :
      ContinuousAt H.symm (loc rim)).comp hLoc.continuousAt).snd
  have hCorner : (H.symm (loc rim)).2 = 0 := by rw [hEqLoc,hInv]
  have hStart : ContinuousAt start rim := by
    have hCut : ContinuousAt ρ ((H.symm (loc rim)).2,s) := by
      rw [hCorner]
      exact (hρ.contDiffAt ((hP.prod hJ).mem_nhds
        (show ((0,s) : ℝ × ℝ) ∈ P ×ˢ J from ⟨hP0,hJDates ⟨le_rfl,hs.le⟩⟩))).continuousAt
    have hDir : ContinuousAt (fun p : Four => grazingUnitRadius p.2) rim := by
      have hnz : ‖rim.2‖ ≠ 0 := by change ‖b • n‖ ≠ 0; rw [norm_radial hn hb]; exact hb.ne'
      exact (continuousAt_snd.norm.inv₀ hnz).smul continuousAt_snd
    exact continuousAt_const.prodMk
      ((hCut.comp (f := fun p => ((H.symm (loc p)).2,s))
        (hLocus.prodMk continuousAt_const)).smul hDir)
  have hStartVal : start rim = (s,ρ (0,s) • n) := by
    change (s,ρ ((H.symm (loc rim)).2,s) • grazingUnitRadius (b • n)) = _
    rw [hCorner,unit_radial hn hb]
  have hNearStart : ∀ᶠ p in 𝓝 rim, start p ∈ O :=
    hStart.preimage_mem_nhds (hStartVal.symm ▸ hO)
  have hNearU : ∀ᶠ p in 𝓝 rim, (H.symm (loc p)).2 ∈ U :=
    hLocus.preimage_mem_nhds (hCorner.symm ▸ hU.mem_nhds (hUU rfl))
  have hNearJ : ∀ᶠ p in 𝓝 rim, p.1 ∈ Ioo s d :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hs,hd⟩)
  have hNearR : ∀ᶠ p : Four in 𝓝 rim, 0 < ‖p.2‖ :=
    (continuous_norm.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 0 < ‖rim.2‖ from by change 0 < ‖b • n‖; rwa [norm_radial hn hb]))
  have hNearTar : ∀ᶠ p in 𝓝 rim, loc p ∈ H.target :=
    hLoc.continuousAt.preimage_mem_nhds (hEqLoc.symm ▸ H.open_target.mem_nhds hTar)
  filter_upwards [hNearStart,hNearU,hNearJ,hNearR,hNearTar] with p hp hpU hpJ hpR hpT
  let u := (H.symm (loc p)).2
  let n' := grazingUnitRadius p.2
  have hn' : ‖n'‖ = 1 := by simp [n',grazingUnitRadius,norm_smul,hpR.ne']
  have he : F (H.symm (loc p)) = loc p := H.right_inv hpT
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  change (H.symm (loc p)).1 = p.1 at he₁
  change ρ (u,(H.symm (loc p)).1) = ‖p.2‖ at he₂
  rw [he₁] at he₂
  have hEndPos : (p.1,ρ (u,p.1) • n') = p := by
    rw [he₂]
    have hY : ‖p.2‖ • n' = p.2 := by
      rw [show n' = ‖p.2‖⁻¹ • p.2 from rfl,smul_smul,mul_inv_cancel₀ hpR.ne',one_smul]
    exact Prod.ext rfl hY
  have hJoin : (u,s) ∈ G := hB ⟨hpU,hLL ⟨le_rfl,hs.le⟩⟩
  have hu : u ∈ P := hJoin.1.1
  have hSmooth : ContDiffOn ℝ 1 (fun t => ρ (u,t)) J :=
    (hρ.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun _ ht => ⟨hu,ht⟩)).of_le (by decide)
  refine ⟨start p,hp,?_⟩
  change Reaches D.g D.slab (s,ρ (u,s) • n') p
  rw [← hEndPos]
  apply outgoing_reaches_between A hpJ.1.le hJ hSmooth (n := n') ?_ hn'
  intro t ht
  have hGood : (u,t) ∈ G := hB ⟨hpU,hLong hpJ ht⟩
  exact ⟨hGood.1.2.1,hGood.1.2.2,hGood.2,hODE _ hu _ hGood.1.2.1⟩

/-- Transport of nearby ends back to a fixed date puts any interior early cut
in contradiction with the marked rim frontier. The other frontier follows
by inclusion from reachability to the rim. -/
theorem facePast_nullBoundary_of_transport
    {p : Four} {n : Space3} (hn : ‖n‖ = 1)
    (hEarly : Reaches D.g D.slab (D.past,0) p)
    (hRim : Reaches D.g D.slab p (0,b • n))
    (hTransport : ∀ U ∈ 𝓝 p, ∀ᶠ q in 𝓝 ((0,b • n) : Four),
      ∃ p' ∈ U, Reaches D.g D.slab p' q) :
    QG.Canonical.Null.nullBoundary D.g D.slab (D.past,0) p := by
  have hRimSphere : ((0,b • n) : Four) ∈ QG.Canonical.Null.rimSphere b :=
    ⟨rfl,norm_radial hn D.regular.2.2.2.2.1⟩
  have hArrival := (D.upper.arrivals _ hRimSphere).1
  refine ⟨hEarly,?_ ,?_⟩
  · rw [frontier]
    refine ⟨subset_closure hEarly,?_⟩
    intro hp
    have hNear := hTransport _ (mem_interior_iff_mem_nhds.mp hp)
    have hInterior : ((0,b • n) : Four) ∈ interior {q | Reaches D.g D.slab (D.past,0) q} := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hNear] with q hq
      obtain ⟨p',hp',hReach⟩ := hq
      exact Relation.ReflTransGen.trans hp' hReach
    exact hArrival.2.1.2 hInterior
  · rw [frontier]
    refine ⟨subset_closure hEarly,?_⟩
    intro hp
    have hInc : {q | Reaches D.g D.slab q p} ⊆
        {q | Reaches D.g D.slab q (0,b • n)} := fun q hq => Relation.ReflTransGen.trans hq hRim
    exact hArrival.2.2.2 (interior_mono hInc hp)

/-- The outgoing and incoming areal cut labels agree at the literal
marked sphere, by the angular block of the original metric. -/
theorem facePast_markedRimRadius (A : PilotRadialADM D) :
    facePast_radius A (0,b) = D.rim := by
  let n := axis (0 : Axis)
  let Y := axis (1 : Axis)
  have hn : ‖n‖ = 1 := by simp [n,axis]
  have hY : ‖Y‖ = 1 := by simp [Y,axis]
  have hOrth : ⟪n, Y⟫_ℝ = 0 := by
    simp [Y,n,axis,EuclideanSpace.inner_single_right]
  have hYY : ⟪Y, Y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hY,one_pow]
  have hb := D.regular.2.2.2.2.1
  have hr := D.regular.2.2.2.2.2.1
  have hp := D.chart.2.1 (show D.rim ∈ Ioc 0 D.rim from ⟨hr,le_rfl⟩)
  have hq : D.q (0,D.rim) = (0,b) := D.ends.2.2.2
  have hChart := ((D.chart.2.2.2 (0,D.rim) hp).2.2.2.2 n hn).2
    (0 : QuotientPoint) (0 : QuotientPoint) Y Y
  have hX : polarFrame D.q (0,D.rim) n 0 Y = (0,b • Y) := by
    simp [polarFrame,hq,hOrth]
  have hG := A.metric 0 (b • n) (by rw [norm_radial hn hb]; exact A.rim_mem)
    (by rwa [norm_radial hn hb])
  rw [norm_radial hn hb,unit_radial hn hb] at hG
  have hIso := radialADMBilinear (A.ψ (0,b)) (A.lapse (0,b)) (A.shift (0,b)) b hn
    (0,0) (0,0) Y Y
  simp only [hX,radialMap,hq,hOrth,hYY,Prod.fst_zero,Prod.snd_zero,
    mul_zero,add_zero,sub_zero,zero_add,mul_one] at hChart
  change metricPair (D.g (0,b • n)) (0,b • Y) (0,b • Y) = D.rim^2 at hChart
  rw [hG] at hChart
  simp only [zero_smul,hOrth,sub_zero,zero_add,mul_zero,hYY,mul_one,add_zero] at hIso
  have he : (A.ψ (0,b)^2*b)^2 = D.rim^2 := by
    rw [← hChart, hIso]
    ring
  exact (sq_eq_sq₀ (mul_nonneg (sq_nonneg _) hb.le) hr.le).mp he

private theorem diamond_regular_date {t : ℝ} (ht : t ∈ D.slab) :
    ∃ d ∈ Ioc (0 : ℝ) e.small,
      SmoothEnergy (QG.Canonical.restart e [(z,0)] 0) ∧
      xNorm 6 (QG.Canonical.restart e [(z,0)] 0) ≤ d ∧ |t| ≤ e.time/d := by
  have hr := D.regular.2.2.2.2.2.2.2 t ht
  obtain ⟨hy,d,hd,hsize,hsmall,hwindow⟩ := hr ⟨0,by simp⟩
  have htd : |t| ≤ e.time/d := by
    apply (le_div_iff₀ hd).mpr
    simpa using hwindow
  exact ⟨d,⟨hd,by simpa using hsmall⟩,hy,hsize,htd⟩

/-- The field equation itself holds everywhere in the original diamond slab.
Its angular reduction in the outgoing chart is a separate identity. -/
theorem facePast_originalFieldEq {p : Four} (hp : p.1 ∈ D.slab) :
    fieldEq c D.g D.field p = 0 := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date hp
  exact ((e.evolution _ d hy hsize hd).2.2 p.1 ht).2.2.2 p.2

private theorem diamond_metric_continuous {t : ℝ} (ht : t ∈ D.slab)
    (y : Space3) (i j : Index) : ContinuousAt (fun p : Four => D.g p i j) (t,y) := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date ht
  obtain ⟨J,hJ,hc,hSmooth⟩ := (e.regularSlices _ d hy hsize hd).smooth
  have hp : ((t,y) : Four) ∈ J ×ˢ (univ : Set Space3) := ⟨hc (abs_le.mp ht),mem_univ _⟩
  exact ((hSmooth.metric c i j).contDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)).continuousAt

/-- Smoothness of the original metric across the centre forces the radial
shift to vanish there and identifies the central ADM lapse with proper time. -/
theorem facePast_centreADM (A : PilotRadialADM D) {t : ℝ}
    (ht : t ∈ D.slab) (hA : (t,0) ∈ A.region) :
    A.shift (t,0) = 0 ∧ metricPair (D.g (t,0)) (1,0) (1,0) = -(A.lapse (t,0))^2 := by
  let n := axis (0 : Axis)
  have hn : ‖n‖ = 1 := by simp [n,axis]
  have hn' : ‖-n‖ = 1 := by rw [norm_neg,hn]
  let base (r : ℝ) := (t,r)
  have hB : ContinuousAt base 0 := continuous_const.continuousAt.prodMk continuous_id.continuousAt
  have hPr : A.region ∈ 𝓝 (base 0) := A.open_region.mem_nhds hA
  have hNear0 : ∀ᶠ r in 𝓝 (0 : ℝ), (t,r) ∈ A.region := hB.preimage_mem_nhds hPr
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), (t,r) ∈ A.region := hNear0.filter_mono nhdsWithin_le_nhds
  have hPlus : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hTensor {v : Space3} (hv : ‖v‖ = 1) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), D.g (t,r • v) =
        pilotRadialADM (A.ψ (t,r)) (A.lapse (t,r)) (A.shift (t,r)) v := by
    filter_upwards [hNear,hPlus] with r hr hp
    simpa only [norm_radial hv hp,unit_radial hv hp] using
      A.metric t (r • v) (by rwa [norm_radial hv hp]) (by rwa [norm_radial hv hp])
  have hSide (v : Space3) (i j : Index) :
      Tendsto (fun r : ℝ => D.g (t,r • v) i j) (𝓝[>] (0 : ℝ)) (𝓝 (D.g (t,0) i j)) := by
    have hCurve : ContinuousAt (fun r : ℝ => (t,r • v)) 0 :=
      continuous_const.continuousAt.prodMk (continuous_id.continuousAt.smul continuousAt_const)
    have hCont : ContinuousAt (fun r : ℝ => D.g (t,r • v) i j) 0 :=
      (diamond_metric_continuous ht 0 i j).comp_of_eq hCurve (by simp)
    simpa only [zero_smul] using hCont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hΨ := (A.ψ_smooth.contDiffAt hPr).continuousAt.comp hB
  have hN := (A.lapse_smooth.contDiffAt hPr).continuousAt.comp hB
  have hV := (A.shift_smooth.contDiffAt hPr).continuousAt.comp hB
  have hSigns (P N V : ℝ) :
      pilotRadialADM P N V n 0 (0 : Axis).succ = P^4*V ∧
      pilotRadialADM P N V (-n) 0 (0 : Axis).succ = -(P^4*V) := by
    constructor
    · unfold pilotRadialADM assemble
      simp only [Matrix.of_apply,Fin.cases_zero,Fin.cases_succ]
      simp [n,axis,Matrix.one_apply]
    · unfold pilotRadialADM assemble
      simp only [Matrix.of_apply,Fin.cases_zero,Fin.cases_succ]
      simp [n,axis,Matrix.one_apply]
  have hC : ContinuousAt (fun r => A.ψ (t,r)^4*A.shift (t,r)) 0 := (hΨ.pow 4).mul hV
  have hPos := tendsto_nhds_unique_of_eventuallyEq
    (hSide n 0 (0 : Axis).succ) (hC.tendsto.mono_left nhdsWithin_le_nhds)
    (show (fun r : ℝ => D.g (t,r • n) 0 (0 : Axis).succ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r => A.ψ (t,r)^4*A.shift (t,r)) by
      filter_upwards [hTensor hn] with r hr
      rw [hr,(hSigns _ _ _).1])
  have hNeg := tendsto_nhds_unique_of_eventuallyEq
    (hSide (-n) 0 (0 : Axis).succ) (hC.neg.tendsto.mono_left nhdsWithin_le_nhds)
    (show (fun r : ℝ => D.g (t,r • (-n)) 0 (0 : Axis).succ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r => -(A.ψ (t,r)^4*A.shift (t,r))) by
      filter_upwards [hTensor hn'] with r hr
      rw [hr,(hSigns _ _ _).2])
  change D.g (t,0) 0 (0 : Axis).succ = A.ψ (t,0)^4*A.shift (t,0) at hPos
  change D.g (t,0) 0 (0 : Axis).succ = -(A.ψ (t,0)^4*A.shift (t,0)) at hNeg
  have hh := hPos.symm.trans hNeg
  have hProd : A.ψ (t,0)^4*A.shift (t,0) = 0 := by linarith only [hh]
  have hShift := (mul_eq_zero.mp hProd).resolve_left (pow_ne_zero 4 (A.ψ_pos _ hA).ne')
  have hPair (g : Tensor) : metricPair g (1,0) (1,0) = g 0 0 := by
    simp [metricPair,at4,Fin.sum_univ_succ]
  have hTime : ContinuousAt (fun r =>
      -(A.lapse (t,r))^2 + A.ψ (t,r)^4 * (A.shift (t,r))^2) 0 :=
    (hN.pow 2).neg.add ((hΨ.pow 4).mul (hV.pow 2))
  have hTimeEq := tendsto_nhds_unique_of_eventuallyEq (hSide n 0 0)
    (hTime.tendsto.mono_left nhdsWithin_le_nhds)
    (show (fun r : ℝ => D.g (t,r • n) 0 0) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r => -(A.lapse (t,r))^2 + A.ψ (t,r)^4 * (A.shift (t,r))^2) by
      filter_upwards [hTensor hn] with r hr
      rw [hr,← hPair (pilotRadialADM (A.ψ (t,r)) (A.lapse (t,r)) (A.shift (t,r)) n)]
      simpa using radialADM_pair (A.ψ (t,r)) (A.lapse (t,r)) (A.shift (t,r)) hn 1 0)
  change D.g (t,0) 0 0 = -(A.lapse (t,0))^2 + A.ψ (t,0)^4 * (A.shift (t,0))^2 at hTimeEq
  exact ⟨hShift,by rw [hPair,hTimeEq,hShift]; ring⟩

/-- The radial data needed along the original zero-label outgoing arc. The
signed ADM representative must cover the actual tip as well as the rim. -/
structure FacePastADMReference (D : QG.Canonical.Null.Diamond e b z) where
  adm : PilotRadialADM D
  psi_smooth : ContDiffOn ℝ 4 adm.ψ adm.region
  lapse_smooth : ContDiffOn ℝ 4 adm.lapse adm.region
  shift_smooth : ContDiffOn ℝ 4 adm.shift adm.region
  ray : ℝ → ℝ
  ray_continuous : Continuous ray
  ray_tip : ray D.past = 0
  ray_rim : ray 0 = b
  ray_region : ∀ t ∈ Icc D.past 0, (t,ray t) ∈ adm.region
  ray_deriv : ∀ t, (t,ray t) ∈ adm.region →
    HasDerivAt ray (facePast_speed adm (t,ray t)) t
  areal_increase : ∀ t ∈ Ioc D.past 0,
    0 < deriv (fun s => facePast_radius adm (s,ray s)) t

/-- The outgoing chart constructed in the original ADM coordinates, with its
unreduced double-transverse coefficient. -/
structure FacePastArealADMChart (D : QG.Canonical.Null.Diamond e b z) where
  rim : ℝ
  rim_pos : 0 < rim
  rim_eq : rim = D.rim
  q : QuotientPoint → QuotientPoint
  strip : Set ℝ
  strip_open : IsOpen strip
  radial_subset : Icc 0 rim ⊆ strip
  q_smooth : ∀ r ∈ strip, ContDiffAt ℝ 4 q (0,r)
  k : ℝ → ℝ
  negTimeTime : ℝ → ℝ
  k_smooth : ContDiffOn ℝ 3 k strip
  negTimeTime_smooth : ContDiffOn ℝ 3 negTimeTime strip
  k_pos : ∀ r ∈ strip, 0 < k r
  k_tip : k 0 = 1
  ends : q (0,0) = (D.past,0) ∧ q (0,rim) = (0,b)
  oriented : ∀ r ∈ Ioc 0 rim, 0 < (q (0,r)).2 ∧ 0 < deriv (fun s => (q (0,s)).1) r
  proper_time : ∀ᶠ u in 𝓝 (0 : ℝ),
    (q (u,0)).2 = 0 ∧
    let v := deriv (fun s => ((q (s,0)).1,(0 : Space3))) u
    v.1 < 0 ∧ metricPair (D.g ((q (u,0)).1,0)) v v = -1
  face : ∀ r ∈ Ioc 0 rim, ∀ n : Space3, ‖n‖ = 1 →
    QG.Canonical.Null.nullBoundary D.g D.slab (D.past,0) (radialMap q (0,r) n)
  pullback : ∀ r ∈ Ioc 0 rim, ∀ n : Space3, ‖n‖ = 1 →
    let X := polarFrame q (0,r) n
    ∀ v w Y Z, metricPair (D.g (radialMap q (0,r) n)) (X v Y) (X w Z) =
      -negTimeTime r*v.1*w.1 + k r*(v.1*w.2+v.2*w.1) +
        r^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)

  ambient : ∃ K E : (ℝ × ℝ) → ℝ,
    k = (fun r => K (0,r)) ∧ negTimeTime = (fun r => E (0,r)) ∧
    ∀ r ∈ Ioo 0 rim, (q (0,r)).1 ∈ D.slab ∧
      ContDiffAt ℝ 3 K (0,r) ∧ ContDiffAt ℝ 3 E (0,r) ∧
      ∀ᶠ p in 𝓝 ((0,r) : ℝ × ℝ), ∀ n : Space3, ‖n‖ = 1 →
        let X := polarFrame q p n
        ∀ v w Y Z, metricPair (D.g (radialMap q p n)) (X v Y) (X w Z) =
          -E p*v.1*w.1 + K p*(v.1*w.2+v.2*w.1) +
            p.2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)

private theorem angular_smooth {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρ : ContDiffAt ℝ 4 ρ p) : ContDiffAt ℝ 3 (angularSliceDeriv ρ) p := by
  have hd : ContDiffAt ℝ 3 (fderiv ℝ ρ) p := hρ.fderiv_right (by decide)
  apply (hd.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [hρ.eventually (by decide)] with z hz
  exact angularSliceDeriv_eq (hz.differentiableAt (by decide))

/-- Construct the signed outgoing areal chart from the compact reference
in the original metric. It inherits the literal marked cut. -/
theorem facePast_arealADMChart_exists_with_hit (F : FacePastADMReference D) :
    ∃ G : FacePastArealADMChart D, ∀ r ∈ Ioc 0 G.rim,
      let q := G.q (0,r)
      q.1 ∈ Ioc D.past 0 ∧ q.2 = F.ray q.1 ∧ facePast_radius F.adm q = r := by
  let A := F.adm
  have hTip : (D.past,0) ∈ A.region := F.ray_tip ▸ F.ray_region D.past
    ⟨le_rfl,D.regular.2.2.1.le⟩
  have hPastSlab : D.past ∈ D.slab := D.regular.2.1 ⟨le_rfl,
    D.regular.2.2.1.le.trans D.regular.2.2.2.1.le⟩
  have hTipShift := (facePast_centreADM A hPastSlab hTip).1
  have hAψ : ContDiffOn ℝ 4 A.ψ A.region := F.psi_smooth
  have hSpeed : ContDiffOn ℝ 4 (facePast_speed A) A.region :=
    ((F.lapse_smooth.div (F.psi_smooth.pow 2) (fun p hp => pow_ne_zero 2 (A.ψ_pos p hp).ne')).sub
      F.shift_smooth)
  have hStartSpeed : 0 < facePast_speed A (D.past,0) := by
    change 0 < A.lapse (D.past,0) / (A.ψ (D.past,0))^2 - A.shift (D.past,0)
    rw [hTipShift,sub_zero]
    exact div_pos (A.lapse_pos _ hTip) (sq_pos_of_pos (A.ψ_pos _ hTip))
  obtain ⟨W,hW,hW0,T,hT,hT0,hClock⟩ := facePast_properTime A hTip F.lapse_smooth
  obtain ⟨P,hP,hP0,hPW,δ,hδ,ρ,hρ,hInit,hODE,hAgree⟩ :=
    facePast_outgoingFamily A hSpeed hW hW0 hT hT0 F.ray_continuous F.ray_tip
      F.ray_region F.ray_deriv
  let J := Ioo (D.past-δ) δ
  have hJ : IsOpen J := isOpen_Ioo
  have hJc : Icc D.past 0 ⊆ J := fun t ht =>
    ⟨(sub_lt_self _ hδ).trans_le ht.1,ht.2.trans_lt hδ⟩
  have hZ : (0 : ℝ) ∈ J := hJc ⟨D.regular.2.2.1.le,le_rfl⟩
  have hA₀ : D.past ∈ J := hJc ⟨le_rfl,D.regular.2.2.1.le⟩
  let R (p : ℝ × ℝ) := facePast_radius A (p.2,ρ p)
  let m := facePast_radius A (0,b)
  have hm : 0 < m := mul_pos (sq_pos_of_pos (A.ψ_pos _ A.rim_mem)) D.regular.2.2.2.2.1
  have hRR : ContDiffOn ℝ 4 R (P ×ˢ J) :=
    ((hAψ.comp (contDiff_snd.contDiffOn.prodMk hρ) (fun p hp =>
      (hODE p.1 hp.1 p.2 hp.2).1)).pow 2).mul hρ
  have hρt := (hODE 0 hP0 D.past hA₀).2
  rw [hAgree _ hA₀,F.ray_tip] at hρt
  have hαEq : A.ψ (D.past,0)^2 * facePast_speed A (D.past,0) = A.lapse (D.past,0) := by
    change A.ψ (D.past,0)^2*(A.lapse (D.past,0)/A.ψ (D.past,0)^2-A.shift (D.past,0)) = _
    rw [hTipShift,sub_zero]
    field_simp [(A.ψ_pos _ hTip).ne']
  have hRLine : HasDerivAt (fun s => R (0,s)) (A.lapse (D.past,0)) D.past := by
    have hD := (hAψ.contDiffAt (A.open_region.mem_nhds hTip)).differentiableAt (by decide)
    have hp := hD.hasFDerivAt.comp_hasDerivAt_of_eq D.past ((hasDerivAt_id' _).prodMk hρt)
      (show (D.past,(0 : ℝ)) = (D.past,ρ (0,D.past)) from by rw [hAgree _ hA₀,F.ray_tip])
    have hp' : HasDerivAt (fun s => A.ψ (s,ρ (0,s))) _ D.past := hp
    have hm := (hp'.pow 2).mul hρt
    change HasDerivAt (fun s => R (0,s)) _ D.past at hm
    simpa only [Pi.pow_apply,hAgree _ hA₀,F.ray_tip,mul_zero,zero_add,hαEq] using hm
  have hSlope (t : ℝ) (ht : t ∈ Icc D.past 0) : 0 < radialSliceDeriv R (0,t) := by
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      change 0 < deriv (fun s => R (0,s)) D.past
      rw [hRLine.deriv]
      exact A.lapse_pos _ hTip
    have hEq : (fun s => R (0,s)) =ᶠ[𝓝 t] fun s => facePast_radius A (s,F.ray s) := by
      filter_upwards [hJ.mem_nhds (hJc ht)] with s hs
      change facePast_radius A (s,ρ (0,s)) = _
      rw [hAgree s hs]
    change 0 < deriv (fun s => R (0,s)) t
    rw [hEq.deriv_eq]
    exact F.areal_increase t ⟨hp,ht.2⟩
  have hR0 : R (0,D.past) = 0 := by simp [R,facePast_radius,hAgree _ hA₀,F.ray_tip]
  have hRm : R (0,0) = m := by simp [R,m,hAgree _ hZ,F.ray_rim]
  obtain ⟨U,S,hU,hU0,hS,hSS,τ,hτ,hInv,hLeft,hτ0,hτm,hDates⟩ :=
    facePast_arealInverse (hP.prod hJ) hRR D.regular.2.2.1 hm
      (fun (p : ℝ × ℝ) hp => ⟨(show p.1 = 0 from mem_singleton_iff.mp hp.1).symm ▸ hP0,hJc hp.2⟩)
      hSlope hR0 hRm
  let arg (p : ℝ × ℝ) := (p.1,τ p)
  let q (p : ℝ × ℝ) := (τ p,ρ (arg p))
  have hIn (p : ℝ × ℝ) (hp : p ∈ U ×ˢ S) : arg p ∈ P ×ˢ J := (hInv p.1 hp.1 p.2 hp.2).1
  have hPq (p : ℝ × ℝ) (hp : p ∈ U ×ˢ S) : q p ∈ A.region :=
    (hODE p.1 (hIn p hp).1 (τ p) (hIn p hp).2).1
  have hArg : ContDiffOn ℝ 4 arg (U ×ˢ S) := contDiff_fst.contDiffOn.prodMk hτ
  have hq : ContDiffOn ℝ 4 q (U ×ˢ S) := hτ.prodMk (hρ.comp hArg hIn)
  have hAt (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ 4 q (0,r) :=
    hq.contDiffAt ((hU.prod hS).mem_nhds (show ((0,r) : ℝ × ℝ) ∈ U ×ˢ S from ⟨hU0,hr⟩))
  let K (r : ℝ) := facePast_k A ρ τ (0,r)
  let E (r : ℝ) := facePast_negTimeTime A ρ τ (0,r)
  have hKandEAt (p : ℝ × ℝ) (hp : p ∈ U ×ˢ S) :
      ContDiffAt ℝ 3 (facePast_k A ρ τ) p ∧ ContDiffAt ℝ 3 (facePast_negTimeTime A ρ τ) p := by
    have hN := (hU.prod hS).mem_nhds hp
    have hτat := hτ.contDiffAt hN
    have hρat := hρ.contDiffAt ((hP.prod hJ).mem_nhds (hIn _ hp))
    have hτr := radialSliceDeriv_contDiffAt (m := 3) hτat
    have hτu := angular_smooth hτat
    have hρu := (angular_smooth hρat).comp p ((hArg.contDiffAt hN).of_le (by decide))
    have hBase := (hq.contDiffAt hN).of_le (by decide : (3 : ℕ∞ω) ≤ 4)
    have hA := A.open_region.mem_nhds (hPq _ hp)
    have hα := ((F.lapse_smooth.contDiffAt hA).of_le (by decide : (3 : ℕ∞ω) ≤ 4)).comp p hBase
    have hψ := ((hAψ.contDiffAt hA).of_le (by decide : (3 : ℕ∞ω) ≤ 4)).comp p hBase
    have hSpeed₀ := hα.div (hψ.pow 2) (pow_ne_zero 2 (A.ψ_pos _ (hPq _ hp)).ne')
    exact ⟨((hα.mul (hψ.pow 2)).mul hτr).mul hρu,
      contDiffAt_const.sub (((hψ.pow 4).mul hρu).mul
        (((contDiffAt_const.mul hSpeed₀).mul hτu).add hρu))⟩
  have hKandE (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ 3 K r ∧ ContDiffAt ℝ 3 E r := by
    have hLine : ContDiffAt ℝ 3 (fun s : ℝ => ((0 : ℝ),s)) r :=
      contDiffAt_const.prodMk contDiffAt_id
    obtain ⟨hK,hE⟩ := hKandEAt (0,r) ⟨hU0,hr⟩
    exact ⟨hK.comp r hLine,hE.comp r hLine⟩
  have hKpos (r : ℝ) (hr : r ∈ S) : 0 < K r := by
    obtain ⟨hp,_,_,hs⟩ := hInv 0 hU0 r hr
    have hVar := facePast_outgoingVariation_pos A hP hJ (convex_Ioo _ _)
      hρ hODE hSpeed hInit hP0 (hClock 0 hW0).2.2 (hT0.symm ▸ hStartSpeed) hp.2
    exact mul_pos (mul_pos (mul_pos (A.lapse_pos _ (hPq _ ⟨hU0,hr⟩))
      (sq_pos_of_pos (A.ψ_pos _ (hPq _ ⟨hU0,hr⟩)))) hs) hVar
  have hEnds : q (0,0) = (D.past,0) ∧ q (0,m) = (0,b) := by
    exact ⟨Prod.ext hτ0 (by simp [q,arg,hτ0,hAgree _ hA₀,F.ray_tip]),
      Prod.ext hτm (by simp [q,arg,hτm,hAgree _ hZ,F.ray_rim])⟩
  have hTipNorm : K 0 = 1 := by
    have h0S : (0 : ℝ) ∈ S := hSS ⟨le_rfl,hm.le⟩
    have hτD := (hInv 0 hU0 0 h0S).2.2.1
    rw [hτ0] at hτD
    have hα : A.lapse (D.past,0) ≠ 0 := (A.lapse_pos _ hTip).ne'
    have hτr : radialSliceDeriv τ (0,0) = (A.lapse (D.past,0))⁻¹ := by
      have hRLine' : radialSliceDeriv R (0,D.past) = A.lapse (D.past,0) := hRLine.deriv
      rw [hRLine'] at hτD
      exact hτD.deriv
    have hClockD := (hClock 0 hW0).2.2
    rw [hT0] at hClockD
    have hρat := hρ.contDiffAt ((hP.prod hJ).mem_nhds
      (show ((0,D.past) : ℝ × ℝ) ∈ P ×ˢ J from ⟨hP0,hA₀⟩))
    have hInitD := (hρat.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id' _).prodMk hClockD) (show ((0,D.past) : ℝ × ℝ) = (0,T 0) by rw [hT0])
    have hZero : HasDerivAt (fun u => ρ (u,T u)) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hP.mem_nhds hP0] with u hu; exact (hInit u hu).2)
    have hw := hInitD.unique hZero
    have hSplit : ((1,-(A.lapse (D.past,0))⁻¹) : ℝ × ℝ) =
        (1,0) + (-(A.lapse (D.past,0))⁻¹) • (0,1) := by simp
    rw [hSplit,map_add,map_smul,← angularSliceDeriv_eq (hρat.differentiableAt (by decide)),
      ← radialSliceDeriv_eq (hρat.differentiableAt (by decide)),smul_eq_mul] at hw
    have hρtd : radialSliceDeriv ρ (0,D.past) = facePast_speed A (D.past,0) := hρt.deriv
    rw [hρtd] at hw
    have hw' : angularSliceDeriv ρ (0,D.past) =
        (A.lapse (D.past,0))⁻¹*facePast_speed A (D.past,0) := by linarith
    simp only [K,facePast_k,hτ0,hAgree _ hA₀,F.ray_tip,hτr,hw']
    calc
      _ = (A.lapse (D.past,0))⁻¹ *
            (A.ψ (D.past,0)^2*facePast_speed A (D.past,0)) := by field_simp
      _ = 1 := by rw [hαEq,inv_mul_cancel₀ hα]
  have hVertexEq : (fun u => τ (u,0)) =ᶠ[𝓝 (0 : ℝ)] T := by
    have hCurve : ContinuousAt (fun u => (u,T u)) 0 :=
      continuous_id.continuousAt.prodMk ((hT.contDiffAt (hW.mem_nhds hW0)).continuousAt)
    have hLim : Tendsto (fun u => (u,T u)) (𝓝 0) (𝓝 (0,D.past)) := hT0 ▸ hCurve
    have hh : ∀ᶠ u in 𝓝 (0 : ℝ), τ (u,R (u,T u)) = T u :=
      hLim.eventually hLeft
    filter_upwards [hP.mem_nhds hP0,hh] with u hu he
    change τ (u,R (u,T u)) = T u at he
    simpa only [R,facePast_radius,(hInit u hu).2,mul_zero] using he
  have hPhysical (r : ℝ) (hr : r ∈ Ioc 0 m) : 0 < (q (0,r)).2 := by
    have he := (hInv 0 hU0 r (hSS ⟨hr.1.le,hr.2⟩)).2.1
    change A.ψ (q (0,r))^2 * (q (0,r)).2 = r at he
    exact pos_of_mul_pos_right (he ▸ hr.1) (sq_nonneg _)
  refine ⟨⟨m,hm,facePast_markedRimRadius A,q,S,hS,hSS,hAt,K,E,
    fun r hr => (hKandE r hr).1.contDiffWithinAt,
    fun r hr => (hKandE r hr).2.contDiffWithinAt,
    hKpos,hTipNorm,hEnds,?_,?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    exact ⟨hPhysical r hr,(hInv 0 hU0 r (hSS ⟨hr.1.le,hr.2⟩)).2.2.2⟩
  · have hTSlab : ∀ᶠ u in 𝓝 (0 : ℝ), T u ∈ D.slab :=
      (hT.contDiffAt (hW.mem_nhds hW0)).continuousAt.preimage_mem_nhds
        (hT0.symm ▸ D.regular.1.mem_nhds hPastSlab)
    filter_upwards [hP.mem_nhds hP0,hVertexEq,hVertexEq.eventuallyEq_nhds,hTSlab]
      with u hu he hnear hDSlab
    have hD := (hClock u (hPW hu)).2.2
    have hPair : HasDerivAt (fun s => ((q (s,0)).1,(0 : Space3)))
        (-(A.lapse (T u,0))⁻¹,0) u :=
      (hD.congr_of_eventuallyEq hnear).prodMk (hasDerivAt_const u (0 : Space3))
    have hα := A.lapse_pos _ (hClock u (hPW hu)).1
    refine ⟨by simpa [q,arg,he] using (hInit u hu).2,?_⟩
    rw [hPair.deriv]
    change -(A.lapse (T u,0))⁻¹ < 0 ∧
      metricPair (D.g (τ (u,0),0)) (-(A.lapse (T u,0))⁻¹,0)
        (-(A.lapse (T u,0))⁻¹,0) = -1
    refine ⟨neg_lt_zero.mpr (inv_pos.mpr hα),?_⟩
    rw [he]
    have hScale (s : ℝ) :
        metricPair (D.g (T u,0)) (s,0) (s,0) =
          s^2 * metricPair (D.g (T u,0)) (1,0) (1,0) := by
      have hAt4 (i : Index) : at4 ((s,0) : Four) i = s*at4 ((1,0) : Four) i := by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [at4]
      simp only [metricPair,hAt4,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [hScale,(facePast_centreADM A hDSlab (hClock u (hPW hu)).1).2]
    change (-(A.lapse (T u,0))⁻¹)^2 * (-(A.lapse (T u,0))^2) = -1
    field_simp
  · intro r hr n hn
    let s := τ (0,r)
    have ht : s ∈ Ioc D.past 0 := hDates r hr
    have hb : 0 < b := D.regular.2.2.2.2.1
    have hRimSphere : ((0,b • n) : Four) ∈ QG.Canonical.Null.rimSphere b :=
      ⟨rfl,norm_radial hn hb⟩
    have hEnd : ρ (0,0) = b := (hAgree 0 hZ).trans F.ray_rim
    rcases ht.2.eq_or_lt with he | hs
    · have hP : radialMap q (0,r) n = (0,b • n) := by
        change (s,ρ (0,s) • n) = _
        rw [he,hEnd]
      rw [hP]
      exact (D.upper.arrivals _ hRimSphere).1
    have hLine : ContDiffOn ℝ 1 (fun t => ρ (0,t)) J :=
      (hρ.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
        (fun t ht => ⟨hP0,ht⟩)).of_le (by decide)
    have hMono : StrictMonoOn (fun s => R (0,s)) (Icc D.past 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact hRR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨hP0,hJc ht⟩)
      · intro t ht
        rw [interior_Icc] at ht
        exact hSlope _ (Ioo_subset_Icc_self ht)
    have hRad (t : ℝ) (ht : t ∈ Ioc D.past 0) : 0 < ρ (0,t) := by
      have hPos := hMono (show D.past ∈ Icc D.past 0 from ⟨le_rfl,D.regular.2.2.1.le⟩)
        (Ioc_subset_Icc_self ht) ht.1
      change R (0,D.past) < R (0,t) at hPos
      rw [hR0] at hPos
      exact pos_of_mul_pos_right hPos (sq_nonneg _)
    have hRay (t : ℝ) (ht : t ∈ Ioc D.past 0) :
        0 < ρ (0,t) ∧ (t,ρ (0,t)) ∈ A.region ∧
        HasDerivAt (fun s => ρ (0,s)) (facePast_speed A (t,ρ (0,t))) t :=
      ⟨hRad t ht,hODE 0 hP0 t (hJc (Ioc_subset_Icc_self ht))⟩
    have hEarly := pilotBondi_pastReaches_of_radialCharacteristic A (fun t => ρ (0,t)) hJ hJc hLine
      (by rw [hAgree _ hA₀,F.ray_tip]) hRay (Ioc_subset_Icc_self ht) hn
    have hShort (t : ℝ) (ht' : t ∈ Icc s 0) : t ∈ Ioc D.past 0 :=
      ⟨ht.1.trans_le ht'.1,ht'.2⟩
    have hSlab (t : ℝ) (ht' : t ∈ Icc s 0) : t ∈ D.slab :=
      D.regular.2.1 ⟨(hShort t ht').1.le,ht'.2.trans D.regular.2.2.2.1.le⟩
    have hDates' : Icc s 0 ⊆ J := fun t ht' => hJc (Ioc_subset_Icc_self (hShort t ht'))
    have toRim := outgoing_reaches_between A hs.le hJ hLine
      (fun t ht' => ⟨hDates' ht',hSlab t ht',hRay t (hShort t ht')⟩) hn
    rw [hEnd] at toRim
    have hWPos : 0 < angularSliceDeriv ρ (0,0) :=
      facePast_outgoingVariation_pos A hP hJ (convex_Ioo _ _)
        hρ hODE hSpeed hInit hP0 (hClock 0 hW0).2.2 (hT0.symm ▸ hStartSpeed) hZ
    exact facePast_nullBoundary_of_transport hn hEarly toRim
      (fun V hV => outgoing_transport_to_rim A hP hJ hP0 hρ hODE hs hDates' hSlab
        (fun t ht' => hRad t (hShort t ht')) hEnd hWPos hn hV)
  · intro r hr n hn
    dsimp only
    intro v w Y Z
    have hp : ((0,r) : ℝ × ℝ) ∈ U ×ˢ S := ⟨hU0,hSS ⟨hr.1.le,hr.2⟩⟩
    have hh := hIn _ hp
    exact facePast_arealPullback A
      ((hτ.contDiffAt ((hU.prod hS).mem_nhds hp)).differentiableAt (by decide))
      ((hρ.contDiffAt ((hP.prod hJ).mem_nhds hh)).differentiableAt (by decide))
      (hODE 0 hh.1 _ hh.2).2 (hPq _ hp) (hPhysical r hr)
      (hInv 0 hU0 _ hp.2).2.1 hn v w Y Z
  · refine ⟨facePast_k A ρ τ,facePast_negTimeTime A ρ τ,rfl,rfl,?_⟩
    intro r hr
    have hr' : r ∈ Ioc 0 m := ⟨hr.1,hr.2.le⟩
    have hp : ((0,r) : ℝ × ℝ) ∈ U ×ˢ S := ⟨hU0,hSS ⟨hr.1.le,hr.2.le⟩⟩
    have hN := (hU.prod hS).mem_nhds hp
    have ht := hDates r hr'
    have hSlab : (q (0,r)).1 ∈ D.slab :=
      D.regular.2.1 ⟨ht.1.le,ht.2.trans D.regular.2.2.2.1.le⟩
    obtain ⟨hK,hE⟩ := hKandEAt (0,r) hp
    refine ⟨hSlab,hK,hE,?_⟩
    have hPositive : ∀ᶠ p in 𝓝 ((0,r) : ℝ × ℝ), 0 < p.2 :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr.1)
    filter_upwards [hN,hPositive] with p hp hPos
    intro n hn
    dsimp only
    intro v w Y Z
    have hh := hIn _ hp
    have hA := hPq _ hp
    have hRadius := (hInv p.1 hp.1 p.2 hp.2).2.1
    change A.ψ (q p)^2 * (q p).2 = p.2 at hRadius
    have hPhysical := pos_of_mul_pos_right (hRadius ▸ hPos) (sq_nonneg (A.ψ (q p)))
    exact facePast_arealPullback A
      ((hτ.contDiffAt ((hU.prod hS).mem_nhds hp)).differentiableAt (by decide))
      ((hρ.contDiffAt ((hP.prod hJ).mem_nhds hh)).differentiableAt (by decide))
      (hODE p.1 hh.1 _ hh.2).2 hA hPhysical hRadius hn v w Y Z

  · intro r hr
    change r ∈ Ioc 0 m at hr
    have ht := hDates r hr
    exact ⟨ht,hAgree _ (hJc (Ioc_subset_Icc_self ht)),
      (hInv 0 hU0 r (hSS ⟨hr.1.le,hr.2⟩)).2.1⟩

/-- Construct the outgoing areal chart with its literal marked cut. -/
theorem facePast_arealADMChart_exists (F : FacePastADMReference D) :
    Nonempty (FacePastArealADMChart D) := by
  obtain ⟨G,_⟩ := facePast_arealADMChart_exists_with_hit F
  exact ⟨G⟩

/-- The frozen past signed-chart consumer after the radial Einstein identity
is identified on the constructed chart. -/
def FacePastArealADMChart.toCanonical (G : FacePastArealADMChart D)
    (hEinstein : ∀ r ∈ Ioo 0 G.rim, HasDerivAt (fun s => s * (G.negTimeTime s / G.k s)) (G.k r) r) :
    FaceCanonicalPastArealChart D where
  rim := G.rim
  rim_pos := G.rim_pos
  q := G.q
  k := G.k
  V := fun r => r * (G.negTimeTime r / G.k r)
  strip := G.strip
  strip_open := G.strip_open
  radial_subset := G.radial_subset
  k_smooth := G.k_smooth
  k_nonzero := fun r hr => (G.k_pos r hr).ne'
  q_smooth := fun r hr => (G.q_smooth r (G.radial_subset ⟨hr.1.le,hr.2⟩)).of_le (by decide)
  ends := G.ends
  oriented := G.oriented
  arealCoefficient := by
    intro r hr
    have hSub : Icc 0 r ⊆ G.strip := fun s hs => G.radial_subset ⟨hs.1,hs.2.trans hr.2⟩
    exact faceSignedArealAverage_eq hr.1 (by simp)
      (continuousOn_id.mul ((G.negTimeTime_smooth.continuousOn.mono hSub).div
        (G.k_smooth.continuousOn.mono hSub) (fun s hs => (G.k_pos s (hSub hs)).ne')))
      (G.k_smooth.continuousOn.mono hSub)
      (fun s hs => hEinstein s ⟨hs.1,hs.2.trans_le hr.2⟩)
  face := G.face
  pullback := by
    intro r hr n hn
    dsimp only
    intro v w Y Z
    rw [G.pullback r hr n hn v w Y Z]
    have hk := (G.k_pos r (G.radial_subset ⟨hr.1.le,hr.2⟩)).ne'
    field_simp [hr.1.ne',hk]
    ring

end QG.Scalar.Laboratory
