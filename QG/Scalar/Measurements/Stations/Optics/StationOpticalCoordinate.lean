import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice
import QG.Scalar.Measurements.Stations.Optics.StationOpticalAffine
import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlope

/-! Affine coordinates on the incoming ray of a fixed optical slice. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

/-- The physical areal radius on the incoming side increases on a
neighborhood of the entire segment, including both endpoints. -/
theorem StationOpticalSlice.incomingRadius {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {b : ℝ} (P : SeedDiamondRawInputs e z τ b) (hb : b < ε) :
    let R := fun s : ℝ => singletonPsi e z (F (b-s,s))^2 * (F (b-s,s)).2
    ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ Icc 0 b ⊆ I ∧
      ContDiffOn ℝ ∞ R I ∧ (∀ s ∈ I, 0 < deriv R s) ∧ R 0 = 0 ∧ R b = P.rim := by
  let r := fun p => singletonPsi e z (F p)^2*(F p).2
  let I := Ioo (b-ε) (b+ε) ∩ Ioo (-ε) ε
  let ray (s : ℝ) : QuotientPoint := (b-s,s)
  let R (s : ℝ) := r (ray s)
  have hI : IsOpen I := isOpen_Ioo.inter isOpen_Ioo
  have hConvex : Convex ℝ I := (convex_Ioo _ _).inter (convex_Ioo _ _)
  have hSub : Icc 0 b ⊆ I := by
    intro s hs
    exact ⟨⟨by linarith [hs.1],by linarith [hs.2,A.width]⟩,
      ⟨by linarith [hs.1,A.width],hs.2.trans_lt hb⟩⟩
  have hInto : MapsTo ray I (stationOpticalSquare ε) := by
    intro s hs
    exact ⟨⟨by linarith [hs.1.2],by linarith [hs.1.1]⟩,hs.2⟩
  obtain ⟨hψ,_,_⟩ := seedRaw_regularFields hχ hz P.regular
  have hr : ContDiffOn ℝ ∞ r (stationOpticalSquare ε) :=
    ((hψ.comp A.smooth (fun p hp => ⟨A.date _ (A.image p hp),mem_univ _⟩)).pow 2).mul A.smooth.snd
  have hRay : ContDiff ℝ ∞ ray := (contDiff_const.sub contDiff_id).prodMk contDiff_id
  have hR : ContDiffOn ℝ ∞ R I := hr.comp hRay.contDiffOn hInto
  have hDeriv (s : ℝ) (hs : s ∈ I) : 0 < deriv R s := by
    let p := ray s
    have hp : p ∈ stationOpticalSquare ε := hInto hs
    have hSquare : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
    have hAt := (A.smooth.contDiffAt (hSquare.mem_nhds hp)).differentiableAt (by simp)
    obtain ⟨_,hDiffPsi,_,hSlope⟩ := A.slope (F p) (A.image p hp)
    have hJets := A.jets p hp
    have hIncoming : fderiv ℝ r p (1,-1) < 0 :=
      stationOpticalIncreasing hAt hDiffPsi hSlope ⟨hJets.2.1,hJets.2.2.2⟩
    have hRadial : DifferentiableAt ℝ r p :=
      (hr.contDiffAt (hSquare.mem_nhds hp)).differentiableAt (by simp)
    have hLine : HasDerivAt ray (-1,1) s := by
      simpa only [ray,Pi.sub_apply,zero_sub] using
        ((hasDerivAt_const s b).sub (hasDerivAt_id' s)).prodMk (hasDerivAt_id' s)
    have h := (hRadial.hasFDerivAt.comp_hasDerivAt (f := ray) s hLine).deriv
    change deriv R s = fderiv ℝ r p (-1,1) at h
    have hDir : ((-1,1) : QuotientPoint) = -((1,-1) : QuotientPoint) := by
      simp [Prod.neg_mk]
    rw [h,hDir,map_neg]
    exact neg_pos.mpr hIncoming
  have h₀ : R 0 = 0 := by
    have hp : ray 0 ∈ stationOpticalSquare ε := hInto (hSub ⟨le_rfl,P.radius_pos.le⟩)
    have h := congrArg Prod.snd (A.reflect (ray 0) hp)
    change (F (b-0,-(0 : ℝ))).2 = -(F (b-0,0)).2 at h
    rw [neg_zero] at h
    have hZero : (F (b-0,0)).2 = 0 := by linarith
    change singletonPsi e z (F (b-0,0)) ^ 2 * (F (b-0,0)).2 = 0
    rw [hZero,mul_zero]
  have hEnd : R b = P.rim := by
    have hEq := A.equator b ⟨by linarith [P.radius_pos,A.width],hb⟩
    change singletonPsi e z (F (b-b,b)) ^ 2 * (F (b-b,b)).2 = P.rim
    rw [sub_self,hEq,P.areal_rim]
  exact ⟨I,hI,hConvex,hSub,hR,hDeriv,h₀,hEnd⟩

theorem StationOpticalSlice.affine {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {b : ℝ} (P : SeedDiamondRawInputs e z τ b) (hb : b < ε) :
    let D := P.realize hχ hz
    let r := fun p => singletonPsi e z (F p)^2*(F p).2
    ∃ X : ℝ → ℝ, StrictMonoOn X (Icc 0 D.B) ∧ (∀ s ∈ Icc 0 D.B, ContDiffAt ℝ 1 X s) ∧
      X 0 = 0 ∧ X D.B = b ∧
      (∀ a ∈ Ioo 0 D.rim, let x := X (D.affine a)
        x ∈ Ioo 0 b ∧ r (b-x,x) = a) ∧
      (∀ x ∈ Icc 0 b, X (D.affine (r (b-x,x))) = x) := by
  intro D r
  let R := fun s => r (b-s,s)
  obtain ⟨I,hI,hConvex,hSub,hR,hDeriv,h₀,hEnd⟩ := A.incomingRadius hχ hz P hb
  obtain ⟨X,hMono,hSmooth,hX₀,hXB,hAt,hLeft⟩ :=
    stationOpticalAffine (R := R) P hχ hz hI hConvex hSub hR hDeriv h₀ hEnd
  refine ⟨X,hMono,hSmooth,hX₀,hXB,?_,hLeft⟩
  intro a ha
  obtain ⟨hMem,hEq⟩ := hAt a (Ioo_subset_Icc_self ha)
  change X (D.affine a) ∈ Ioo 0 b ∧ R (X (D.affine a)) = a
  refine ⟨⟨lt_of_le_of_ne hMem.1 ?_,lt_of_le_of_ne hMem.2 ?_⟩,hEq⟩
  · intro h
    rw [← h,show R 0 = 0 from h₀] at hEq
    exact ha.1.ne hEq
  · intro h
    have hEnd' : R b = D.rim := hEnd
    rw [h,hEnd'] at hEq
    exact ha.2.ne hEq.symm

end QG.Scalar.Measurements.Stations
