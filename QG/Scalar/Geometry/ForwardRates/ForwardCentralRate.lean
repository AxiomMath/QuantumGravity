import QG.Scalar.Geometry.ForwardRates.ForwardFourNativeADM
import QG.Scalar.Geometry.ForwardRates.ForwardWordDifferential
import QG.Scalar.Geometry.ForwardRates.ForwardNativeSmooth
import QG.Scalar.Geometry.ForwardRates.ForwardScalarWeakDerivative

/-! The derivative of the lower selected velocity is the literal screened
generator, with its ordered physical words. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private tensorRows from QG.Scalar.Geometry.Radial.Regularity.RadialEntranceProjectedRate
open private radial_native_spatial_words from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFourierRate
open private projected_spatial_word_weak from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private abbrev Word3 := Σ n : Fin 4, Fin n.val → Axis

private def wordIndex (l : List Axis) (hl : l.length ≤ 3) : Word3 :=
  ⟨⟨l.length,Nat.lt_succ_of_le hl⟩, l.get⟩

private theorem wordIndex_ofFn (i : Word3) :
    wordIndex (List.ofFn i.2) (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.1.isLt) = i := by
  have hl : (List.ofFn i.2).length ≤ 3 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.1.isLt
  have he : List.ofFn (wordIndex (List.ofFn i.2) hl).2 = List.ofFn i.2 :=
    List.ofFn_get (List.ofFn i.2)
  have hs := Sigma.ext_iff.mp (List.ofFn_inj'.mp he)
  exact Sigma.ext (Fin.ext hs.1) hs.2

private theorem spatialDerivative_const_mul_eq (d : ℝ) (f : Function3) (l : List Axis) :
    spatialDerivative (fun x => d * f x) l = fun x => d * spatialDerivative f l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [spatialDerivative,List.foldr_cons] at ih ⊢
    rw [ih]
    funext x
    change fderiv ℝ (d • List.foldr (fun i g => partialD g i) f l) x (axis i) = _
    rw [congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := List.foldr (fun i g => partialD g i) f l) d) x]
    rfl

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem affineTensorWord (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (z : ℝ)
    (q : Option Axis) (l : List Axis) :
    let Y := A.y t + z • w
    let a := A.solve t Y
    (match q with
    | none => tensorMomentumADMWord Y a l
    | some k => tensorMetricADMWord Y a k l) =
      fun x => Matrix.of fun i j => spatialDerivative (radialAffineRow A t w (tt i j) q z) l x := by
  dsimp only
  funext x
  ext i j
  cases q with
  | none =>
    simp only [tensorMomentumADMWord,Matrix.of_apply]
    change _ = spatialDerivative (fun y => units.kappa * (radialAffineGenerator A t w z y).momentum i j) l x
    rw [spatialDerivative_const_mul_eq]
    rfl
  | some k =>
    simp only [tensorMetricADMWord,Matrix.of_apply]
    have e : partialD (fun y => units.kappa⁻¹ *
          (radialAffineGenerator A t w z y).metric i j) k =
        fun y => units.kappa⁻¹ * partialD (fun v => (radialAffineGenerator A t w z v).metric i j) k y :=
      spatialDerivative_const_mul_eq _ _ [k]
    change _ = spatialDerivative (partialD (fun y => units.kappa⁻¹ *
      (radialAffineGenerator A t w z y).metric i j) k) l x
    rw [e,spatialDerivative_const_mul_eq]
    rfl

private theorem affineScalarWord (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (z : ℝ)
    (q : Option Axis) :
    scalarADMRow units (A.y t + z • w) (A.solve t (A.y t + z • w)) q =
      radialAffineRow A t w sc q z := by
  cases q <;> rfl

private theorem affineRows_weak (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (z : ℝ) (F : RadialEnergySlot 3 → PhysicalL2)
    (hF : PhaseFourNativeADMRows F (A.y t + z • w) (A.solve t (A.y t + z • w)))
    (hSmooth : ∀ c q (n : ℕ), ContDiff ℝ n (radialAffineRow A t w c q z))
    (c : Component) (q : Option Axis) :
    RadialWeakWords (fun l hl => F ((wordIndex l hl,c),q)) := by
  rcases c with ⟨i,j⟩ | ⟨⟩
  · let X (p r : Axis) := radialAffineRow A t w (tt p r) q z
    have hRead (l : List Axis) (hl : l.length ≤ 3) :
        ∃ hL : ∀ p r, MemLp (spatialDerivative (X p r) l) 2 volume,
          ∀ p r, F ((wordIndex l hl,tt p r),q) = spatialTT.starProjection
            (spatialTensorL2 (fun x => Matrix.of fun p r => spatialDerivative (X p r) l x) hL) (p,r) := by
      have he : List.ofFn (wordIndex l hl).2 = l := List.ofFn_get l
      have h := hF (wordIndex l hl)
      cases q with
      | none =>
        have hR := h.2.1
        have e := affineTensorWord A t w z none l
        dsimp only at hR e
        rw [he,e] at hR
        exact hR
      | some k =>
        have hR := h.2.2 k
        have e := affineTensorWord A t w z (some k) l
        dsimp only at hR e
        rw [he,e] at hR
        exact hR
    choose hLp hRep using hRead
    let H (p r : Axis) : SpatialLpJets 2 3 (X p r) :=
      ⟨hSmooth (tt p r) q,fun l hl => hLp l hl p r⟩
    intro k l hl test
    dsimp only
    erw [hRep (k :: l) hl i j,hRep l (Nat.le_of_succ_le hl) i j]
    exact projected_spatial_word_weak H i j k l hl test
  · let X := radialAffineRow A t w sc q z
    have hRep (l : List Axis) (hl : l.length ≤ 3) :
        ⇑(F ((wordIndex l hl,sc),q)) =ᵐ[volume] spatialDerivative X l := by
      have he : List.ofFn (wordIndex l hl).2 = l := List.ofFn_get l
      simpa only [X,affineScalarWord,he] using (hF (wordIndex l hl)).1 q
    let H : SpatialLpJets 2 3 X :=
      ⟨hSmooth sc q,fun l hl => (Lp.memLp _).ae_eq (hRep l hl)⟩
    have he (l : List Axis) (hl : l.length ≤ 3) :
        F ((wordIndex l hl,sc),q) = (H.mem l hl).toLp (spatialDerivative X l) :=
      Lp.ext ((hRep l hl).trans (H.mem l hl).coeFn_toLp.symm)
    intro k l hl test
    dsimp only
    erw [he (k :: l) hl,he l (Nat.le_of_succ_le hl)]
    exact radial_native_spatial_words H k l hl test

private theorem affineRows_zero (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (z : ℝ) (F : RadialEnergySlot 3 → PhysicalL2)
    (hF : PhaseFourNativeADMRows F (A.y t + z • w) (A.solve t (A.y t + z • w)))
    (hMem : ∀ c q, MemLp (radialAffineRow A t w c q z) 2 volume)
    (c : Component) (q : Option Axis) :
    F ((wordIndex [] (by simp),c),q) =
      radialEntranceProjectedRow (radialEntranceNativeL2Row A t w z) c q := by
  let Y := A.y t + z • w
  let a := A.solve t Y
  let u := wordIndex [] (by simp)
  have he : List.ofFn u.2 = [] := List.ofFn_get []
  rcases c with ⟨i,j⟩ | ⟨⟩
  · let N : Space3 → Mat3 := fun x => Matrix.of fun p r => radialAffineRow A t w (tt p r) q z x
    have hn : ∀ p r, MemLp (fun x => N x p r) 2 volume := fun p r => hMem (tt p r) q
    have hN : tensorRows (fun pr => radialEntranceNativeL2Row A t w z (tt pr.1 pr.2) q) =
        spatialTensorL2 N hn := by
      ext ⟨p,r⟩ : 1
      rw [show (tensorRows (fun pr => radialEntranceNativeL2Row A t w z (tt pr.1 pr.2) q)) (p,r) =
        radialEntranceNativeL2Row A t w z (tt p r) q from rfl,radialEntranceNativeL2Row,
        dite_eq_left (hMem (tt p r) q)]
      rfl
    change _ = spatialTT.starProjection
      (tensorRows (fun pr => radialEntranceNativeL2Row A t w z (tt pr.1 pr.2) q)) (i,j)
    rw [hN]
    have h := hF u
    cases q with
    | none =>
      obtain ⟨hLp,hEq⟩ := h.2.1
      have hWord := affineTensorWord A t w z none []
      simp only [he,hWord,spatialDerivative,List.foldr_nil] at hLp hEq
      exact hEq i j
    | some k =>
      obtain ⟨hLp,hEq⟩ := h.2.2 k
      have hWord := affineTensorWord A t w z (some k) []
      simp only [he,hWord,spatialDerivative,List.foldr_nil] at hLp hEq
      exact hEq i j
  · change _ = radialEntranceNativeL2Row A t w z sc q
    rw [radialEntranceNativeL2Row,dite_eq_left (hMem sc q)]
    apply Lp.ext
    refine ((hF u).1 q).trans ?_
    rw [he,affineScalarWord]
    exact (hMem sc q).coeFn_toLp.symm

/-- The Fréchet derivative of the lower selected ADM map at its centre
is the spatially projected signed Einstein generator at every ordered slot. -/
theorem radial_forward_central_rate
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    (F : Phase → RadialEnergySlot 3 → PhysicalL2) (hF : DifferentiableAt ℝ F 0)
    (hGerm : ∃ η > (0 : ℝ), ∀ Y, SmoothEnergy Y → xNorm 6 (Y-A.y t) < η →
      PhaseFourNativeADMRows (F (coordinates 4 (Y-A.y t))) Y (A.solve t Y))
    (w : Amp) (hw : SmoothEnergy w) (i : RadialEnergySlot 3) :
    fderiv ℝ F 0 (coordinates 4 w) i =
      radialRawProfileCLM i (coordinates 3 (radialSignedGenerator A t w)) := by
  obtain ⟨η,hη,hGerm⟩ := hGerm
  let R (z : ℝ) := F (z • coordinates 4 w)
  let V := fderiv ℝ F 0 (coordinates 4 w)
  have hNear : ∀ᶠ z : ℝ in 𝓝 0, |z| * xNorm 6 w < η :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 w < η by simpa only [abs_zero,zero_mul] using hη)
  have hRows : ∀ᶠ z in 𝓝 0, PhaseFourNativeADMRows (R z)
      (A.y t + z • w) (A.solve t (A.y t + z • w)) := by
    filter_upwards [hNear] with z hz
    have hY : SmoothEnergy (A.y t + z • w) := fun m => x_add ((A.lift t).2.1 m) (x_smul z (hw m))
    simpa only [R,add_comm (A.y t),add_sub_cancel_right,coordinates_smul z (hw 4),xNorm_smul z (hw 6)]
      using hGerm _ hY (by
        rw [add_comm (A.y t),add_sub_cancel_right,xNorm_smul z (hw 6)]
        exact hz)
  have hR : HasDerivAt R V 0 := by
    have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 4 w)) (zero_smul _ _).symm
    change HasDerivAt (fun z => F (z • coordinates 4 w)) (fderiv ℝ F 0 (coordinates 4 w)) 0
    rw [one_smul] at h
    exact h
  have hSlot (i : RadialEnergySlot 3) : HasDerivAt (fun z => R z i) (V i) 0 :=
    hasDerivAt_pi.mp hR i
  have hW (c : Component) (q : Option Axis) : RadialWeakWords (fun l hl => V ((wordIndex l hl,c),q)) := by
    apply radial_weak_words_hasDerivAt (t := (0 : ℝ)) (U := fun z l hl => R z ((wordIndex l hl,c),q))
    · filter_upwards [hRows,radial_affine_native_rows_smooth A t hw] with z hF hS
      exact affineRows_weak A t w z (R z) hF hS c q
    · exact fun l hl => hSlot ((wordIndex l hl,c),q)
  have hZ (c : Component) (q : Option Axis) :
      V ((wordIndex [] (by simp),c),q) = radialRawProfileCLM (forwardZeroSlot c q)
        (coordinates 0 (radialSignedGenerator A t w)) := by
    obtain ⟨hMem,hProj⟩ := radial_entrance_canonical_rows_hasDerivAt A t w hw
    have he : (fun z => R z ((wordIndex [] (by simp),c),q)) =ᶠ[𝓝 0]
        (fun z => radialEntranceProjectedRow (radialEntranceNativeL2Row A t w z) c q) := by
      filter_upwards [hRows,hMem] with z hz hM
      exact affineRows_zero A t w z (R z) hz hM c q
    exact (hSlot _).unique ((hProj (forwardZeroSlot c q)).congr_of_eventuallyEq he)
  have hv := (radial_signed_generator_spec A t hw).1
  have h := radial_weak_words_eq_raw_profile hv i.1.2 i.2 _ (hW i.1.2 i.2) (hZ i.1.2 i.2) i rfl rfl
  rcases i with ⟨⟨l,c⟩,q⟩
  simpa only [wordIndex_ofFn] using h

end QG.Scalar.Geometry.Dirichlet
