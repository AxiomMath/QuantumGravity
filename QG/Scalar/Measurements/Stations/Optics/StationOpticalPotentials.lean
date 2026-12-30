import QG.Scalar.Measurements.Stations.Optics.StationOpticalRegular

/-! The signed optical radius generates regular angular and mass potentials. -/

noncomputable section

open Filter Set
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationOpticalPotentials {O : Set Param} (ho : IsOpen O) {ε : ℝ} (hε : 0 < ε)
    {r E : Param × ℝ × ℝ → ℝ} :
    let I := Ioo (-ε) ε
    let U := O ×ˢ I ×ˢ I
    ContDiffOn ℝ ∞ r U → ContDiffOn ℝ ∞ E U →
    (∀ p ∈ U, r (p.1,p.2.1,-p.2.2) = -r p ∧ E (p.1,p.2.1,-p.2.2) = E p) →
    (∀ p ∈ U, 0 < E p ∧ (0 < p.2.2 → 0 < r p)) →
    (∀ a ∈ O, ∀ t ∈ I, E (a,t,0) = (deriv (fun x => r (a,t,x)) 0)^2) →
    ∃ u v : Param × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀ p ∈ U, let L := fderiv ℝ (fun q => r (p.1,q)) p.2
        0 < 1+p.2.2^2*u p ∧ (0 < p.2.2 →
          (1+p.2.2^2*u p)/p.2.2^2 = E p/(r p)^2 ∧
          v p = -(3*(E p+L (1,1)*L (1,-1))/(r p)^2)) := by
  intro I U hr hE hParity hPos hAxis
  have hi : IsOpen I := isOpen_Ioo
  have hU : IsOpen U := ho.prod (hi.prod hi)
  have h₀ : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε,hε⟩
  let X := Param × ℝ × ℝ
  let reflect : X →L[ℝ] X := (ContinuousLinearMap.fst ℝ Param (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (ContinuousLinearMap.snd ℝ Param (ℝ × ℝ)))
  have hReflect (p : X) (hp : p ∈ U) : reflect p ∈ U := by
    change (p.1,p.2.1,-p.2.2) ∈ U
    exact ⟨hp.1,hp.2.1,neg_lt_neg hp.2.2.2,
      by simpa only [neg_neg] using neg_lt_neg hp.2.2.1⟩
  have hrAt (p : X) (hp : p ∈ U) : DifferentiableAt ℝ r p :=
    (hr.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hSlice (p : X) (hp : p ∈ U) (w : ℝ × ℝ) :
      fderiv ℝ (fun q => r (p.1,q)) p.2 w = fderiv ℝ r p (0,w) := by
    have hLine := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
    have h := ((hrAt p hp).hasFDerivAt.comp p.2 hLine).fderiv
    exact DFunLike.congr_fun h w
  let Dplus (p : X) := fderiv ℝ r p (0,1,1)
  let Dminus (p : X) := fderiv ℝ r p (0,1,-1)
  let A (p : X) := -(Dplus p * Dminus p)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ r) U := hr.fderiv_of_isOpen hU (by simp)
  have hA : ContDiffOn ℝ ∞ A U :=
    ((hD.clm_apply contDiffOn_const).mul (hD.clm_apply contDiffOn_const)).neg
  have hRefD (p : X) (hp : p ∈ U) :
      (fderiv ℝ r (reflect p)).comp reflect = -(fderiv ℝ r p) := by
    have hNear : r ∘ reflect =ᶠ[𝓝 p] (-r) :=
      (hU.eventually_mem hp).mono fun q hq => (hParity q hq).1
    have hD₁ := ((hrAt (reflect p) (hReflect p hp)).hasFDerivAt.comp p reflect.hasFDerivAt).fderiv
    exact hD₁.symm.trans (hNear.fderiv_eq.trans (hrAt p hp).hasFDerivAt.neg.fderiv)
  have hRefSwap (p : X) (hp : p ∈ U) :
      Dplus (reflect p) = -Dminus p ∧ Dminus (reflect p) = -Dplus p := by
    have hPlus : reflect (0,1,1) = (0,1,-1) := rfl
    have hMinus : reflect (0,1,-1) = (0,1,1) := by
      change (0,1,-(-1 : ℝ)) = (0,1,1)
      rw [neg_neg]
    refine ⟨?_,?_⟩
    · simpa only [ContinuousLinearMap.comp_apply,neg_apply,hMinus]
        using DFunLike.congr_fun (hRefD p hp) ((0,1,-1) : X)
    · simpa only [ContinuousLinearMap.comp_apply,neg_apply,hPlus]
        using DFunLike.congr_fun (hRefD p hp) ((0,1,1) : X)
  have hAEven (p : X) (hp : p ∈ U) : A (p.1,p.2.1,-p.2.2) = A p := by
    change A (reflect p) = A p
    obtain ⟨hPlus,hMinus⟩ := hRefSwap p hp
    simp only [A,hPlus,hMinus,neg_mul_neg,mul_comm]
  have hAAxis (a : Param) (ha : a ∈ O) (t : ℝ) (ht : t ∈ I) : A (a,t,0) = E (a,t,0) := by
    let p : X := (a,t,0)
    have hp : p ∈ U := ⟨ha,ht,h₀⟩
    have hFix : reflect p = p := by change (a,t,-(0 : ℝ)) = (a,t,0); rw [neg_zero]
    have hFixDate : reflect (0,1,0) = (0,1,0) := by
      change (0,1,-(0 : ℝ)) = (0,1,0)
      rw [neg_zero]
    have hSwap := (hRefSwap p hp).2
    rw [hFix] at hSwap
    have hDate := DFunLike.congr_fun (hRefD p hp) ((0,1,0) : X)
    rw [ContinuousLinearMap.comp_apply,neg_apply,hFix,hFixDate] at hDate
    have hDate₀ : fderiv ℝ r p (0,1,0) = 0 := by linarith
    have hLine : HasDerivAt (fun x : ℝ => (a,t,x)) (0,0,1) 0 :=
      (hasDerivAt_const (0 : ℝ) a).prodMk
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))
    have hRad := ((hrAt p hp).hasFDerivAt.comp_hasDerivAt 0 hLine).deriv
    have hPlus : Dplus p = deriv (fun x => r (a,t,x)) 0 := by
      have hAdd : ((0,1,1) : X) = (0,1,0) + (0,0,1) := by
        simp [Prod.mk_add_mk]
      change fderiv ℝ r p (0,1,1) = _
      rw [hAdd,map_add,hDate₀,zero_add]
      exact hRad.symm
    change -(Dplus p * Dminus p) = _
    rw [hSwap,hPlus,hAxis a ha t ht]
    ring
  let pack (p : (Param × ℝ) × ℝ) : X := (p.1.1,p.1.2,p.2)
  let unpack (p : X) : (Param × ℝ) × ℝ := ((p.1,p.2.1),p.2.2)
  have hPack : ContDiff ℝ ∞ pack := by dsimp [X,pack]; fun_prop
  have hUnpack : ContDiff ℝ ∞ unpack := by dsimp [X,unpack]; fun_prop
  have hInto : MapsTo pack ((O ×ˢ I) ×ˢ I) U := fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  have hBack : MapsTo unpack U ((O ×ˢ I) ×ˢ I) := fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  obtain ⟨u,v,hu,hv,hUV⟩ := stationOpticalRegular (ho.prod hi) hε
    (hr.comp hPack.contDiffOn hInto) (hE.comp hPack.contDiffOn hInto) (hA.comp hPack.contDiffOn hInto)
    (fun q hq => ⟨(hParity _ (hInto hq)).1,(hParity _ (hInto hq)).2,hAEven _ (hInto hq)⟩)
    (fun q hq => hPos (pack q) (hInto hq))
    (fun a ha => ⟨hAxis a.1 ha.1 a.2 ha.2,hAAxis a.1 ha.1 a.2 ha.2⟩)
  refine ⟨u ∘ unpack,v ∘ unpack,hu.comp hUnpack.contDiffOn hBack,
    hv.comp hUnpack.contDiffOn hBack,?_⟩
  intro p hp
  obtain ⟨hPos',hEq⟩ := hUV (unpack p) (hBack hp)
  refine ⟨hPos',fun hx => ?_⟩
  obtain ⟨huEq,hvEq⟩ := hEq hx
  refine ⟨huEq,?_⟩
  change v (unpack p) = -(3*(E p-A p)/(r p)^2) at hvEq
  simpa only [Function.comp_apply,A,Dplus,Dminus,sub_neg_eq_add,
    ← hSlice p hp (1,1),← hSlice p hp (1,-1)] using hvEq

end QG.Scalar.Measurements.Stations
