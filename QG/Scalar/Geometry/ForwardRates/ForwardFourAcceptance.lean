import QG.Scalar.Geometry.ForwardRates.ForwardFourAcceptedADM
import QG.Scalar.Geometry.ForwardRates.ForwardFourBufferedADM
import QG.Scalar.Geometry.ForwardRates.ForwardFourTestPrice
import QG.Scalar.Geometry.ForwardRates.ForwardBufferedLaunch

/-! Continuous and strictly admitted entrance tests, with an order-four
price on every accepted date of the original signed slab. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem PhaseFourNativeADMRows.congr {F : RadialEnergySlot 3 → SpatialL2}
    {Y W : Amp} {a : Aux} (h : PhaseFourNativeADMRows F Y a) (hYW : Y =ᵐ[volume] W) :
    PhaseFourNativeADMRows F W a := by
  have hData := QG.Scalar.Geometry.data_congr hYW
  have hS (k : Option Axis) : scalarADMRow units Y a k = scalarADMRow units W a k := by
    simp only [scalarADMRow, hData]
  have hP (l : List Axis) : tensorMomentumADMWord Y a l = tensorMomentumADMWord W a l := by
    unfold tensorMomentumADMWord
    rw [hData]
  have hG (k : Axis) (l : List Axis) : tensorMetricADMWord Y a k l = tensorMetricADMWord W a k l := by
    unfold tensorMetricADMWord
    rw [hData]
  unfold PhaseFourNativeADMRows NativeADMRows at h ⊢
  rwa [← funext hS, ← funext hP, ← funext (fun k => funext (hG k))]

def radialForwardOrderFourTest
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) (b : Amp) (z s : ℝ) : ℝ :=
  let Y := A.flow a (a+s) (ray (A.y a) b z)
  max ‖coordinates 4 (radialForwardDifference A a b z s)‖
    (forwardPrimalTest Y (A.y (a+s)) (A.solve (a+s) Y) (A.a (a+s)))

/-- Over a fixed compact signed interval, one smaller common threshold
admits the actual ADM rows. For each sufficiently small smooth entrance
increment the joint test starts strictly inside it. Its improvement on
accepted dates costs only the order-four norm of the free increment. -/
theorem radial_forward_orderFour_acceptance
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {b : Amp} (hb : SmoothEnergy (toEnergy units b)) :
    let K := Icc (a-T) (a+T)
    ∃ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∃ F : K → Phase → RadialEnergySlot 3 → SpatialL2,
        UniformFrechetBounds 2 (ball 0 R) F ∧
        (∃ η > (0 : ℝ), ∀ (t : K) (Y : Amp), SmoothEnergy Y → xNorm 6 (Y - A.y t) < η →
          let p := coordinates 4 (Y - A.y t)
          p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F t p) Y (A.solve t Y) ∧
          PhaseFourNativeTensorBound C Y (A.solve t Y)) ∧
        ∀ᶠ z in 𝓝 (0 : ℝ),
          let Y (s : ℝ) := A.flow a (a+s) (ray (A.y a) b z)
          let u := radialForwardDifference A a b z
          let test := radialForwardOrderFourTest A a b z
          ContinuousOn test (Icc (-T) T) ∧ test 0 < r / 2 ∧
          ∀ (s : ℝ) (h : a+s ∈ K), test s ≤ r →
            let p := coordinates 4 (u s)
            p ∈ ball (0 : Phase) R ∧
            PhaseFourNativeADMRows (F ⟨a+s,h⟩ p) (Y s) (A.solve (a+s) (Y s)) ∧
            PhaseFourNativeTensorBound C (Y s) (A.solve (a+s) (Y s)) ∧
            test s ≤ D * xNorm 4 (u s) ∧
            ∃ v : AuxiliarySlot → ScalarCompletion 4, ‖v‖ ≤ D * xNorm 4 (u s) ∧
              phaseFourAuxiliary (A.a (a+s)) (p,v) = A.solve (a+s) (Y s) := by
  let K := Icc (a-T) (a+T)
  have hK : IsCompact K := isCompact_Icc
  have hc : Convex ℝ K := convex_Icc _ _
  have ha : a ∈ K := ⟨sub_le_self _ hT, le_add_of_nonneg_right hT⟩
  have hMap : MapsTo (fun s : ℝ => a+s) (Icc (-T) T) K := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨ε,hε,R,hR,q,hq,C,hC,Z,F,hZ,hZero,hF,hRows⟩ :=
    radial_forward_buffered_orderFour_nativeADM_of_primal_test A hK hc
  obtain ⟨L,hL,hPrice⟩ := continuation_phaseFour_primal_test_price A hR hZ hZero
  obtain ⟨ε₀,hε₀,R₀,hR₀,Z₀,_,hZ₀,hZero₀,_,hEntrance⟩ :=
    continuation_phaseFour_graph_nativeADM_on_selected_ball A hK
  obtain ⟨L₀,hL₀,hPrice₀⟩ := continuation_phaseFour_primal_test_price A hR₀ hZ₀ hZero₀
  obtain ⟨I,_,_,hKI,_,_,ε₁,hε₁,_,hLaunch⟩ := radial_forward_buffered_launch_orderFive A hK hc
  obtain ⟨I₀,_,_,hKI₀,_,_,_,d₀,_,ε₂,hε₂,hε₂d,_,_,hSolveCong,hCentre⟩ := A.moves K hK
  have hAdmissible₀ : admissible (A.y a) ε₁ (A.y a) := by
    refine ⟨(A.lift a).2.1, ?_⟩
    simpa only [sub_self,xNorm_zero] using hε₁
  obtain ⟨hSlab₀,hFive₀⟩ := hLaunch a ha (A.y a) hAdmissible₀
  have hFour₀ : ContinuousOn (fun s => coordinates 4 (A.y s)) K := by
    refine (scaleBase.continuous.comp_continuousOn hFive₀).congr (fun s hs => ?_)
    have hsSmooth := (hSlab₀.2 s (hKI hs)).1.1
    have hsCentre : s ∈ I₀ := hKI₀ hs
    exact (SmallBranch.coordinates_congr (hsSmooth 4) ((A.lift s).2.1 4)
      ((hCentre a ha).1 s hsCentre)).symm.trans (coordinates_lower (hsSmooth 5))
  let r := min R q / 2
  have hr : 0 < r := div_pos (lt_min hR hq) (by norm_num)
  have hrR : r < R := (half_lt_self (lt_min hR hq)).trans_le (min_le_left _ _)
  have hrq : r < q := (half_lt_self (lt_min hR hq)).trans_le (min_le_right _ _)
  obtain ⟨S,hS,hZB⟩ := hZ.bounds
  have hLip (t : K) : LipschitzOnWith ⟨S,hS⟩ (Z t) (ball 0 R) := by
    apply (convex_ball (0 : Phase) R).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => ((hZ.smooth t).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
    · intro x hx
      have h := hZB t x hx 1 (by decide)
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,norm_iteratedFDeriv_one] at h
      exact h
  let D := max 1 (max L S)
  have hLD : L ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hSD : S ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let D₀ := max 1 L₀
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans (le_max_left _ _)
  let e := min ε (min ε₀ (min ε₁ ((r/2) / (D₀+1))))
  have he : 0 < e := lt_min hε (lt_min hε₀ (lt_min hε₁ (div_pos (half_pos hr) (by positivity))))
  let η := min ε (min ε₀ (min ε₂ (r / (D₀+1))))
  have hη : 0 < η := lt_min hε (lt_min hε₀ (lt_min hε₂ (div_pos hr (by positivity))))
  refine ⟨R,hR,r,hr,D,hD,C,hC,F,hF,⟨η,hη,?_⟩,?_⟩
  · intro t Y hY hNear p
    let y := A.y t
    let f := A.flow t t Y
    have hy : SmoothEnergy y := (A.lift t).2.1
    have hY₂ : admissible y ε₂ Y := ⟨hY,hNear.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))⟩
    obtain ⟨hEq,hSlab⟩ := (hCentre t t.2).2.2.2.1 Y hY₂
    have hfD : admissible y d₀ f := (hSlab.2 t (hKI₀ t.2)).1
    have hfStat : Energy.Stationary units f 0 (A.solve t f) := (hSlab.2 t (hKI₀ t.2)).2.1
    have hSolve : A.solve t f = A.solve t Y :=
      hSolveCong t (hKI₀ t.2) f Y hfD ⟨hY,hY₂.2.trans_le hε₂d⟩ hEq
    have hFree := hEq.sub (EventuallyEq.rfl (f := y))
    have hNorm (m : ℕ) : xNorm m (f-y) = xNorm m (Y-y) :=
      QG.Scalar.Geometry.xNorm_eq_of_ae _ hFree
    have hCoord : coordinates 4 (f-y) = p :=
      SmallBranch.coordinates_congr (x_sub (hfD.1 4) (hy 4)) (x_sub (hY 4) (hy 4)) hFree
    obtain ⟨hp₀,he₀,_⟩ := hEntrance t f hfD.1
      (by rw [hNorm]; exact hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hPrimalPrice := hPrice₀ t f _ hfD.1 hfStat hp₀ he₀
    have hLower := (lower_X (by decide : 4 ≤ 6) (x_sub (hfD.1 6) (hy 6))).2
    have hPrice : xNorm 6 (f-y) * (D₀+1) < r := (lt_div_iff₀ (by positivity : 0 < D₀+1)).mp
      (by rw [hNorm]; exact hNear.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hPrimal : forwardPrimalTest f y (A.solve t f) (A.a t) < q :=
      (hPrimalPrice.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 L₀) (xNorm_nonneg 4 (f-y))).trans
        (mul_le_mul_of_nonneg_left hLower hD₀))).trans_lt
        ((show D₀ * xNorm 6 (f-y) < r by nlinarith [xNorm_nonneg 6 (f-y)]).trans hrq)
    have hp : coordinates 4 (f-y) ∈ ball (0 : Phase) R := mem_ball_zero_iff.mpr
      (((coordinates_norm_le_xNorm (x_sub (hfD.1 4) (hy 4))).trans hLower).trans_lt
        ((show xNorm 6 (f-y) < r by nlinarith [mul_nonneg (xNorm_nonneg 6 (f-y)) hD₀]).trans hrR))
    have hNative := (hRows t t.2 Y ⟨hY,hNear.trans_le (min_le_left _ _)⟩).2 t hPrimal hp
    have hADM := hNative.2.1.congr hEq
    change PhaseFourNativeADMRows (F t (coordinates 4 (f-y))) Y (A.solve t f) at hADM
    rw [hCoord,hSolve] at hADM
    have hRaw := hNative.2.2
    change PhaseFourNativeTensorBound C f (A.solve t f) at hRaw
    have hData := QG.Scalar.Geometry.data_congr hEq
    have hM (l : List Axis) :
        tensorMomentumADMWord f (A.solve t f) l = tensorMomentumADMWord Y (A.solve t Y) l := by
      unfold tensorMomentumADMWord
      rw [hData,hSolve]
    have hG (k : Axis) (l : List Axis) :
        tensorMetricADMWord f (A.solve t f) k l = tensorMetricADMWord Y (A.solve t Y) k l := by
      unfold tensorMetricADMWord
      rw [hData,hSolve]
    have hRaw' : PhaseFourNativeTensorBound C Y (A.solve t Y) := by
      unfold PhaseFourNativeTensorBound at hRaw ⊢
      rwa [← funext hM,← funext (fun k => funext (hG k))]
    exact ⟨hCoord ▸ hp,hADM,hRaw'⟩
  obtain ⟨_,_,_,_,_,_,_,hBuffer⟩ := radial_forward_buffered_difference A a T hT hb
  have hSmall : ∀ᶠ z in 𝓝 (0 : ℝ), |z| * xNorm 6 (toEnergy units b) < e := by
    refine (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const ?_
    change |(0 : ℝ)| * xNorm 6 (toEnergy units b) < e
    simpa only [abs_zero,zero_mul] using he
  filter_upwards [hBuffer,hSmall] with z hMotion hz
  let v := ray (A.y a) b z
  let f (s : ℝ) := A.flow a s v
  let u := radialForwardDifference A a b z
  let test := radialForwardOrderFourTest A a b z
  have hv {j : ℝ} (hj : e ≤ j) : admissible (A.y a) j v := by
    refine ⟨fun m => x_add ((A.lift a).2.1 m) (x_smul z (hb m)), ?_⟩
    simpa only [v,ray,add_sub_cancel_left,xNorm_smul z (hb 6)] using hz.trans_le hj
  obtain ⟨hfSlab,hfFive⟩ := hLaunch a ha v (hv ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hPrimal,hNative⟩ := hRows a ha v (hv (min_le_left _ _))
  have hf (s : ℝ) (hs : s ∈ K) : SmoothEnergy (f s) :=
    (hfSlab.2 s (hKI hs)).1.1
  have hStationary (s : ℝ) (hs : s ∈ K) : Energy.Stationary units (f s) 0 (A.solve s (f s)) :=
    (hfSlab.2 s (hKI hs)).2.1
  have hfFour : ContinuousOn (fun s => coordinates 4 (f s)) K := by
    refine (scaleBase.continuous.comp_continuousOn hfFive).congr (fun s hs => ?_)
    exact coordinates_lower (hf s hs 5)
  have hFree : ContinuousOn (fun s => coordinates 4 (f s - A.y s)) K := by
    refine (hfFour.sub hFour₀).congr (fun s hs => ?_)
    exact coordinates_sub (hf s hs 4) ((A.lift s).2.1 4)
  have hContinuous : ContinuousOn test (Icc (-T) T) :=
    (continuous_max.comp_continuousOn (hFree.norm.prodMk hPrimal)).comp
      (continuous_const.add continuous_id).continuousOn hMap
  have hInitNorm (m : ℕ) : xNorm m (u 0) = |z| * xNorm m (toEnergy units b) :=
    (QG.Scalar.Geometry.xNorm_eq_of_ae m hMotion.2.1).trans (xNorm_smul z (hb m))
  have hNear : xNorm 6 (f a - A.y a) < ε₀ := by
    rw [show f a - A.y a = u 0 by simp only [u,radialForwardDifference,add_zero]; rfl, hInitNorm]
    exact hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hp₀,he₀,_⟩ := hEntrance ⟨a,ha⟩ (f a) (hf a ha) hNear
  have hTestPrice₀ := hPrice₀ ⟨a,ha⟩ (f a) _ (hf a ha) (hStationary a ha) hp₀ he₀
  have hu₀ : SmoothEnergy (u 0) := (hMotion.2.2 0 ⟨neg_nonpos.mpr hT,hT⟩).1
  have hTest₀ : test 0 ≤ D₀ * xNorm 4 (u 0) := by
    apply max_le
    · exact (coordinates_norm_le_xNorm (hu₀ 4)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 L₀) (xNorm_nonneg 4 (u 0)))
    · simpa only [test,radialForwardOrderFourTest,add_zero,f,u,radialForwardDifference] using
        hTestPrice₀.trans (mul_le_mul_of_nonneg_right (le_max_right 1 L₀) (xNorm_nonneg 4 (f a - A.y a)))
  have hTestNear : test 0 < r / 2 := by
    apply hTest₀.trans_lt
    have hPrice := (lt_div_iff₀ (by positivity : 0 < D₀+1)).mp
      ((hInitNorm 6).trans_lt (hz.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
    have hLower := (lower_X (by decide : 4 ≤ 6) (hu₀ 6)).2
    exact (mul_le_mul_of_nonneg_left hLower hD₀).trans_lt (by nlinarith [xNorm_nonneg 6 (u 0)])
  refine ⟨hContinuous,hTestNear,?_⟩
  intro s hs hAccept p
  have hSmallP : ‖p‖ < R := (le_max_left _ _).trans_lt (hAccept.trans_lt hrR)
  have hp := mem_ball_zero_iff.mpr hSmallP
  have hSmallPrimal : forwardPrimalTest (f (a+s)) (A.y (a+s)) (A.solve (a+s) (f (a+s))) (A.a (a+s)) < q :=
    (le_max_right _ _).trans_lt (hAccept.trans_lt hrq)
  obtain ⟨heGraph,hADM,hRaw⟩ := hNative ⟨a+s,hs⟩ hSmallPrimal hp
  have hY := hf (a+s) hs
  have hPriceActual := hPrice ⟨a+s,hs⟩ (f (a+s)) _ hY (hStationary _ hs) hp heGraph
  have hX : X 4 (u s) := x_sub (hY 4) ((A.lift (a+s)).2.1 4)
  refine ⟨hp,hADM,hRaw,max_le ?_ ?_,Z ⟨a+s,hs⟩ p,?_,heGraph⟩
  · exact (coordinates_norm_le_xNorm hX).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ D from le_max_left _ _) (xNorm_nonneg 4 (u s)))
  · exact hPriceActual.trans (mul_le_mul_of_nonneg_right hLD (xNorm_nonneg 4 (u s)))
  · have h := (hLip ⟨a+s,hs⟩).dist_le_mul p hp 0 (mem_ball_self hR)
    rw [hZero,dist_zero_right,dist_zero_right] at h
    exact h.trans (mul_le_mul hSD (coordinates_norm_le_xNorm hX) (norm_nonneg _) hD)

end QG.Scalar.Geometry.Dirichlet
