import QG.Scalar.Geometry.MassVariation.UniformFrozenPrimal
import QG.Scalar.Geometry.MassVariation.MixedFrozenLimits
import QG.Scalar.Geometry.MassVariation.MixedGraphRegularity
import QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow (Phase coordinates)

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private phaseSixAuxiliary_zero from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

open private aux_eq_of_slots from QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall
open private phaseSix_lapse_eventually_positive from QG.Scalar.Geometry.MassVariation.MixedGraphRegularity

private theorem mixed_graph_ray_eq (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    {d r : ℝ} (hr : 0 < r) (hrd : r ≤ d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (p : ℝ → Phase) (z : ℝ → AuxiliarySlot → ScalarCompletion 6)
    (hZ : ContinuousOn z (ball 0 r))
    (h₀ : phaseSixAuxiliary (A.a t) (p 0,z 0) = A.a t)
    {v k : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hUnique : ∀ (y : Amp) (a b : Aux),
      SmoothEnergy y → Energy.RegularPoint units y a → Energy.RegularPoint units y b →
      (∀ f ∈ auxFields a, ContDiff ℝ 2 f) → (∀ f ∈ auxFields b, ContDiff ℝ 2 f) →
      (∀ W : TestAux, compactAux W → weakVariation units y a (testAux W) = 0) →
      (∀ W : TestAux, compactAux W → weakVariation units y b (testAux W) = 0) →
      ∀ u l : AuxiliarySlot → ScalarCompletion 6,
        (∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x) →
        (∀ q x, dirichletValue 4 (l q) x = auxiliarySlot b q x) →
        let f := freezeAuxiliaryMultipliers a b
        let V (c : Aux) (x : Space3) := (baseDensityValues units y c x).coords
        let D (c : Aux) (x : Space3) := (baseDensityRates units y c x).coords
        (Continuous (V a) ∧ Continuous (V f) ∧ Continuous (D a) ∧ Continuous (D f) ∧
          MemLp (D a) 3 volume ∧ MemLp (D f) 3 volume) →
        (∀ x, ‖V a x - (baseDensityValues units (A.y t) (A.a t) x).coords‖ < v ∧
          ‖V f x - (baseDensityValues units (A.y t) (A.a t) x).coords‖ < v) →
        (lpNorm (D a - fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) 3 volume < k ∧
          lpNorm (D f - fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) 3 volume < k) →
        a = b)
    (hLocal : ∀ s ∈ ball 0 r,
      phaseSixAuxiliary (A.a t) (p s,z s) = A.solve t (A.y t+s • w) →
      ∀ᶠ u in 𝓝 s, Energy.RegularPoint units (A.y t+u • w)
        (phaseSixAuxiliary (A.a t) (p u,z u)))
    (hGraph : ∀ s ∈ ball 0 r,
      let y := A.y t+s • w
      let a := phaseSixAuxiliary (A.a t) (p s,z s)
      Energy.RegularPoint units y a →
      Energy.RegularPoint units y a ∧
      (∀ f ∈ auxFields a, ContDiff ℝ 2 f) ∧
      (∀ W : TestAux, compactAux W → weakVariation units y a (testAux W) = 0) ∧
      (Continuous (fun x => (baseDensityValues units y a x).coords)) ∧
      (Continuous (fun x => (baseDensityRates units y a x).coords)) ∧
      MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume ∧
      (∀ x, ‖(baseDensityValues units y a x).coords -
        (baseDensityValues units (A.y t) (A.a t) x).coords‖ < v/2) ∧
      lpNorm ((fun x => (baseDensityRates units y a x).coords) -
        fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) 3 volume < k/2) :
    ∀ s ∈ ball 0 r, phaseSixAuxiliary (A.a t) (p s,z s) = A.solve t (A.y t+s • w) := by
  let I := ball (0 : ℝ) r
  let J := ball (0 : ℝ) d
  let a (s : ℝ) := phaseSixAuxiliary (A.a t) (p s,z s)
  let b (s : ℝ) := A.solve t (A.y t+s • w)
  let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
  let V (s : ℝ) (c : Aux) (x : Space3) := (baseDensityValues units (A.y t+s • w) c x).coords
  let D (s : ℝ) (c : Aux) (x : Space3) := (baseDensityRates units (A.y t+s • w) c x).coords
  have hy := (A.lift t).2.1
  have hys (s : ℝ) : SmoothEnergy (A.y t+s • w) := fun n => x_add (hy n) (x_smul s (hw n))
  have hnear (s : ℝ) (hs : s ∈ J) : xNorm 6 (A.y t+s • w - A.y t) < d := by
    rw [add_comm (A.y t),add_sub_cancel_right,xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [J,mem_ball,Real.dist_eq,sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hStat (s : ℝ) (hs : s ∈ J) : Energy.Stationary units (A.y t+s • w) 0 (b s) :=
    (chart.2 _ (hys s) (hnear s hs)).1
  choose u hu using fun q => onBranch_weakly_continuous_auxiliary_ray chart hy hw hn hnear q
  let W (s : ℝ) (q : AuxiliarySlot) := u q s
  have hRepB (s : ℝ) (hs : s ∈ J) : ∀ q x, dirichletValue 4 (W s q) x = auxiliarySlot (b s) q x :=
    fun q x => (hu q).2 s hs x
  have hRepA (s : ℝ) (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 4 (W 0 q + z s q) x = auxiliarySlot (a s) q x := by
    rw [map_add, BoundedContinuousFunction.add_apply, hRepB 0 (mem_ball_self (hr.trans_le hrd)),
      phaseSixAuxiliary_slot,nativeAuxiliaryIncrement_slot]
    simp only [b,zero_smul,add_zero,chart.1,Pi.add_apply]
  have hJ : I ⊆ J := ball_subset_ball hrd
  let E : Set I := {s | a s = b s}
  let _ : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℝ) r).isPreconnected
  have hClosed : IsClosed E := by
    have he : E = ⋂ (q : AuxiliarySlot) (x : Space3),
        {s : I | auxiliarySlot (a s) q x = auxiliarySlot (b s) q x} := by
      ext s
      simp only [E,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h q x => congrArg (fun u => auxiliarySlot u q x) h,aux_eq_of_slots⟩
    rw [he]
    refine isClosed_iInter fun q => isClosed_iInter fun x => isClosed_eq ?_ ?_
    · let L : ScalarCompletion 6 →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 4
      have hc : Continuous (fun s : I => z s q) :=
        (continuous_apply q).comp (continuousOn_iff_continuous_domRestrict.mp hZ)
      have h := (continuous_const : Continuous (fun _ : I => auxiliarySlot (A.a t) q x)).add
        (L.continuous.comp hc)
      simpa only [a,phaseSixAuxiliary_slot,nativeAuxiliaryIncrement_slot,Pi.add_apply,L,
        ContinuousLinearMap.comp_apply,BoundedContinuousFunction.evalCLM_apply,
        Function.comp_def,Pi.add_def] using h
    · apply continuous_iff_continuousAt.mpr
      intro s
      exact ((onBranch_aux_value_contDiffAt chart hy hw (hnear s (hJ s.2)) q x 0).continuousAt).comp
        continuous_subtype_val.continuousAt
  have hOpen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hsI : (s : ℝ) ∈ I := s.2
    have hsJ := hJ hsI
    have hsEq : a s = b s := hs
    have hNear : ∀ᶠ u in 𝓝 (s : ℝ), u ∈ I := isOpen_ball.mem_nhds hsI
    have hAt : ContinuousAt z (s : ℝ) := (hZ _ hsI).continuousAt hNear
    have hReg := hLocal s hsI hsEq
    have hReg₀ := hReg.self_of_nhds
    have hGraph₀ := hGraph s hsI hReg₀
    have hBase : MemLp (D s (b s)) 3 volume := hsEq ▸ hGraph₀.2.2.2.2.2.1
    obtain ⟨hFreg,hFval,hFrate⟩ := mixed_frozen_coordinate_limits chart hy hw hn
      p z s hsJ hAt
      (by
        filter_upwards [hNear,hReg] with u hu hru
        exact ⟨hru, (hGraph u hu hru).2.1⟩) hsEq
      (fun u hu => ⟨W u,hRepB u hu⟩) hBase
    have hVbase (x : Space3) : ‖V s (b s) x - V₀ x‖ < v/2 :=
      hsEq ▸ hGraph₀.2.2.2.2.2.2.1 x
    have hDbase : lpNorm (D s (b s)-D₀) 3 volume < k/2 :=
      hsEq ▸ hGraph₀.2.2.2.2.2.2.2
    have hRates := (tendsto_order.mp hFrate).2 _ (half_pos hk)
    have hMatch : ∀ᶠ u in 𝓝 (s : ℝ), a u = b u := by
      filter_upwards [hNear,hReg,hFreg,hFval _ (half_pos hv),hRates] with u hu hru hf hvf hdf
      let f := freezeAuxiliaryMultipliers (a u) (b u)
      obtain ⟨hra,hsa,hwa,hVa,hDa,hLp,haV,haD⟩ := hGraph u hu hru
      have hb := hStat u (hJ hu)
      refine hUnique _ (a u) (b u) (hys u) hra
        (Energy.regularPoint_of_stationary hb (hys u)) hsa
        (fun F hF => (hb.regular F hF).1 2) hwa
        (stationary_compact_weak_zero hb (hys u)) (W 0 + z u) (W u) (hRepA u) (hRepB u (hJ hu))
        ⟨hVa,hf.1,hDa,hf.2.1,hLp,hf.2.2⟩ (fun x => ⟨(haV x).trans (half_lt_self hv),?_⟩)
        ⟨haD.trans (half_lt_self hk),?_⟩
      · rw [show V u f x-V₀ x = (V u f x-V s (b s) x)+(V s (b s) x-V₀ x) by abel]
        exact (norm_add_le _ _).trans_lt (by linarith [hvf x,hVbase x])
      · rw [show D u f-D₀ = (D u f-D s (b s))+(D s (b s)-D₀) by abel]
        exact (lpNorm_add_le (hf.2.2.sub hBase) (by norm_num)).trans_lt (by linarith)
    exact continuous_subtype_val.continuousAt.tendsto.eventually hMatch
  have hZero : (⟨0,mem_ball_self hr⟩ : I) ∈ E := by
    change a 0 = b 0
    simpa only [b,zero_smul,add_zero,chart.1] using h₀
  have hE : E = univ := (show IsClopen E from ⟨hClosed,hOpen⟩).eq_univ ⟨_,hZero⟩
  intro s hs
  exact show (⟨s,hs⟩ : I) ∈ E from hE ▸ mem_univ _

/-- Over compact entrance dates, the same order-six ball works for
every normalized smooth signed mixed ray and every smooth physical
endpoint in the ordered energy aperture. -/
theorem continuation_selected_mixed_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ t : K, ∃ Z : Phase → AuxiliarySlot → ScalarCompletion 6,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 r) ∧ LipschitzOnWith L Z (ball 0 r) ∧
      (∀ w : Amp, SmoothEnergy w → xNorm 6 w ≤ 1 → ∀ s ∈ ball (0 : ℝ) r,
        phaseSixAuxiliary (A.a t) (s • coordinates 6 w,Z (s • coordinates 6 w)) =
          A.solve t (A.y t+s • w)) ∧
      ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y-A.y t) < r →
        let p := coordinates 6 Y-coordinates 6 (A.y t)
        phaseSixAuxiliary (A.a t) (p,Z p) = A.solve t Y ∧
          Energy.Stationary units Y 0 (A.solve t Y) ∧ ‖Z p‖ ≤ (L : ℝ) * xNorm 6 (Y-A.y t) := by
  obtain ⟨I,_,_,hKI,_,_,_,d,hd,_,_,_,⟨B,hBranch⟩,_⟩ := A.moves K hK
  obtain ⟨e,he,ρ,hρ,_,L,hZ⟩ :=
    continuationCentre_phaseSixStationaryGraph_uniform_lipschitz A hK n
  obtain ⟨v,hv,k,hk,hUnique⟩ := continuation_weak_eq_of_frozenPrimal_close_on_compact A hK
  obtain ⟨Rg,hRg,hReg⟩ := continuation_phaseSix_regular_ball_of_lapse (P := P) (δ := δ) (J := J) (g := g)
  obtain ⟨Cv,hCv,hvalues⟩ := phaseSix_physical_values_difference_le
  obtain ⟨Ck,hCk,hrates⟩ := phaseSix_physical_rates_difference_le
  let M := (L : ℝ)+1
  let R := min d (min e (min Rg (min (v/2/(Cv+1)) (k/2/(Ck+1)))))
  let r := R/M
  have hM : 0 < M := by positivity
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith [L.coe_nonneg]
  have hR : 0 < R := lt_min hd (lt_min he (lt_min hRg (lt_min
    (div_pos (half_pos hv) (by positivity)) (div_pos (half_pos hk) (by positivity)))))
  have hr : 0 < r := div_pos hR hM
  have hrR : r ≤ R := div_le_self hR.le hM1
  have hrd : r ≤ d := hrR.trans (min_le_left _ _)
  have hre : r ≤ e := hrR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRg : R ≤ Rg := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRv : R ≤ v/2/(Cv+1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRk : R ≤ k/2/(Ck+1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r/2,half_pos hr,L,fun t => ?_⟩
  let y := A.y t
  let a := A.a t
  let chart := hBranch t (hKI t.2)
  have hy : SmoothEnergy y := (A.lift t).2.1
  have hStat : Energy.Stationary units y 0 a := (A.lift t).2.2.2.2.2.1
  have ha (f : Function3) (hf : f ∈ auxFields a) : ContDiff ℝ 2 f := (hStat.regular f hf).1 2
  obtain ⟨Z,hZ₀,hZc,hZl,hZb,hGraph⟩ := hZ t
  have ray_eq (w : Amp) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1) :
      ∀ s ∈ ball (0 : ℝ) r,
        phaseSixAuxiliary a (s • coordinates 6 w,Z (s • coordinates 6 w)) =
          A.solve t (y+s • w) := by
    let p (s : ℝ) := s • coordinates 6 w
    have hP : Continuous p := continuous_id.smul continuous_const
    have hPn (s : ℝ) : ‖p s‖ ≤ ‖s‖ := by
      rw [show p s = s • coordinates 6 w from rfl,norm_smul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((coordinates_norm_le_xNorm (hw 6)).trans hn) (norm_nonneg s)
    have hPe (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) : p s ∈ ball (0 : Phase) e := by
      rw [mem_ball,dist_zero_right] at hs ⊢
      exact (hPn s).trans_lt (hs.trans_le hre)
    have hPC (s : ℝ) : coordinates 6 y+p s = coordinates 6 (y+s • w) := by
      rw [coordinates_add (hy 6) (x_smul s (hw 6)), coordinates_smul s (hw 6)]
    have hNorm (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
        ‖(p s,Z (p s))‖ < R := by
      have hL := hZl.dist_le_mul (p s) (hPe s hs) 0 (mem_ball_self he)
      rw [hZ₀,dist_zero_right,dist_zero_right] at hL
      rw [Prod.norm_def,max_lt_iff]
      have hsN : ‖s‖ < r := by simpa only [mem_ball,dist_zero_right] using hs
      have hM' : M * ‖s‖ < R := by
        rw [mul_comm]
        exact (lt_div_iff₀ hM).mp hsN
      exact ⟨(hPn s).trans_lt ((le_mul_of_one_le_left (norm_nonneg _) hM1).trans_lt hM'),
        hL.trans_lt ((mul_le_mul (by dsimp [M]; linarith) (hPn s) (norm_nonneg _) (by positivity)).trans_lt hM')⟩
    have hZray : ContinuousOn (Z ∘ p) (ball 0 r) := hZc.continuousOn.comp hP.continuousOn hPe
    refine mixed_graph_ray_eq A t w hw hn hr hrd chart p (Z ∘ p)
      hZray ?_ hv hk (hUnique t t.2) ?_ ?_
    · change phaseSixAuxiliary a (p 0,Z (p 0)) = a
      simpa only [p,zero_smul,hZ₀,Prod.mk_zero_zero] using phaseSixAuxiliary_zero a
    · intro s hs hEq
      have hNear : xNorm 6 (y+s • w-y) < d := by
        rw [add_comm y,add_sub_cancel_right,xNorm_smul s (hw 6)]
        have hS : |s| < r := by simpa only [mem_ball, Real.dist_eq,sub_zero] using hs
        exact ((mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt
          (by simpa only [mul_one] using hS)).trans_le hrd
      have hYs (u : ℝ) : SmoothEnergy (y+u • w) := fun n => x_add (hy n) (x_smul u (hw n))
      have hb := (chart.2 _ (hYs s) hNear).1
      have hsN := isOpen_ball.mem_nhds hs
      have hLapse := phaseSix_lapse_eventually_positive p (Z ∘ p)
        ((hZray s hs).continuousAt hsN) hEq hb
      filter_upwards [hsN,hLapse] with u hu hlu
      exact (hReg A t _ _ ((hNorm u hu).trans_le hRg) (hYs u) (hPC u) hlu).1
    · intro s hs
      dsimp only
      intro hR
      let Y := y+s • w
      let ζ := (p s,Z (p s))
      let f := phaseSixAuxiliary a ζ
      let V (x : Space3) := (baseDensityValues units Y f x).coords
      let D (x : Space3) := (baseDensityRates units Y f x).coords
      let V₀ (x : Space3) := (baseDensityValues units y a x).coords
      let D₀ (x : Space3) := (baseDensityRates units y a x).coords
      have hY : SmoothEnergy Y := fun n => x_add (hy n) (x_smul s (hw n))
      have hSmall : ‖ζ‖ < R := hNorm s hs
      have hR₂ (F : Function3) (hF : F ∈ auxFields f) : ContDiff ℝ 2 F := by
        obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hF
        change ContDiff ℝ 2 (auxiliarySlot (phaseSixAuxiliary a ζ) q)
        rw [phaseSixAuxiliary_slot]
        exact (ha _ (auxiliarySlot_mem _ q)).add (nativeAuxiliaryIncrement_dirichlet ζ.2 q).1
      have hp := hPC s
      have hW : ∀ W : TestAux, compactAux W → weakVariation units Y f (testAux W) = 0 := by
        have h := (hGraph (p s) (hPe s hs) (Z (p s)) (hZb _ (hPe s hs)) Y hY hp).mp rfl
        exact fun W hW => h (testAux W) hW
      have hPlane := planeInputs_continuous hR hY hR₂ variation_zero variation_zero
      have hV : Continuous V := hPlane.fst
      have hD : Continuous D := hPlane.snd.fst
      have hCoord0 : coordinates 6 y+(0 : StrongPhaseSixParameter).1 = coordinates 6 y := by simp
      have hD₀ : MemLp D₀ 3 volume := (continuation_centre_rate_spatialJetMemLp A t).memLp []
      have hcD₀ : Continuous D₀ := ((continuation_centre_rate_spatialJetMemLp A t).smooth 0).continuous
      have hvc : ∀ x, ‖V x-V₀ x‖ ≤ Cv * ‖ζ‖ := by
        simpa only [phaseSixAuxiliary_zero,sub_zero] using
          hvalues hy hY hy (continuation_centre_value_spatialJetMemLp A t) ζ 0 hp hCoord0
      obtain ⟨hDlp,_,hkc⟩ := hrates y Y y a hy hY hy ha hD₀ ζ 0 hp hCoord0 hD
        (by simpa only [phaseSixAuxiliary_zero] using hcD₀)
      rw [phaseSixAuxiliary_zero,sub_zero] at hkc
      refine ⟨hR,hR₂,hW,hV,hD,hDlp,fun x => (hvc x).trans_lt ?_,hkc.trans_lt ?_⟩
      · exact (mul_le_mul_of_nonneg_right (by linarith : Cv ≤ Cv+1) (norm_nonneg _)).trans_lt
          ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity : 0 < Cv+1)).mp (hSmall.trans_le hRv)))
      · exact (mul_le_mul_of_nonneg_right (by linarith : Ck ≤ Ck+1) (norm_nonneg _)).trans_lt
          ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity : 0 < Ck+1)).mp (hSmall.trans_le hRk)))
  have hcR : r/2 ≤ r := half_le_self hr.le
  have hSub : ball (0 : Phase) (r/2) ⊆ ball 0 e := ball_subset_ball (hcR.trans hre)
  refine ⟨Z,hZ₀,hZc.mono hSub,hZl.mono hSub,
    fun w hw hn s hs => ray_eq w hw hn s (ball_subset_ball hcR hs),?_⟩
  intro Y hY hnear
  let c := r/2
  have hc : 0 < c := half_pos hr
  let w := c⁻¹ • (Y-y)
  have hw : SmoothEnergy w := fun n => x_smul _ (x_sub (hY n) (hy n))
  have hn : xNorm 6 w ≤ 1 := by
    rw [xNorm_smul c⁻¹ (x_sub (hY 6) (hy 6)),abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left hnear.le (inv_nonneg.mpr hc.le)).trans (inv_mul_cancel₀ hc.ne').le
  have hYeq : y+c • w = Y := by rw [show c • w = Y-y by simp [w, smul_smul, hc.ne']]; abel
  have hPeq : c • coordinates 6 w = coordinates 6 Y-coordinates 6 y := by
    rw [← coordinates_smul c (hw 6),
      show c • w = Y-y by simp [w, smul_smul, hc.ne'],coordinates_sub (hY 6) (hy 6)]
  have hcR : c ∈ ball (0 : ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hc]
    exact half_lt_self hr
  intro p
  have hSelect : phaseSixAuxiliary a (p,Z p) = A.solve t Y := by
    simpa only [hPeq,hYeq] using ray_eq w hw hn c hcR
  have hYnear : xNorm 6 (Y-y) < d := hnear.trans_le ((half_le_self hr.le).trans hrd)
  have hPn : ‖p‖ ≤ xNorm 6 (Y-y) := by
    change ‖coordinates 6 Y-coordinates 6 y‖ ≤ _
    rw [← coordinates_sub (hY 6) (hy 6)]
    exact coordinates_norm_le_xNorm (x_sub (hY 6) (hy 6))
  have hPe : p ∈ ball (0 : Phase) e := by
    rw [mem_ball,dist_zero_right]
    exact (hPn.trans_lt hnear).trans_le ((half_le_self hr.le).trans hre)
  have hL := hZl.dist_le_mul p hPe 0 (mem_ball_self he)
  rw [hZ₀,dist_zero_right,dist_zero_right] at hL
  exact ⟨hSelect,(chart.2 Y hY hYnear).1,hL.trans (mul_le_mul_of_nonneg_left hPn L.coe_nonneg)⟩

end QG.Scalar.Geometry.Dirichlet
