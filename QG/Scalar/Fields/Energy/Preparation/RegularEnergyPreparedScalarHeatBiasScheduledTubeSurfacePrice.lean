import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioCharts

/-! Joint surface-observable prices from bounded physical trace jets. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeRadialRatio OuterSixSphereDifferential

private theorem scheduledTube_compact_outer_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set F} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : F → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f U) :
    ∃ C ≥ (0 : ℝ), ∀ m ≤ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ m f z‖ ≤ C := by
  classical
  have hContinuous (m : Fin (k + 1)) :
      ContinuousOn (fun z => ‖iteratedFDeriv ℝ m.val f z‖) K := by
    have h := (hf.continuousOn_iteratedFDerivWithin (m := m.val)
      (by exact_mod_cast Nat.le_of_lt_succ m.isLt) hU.uniqueDiffOn).norm
    exact (h.mono hKU).congr fun z hz =>
      congrArg norm (iteratedFDerivWithin_of_isOpen m.val hU (hKU hz)).symm
  choose C hBound using fun m => hK.exists_bound_of_continuousOn (hContinuous m)
  let D := ∑ m, max 0 (C m)
  refine ⟨D, Finset.sum_nonneg (fun _ _ => le_max_left _ _), fun m hm z hz => ?_⟩
  let i : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  exact ((le_abs_self _).trans (hBound i z hz)).trans <|
    (le_max_right _ _).trans (Finset.single_le_sum (fun u _ => le_max_left _ _) (Finset.mem_univ i))

private theorem scheduledTube_comp_jet_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set E} {U : Set F}
    (hI : IsOpen I) (hU : IsOpen U) {f : F → ℝ} {g : E → F} {n : ℕ}
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g I) (hMap : MapsTo g I U)
    {p : E} (hp : p ∈ I) {C B : ℝ}
    (hOuter : ∀ m ≤ n, ‖iteratedFDeriv ℝ m f (g p)‖ ≤ C)
    (hInner : ∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m g p‖ ≤ B ^ m) :
    ‖iteratedFDeriv ℝ n (f ∘ g) p‖ ≤ (n ! : ℝ) * C * B ^ n := by
  have h := norm_iteratedFDerivWithin_comp_le hf hg (n := n) (by exact_mod_cast le_rfl)
    hU.uniqueDiffOn hI.uniqueDiffOn hMap hp
    (fun m hm => by rw [iteratedFDerivWithin_of_isOpen m hU (hMap hp)]; exact hOuter m hm)
    (fun m hm hn => by rw [iteratedFDerivWithin_of_isOpen m hI hp]; exact hInner m hm hn)
  simpa only [iteratedFDerivWithin_of_isOpen n hI hp] using h

private theorem scheduledTube_prod_jet_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {p : E} {m : ℕ} {B : ℝ}
    (hf : ContDiffAt ℝ m f p) (hg : ContDiffAt ℝ m g p)
    (hF : ‖iteratedFDeriv ℝ m f p‖ ≤ B) (hG : ‖iteratedFDeriv ℝ m g p‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun q => (f q, g q)) p‖ ≤ B := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le hF hG

/-- The equation and area-mass derivative prices depend on a value
cap and a positive conformal floor chosen before the mesh. The joint
derivative prices of the conformal, curvature and ADM traces enter
only through a fixed power of `B`. The bounds use the ambient
coefficient-by-radius product norm. -/
theorem regularHeatScheduledTube_surface_price {M l : ℝ} (hl : 0 < l) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      {O : Set (Coeff S × ℝ)} (_hO : IsOpen O),
      let ψ := Function.uncurry (conformalTrace S)
      let A := fun p : Coeff S × ℝ => adm S p.1
      ContDiffOn ℝ 5 ψ O → ContDiffOn ℝ 5 A O → ContDiffOn ℝ 4 (curvatureTrace S) O →
      (∀ p ∈ O, 0 < ψ p) →
      ∀ {p : Coeff S × ℝ}, p ∈ O → l ≤ ψ p →
      max ‖p.2‖ (max ‖ψ p‖ (max ‖(fderiv ℝ ψ p) (0, 1)‖
        (max ‖curvatureTrace S p‖ ‖A p‖))) ≤ M →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ m, 1 ≤ m → m ≤ 5 → ‖iteratedFDeriv ℝ m ψ p‖ ≤ B) →
      (∀ m, 1 ≤ m → m ≤ 5 → ‖iteratedFDeriv ℝ m A p‖ ≤ B) →
      (∀ m, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m (curvatureTrace S) p‖ ≤ B) →
      (∀ m ≤ 5, ‖iteratedFDeriv ℝ m (equation (conformalTrace S)) p‖ ≤ (m ! : ℝ) * C * B ^ m) ∧
      (∀ m ≤ 4, ‖iteratedFDeriv ℝ m (area S) p‖ ≤ (m ! : ℝ) * C * B ^ m) := by
  let EqSpace := ℝ × ℝ × ℝ
  let AreaSpace := ℝ × ℝ × ℝ × ℝ
  let E (z : EqSpace) := z.1 * z.2.1 ^ 2 - 6 * z.2.2
  let H (z : AreaSpace) :=
    let R := z.1 * z.2.1 ^ 2
    let D := z.2.1 ^ 2 + 2 * z.1 * z.2.1 * z.2.2.1
    R / 2 * (1 - (D / z.2.1 ^ 2)^2 + (R * z.2.2.2 / z.2.1 ^ 4)^2)
  let U : Set AreaSpace := {z | 0 < z.2.1}
  let K : Set AreaSpace := closedBall 0 M ∩ {z | l ≤ z.2.1}
  have hU : IsOpen U := isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Ici.preimage (continuous_fst.comp continuous_snd))
  have hKU : K ⊆ U := fun _ hz => hl.trans_le hz.2
  have hE : ContDiff ℝ 5 E :=
    (contDiff_fst.mul (contDiff_snd.fst.pow 2)).sub (contDiff_const.mul contDiff_snd.snd)
  have hH : ContDiffOn ℝ 4 H U := by
    have hR : ContDiff ℝ 4 (fun z : AreaSpace => z.1 * z.2.1 ^ 2) :=
      contDiff_fst.mul (contDiff_snd.fst.pow 2)
    have hD : ContDiff ℝ 4 (fun z : AreaSpace => z.2.1 ^ 2 + 2 * z.1 * z.2.1 * z.2.2.1) :=
      (contDiff_snd.fst.pow 2).add
        (((contDiff_const.mul contDiff_fst).mul contDiff_snd.fst).mul contDiff_snd.snd.fst)
    have hInv (m : ℕ) (z : AreaSpace) (hz : z ∈ U) : z.2.1 ^ m ≠ 0 :=
      pow_ne_zero _ (show 0 < z.2.1 from hz).ne'
    exact (hR.contDiffOn.div_const 2).mul
      ((contDiffOn_const.sub ((hD.contDiffOn.div ((contDiff_snd.fst.pow 2).contDiffOn) (hInv 2)).pow 2)).add
        (((hR.mul contDiff_snd.snd.snd).contDiffOn.div ((contDiff_snd.fst.pow 4).contDiffOn) (hInv 4)).pow 2))
  obtain ⟨CE, hCE, hEBound⟩ := scheduledTube_compact_outer_price isOpen_univ
    (isCompact_closedBall (0 : EqSpace) M) (subset_univ _) hE.contDiffOn
  obtain ⟨CH, hCH, hHBound⟩ := scheduledTube_compact_outer_price hU hK hKU hH
  let C := max CE CH
  refine ⟨C, hCE.trans (le_max_left _ _), ?_⟩
  intro s j S O hO ψ A hψ hA hCurv hPos p hp hLower hVal B hB hψJet hAJet hCurvJet
  let F := Coeff S × ℝ
  let V (z : F) := fderiv ℝ ψ z (0, 1)
  let e (z : F) : EqSpace := (z.2, ψ z, A z)
  let h (z : F) : AreaSpace := (z.2, ψ z, V z, curvatureTrace S z)
  have hDψ : ContDiffOn ℝ 4 (fderiv ℝ ψ) O := fun z hz =>
    ((hψ.contDiffAt (hO.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hV : ContDiffOn ℝ 4 V O := hDψ.clm_apply contDiffOn_const
  have hDeriv (m : ℕ) (hm : 1 ≤ m) (h₄ : m ≤ 4) : ‖iteratedFDeriv ℝ m V p‖ ≤ B := by
    have h :=
      norm_iteratedFDeriv_clm_apply_const (c := ((0, 1) : F))
        (hDψ.contDiffAt (hO.mem_nhds hp)) (by exact_mod_cast h₄)
    rw [norm_iteratedFDeriv_fderiv] at h
    have hPrice := hψJet (m + 1) (by omega) (by omega)
    exact h.trans (by simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, one_mul] using hPrice)
  have hR (m : ℕ) (hm : 1 ≤ m) :
      ‖iteratedFDeriv ℝ m (fun z : F => z.2) p‖ ≤ B := by
    let snd := ContinuousLinearMap.snd ℝ (Coeff S) ℝ
    have hNorm : ‖iteratedFDeriv ℝ m snd p‖ ≤ 1 := by
      rcases m with _ | _ | m
      · omega
      · rw [norm_iteratedFDeriv_one, snd.fderiv]
        exact ContinuousLinearMap.norm_snd_le _ _ _
      · rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ snd = fun _ => snd from funext fun _ => snd.fderiv,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
        simp
    exact hNorm.trans hB
  have he : ContDiffOn ℝ 5 e O := contDiffOn_snd.prodMk (hψ.prodMk hA)
  have hψ₄ : ContDiffOn ℝ 4 ψ O := hψ.of_le (by norm_num)
  have hh : ContDiffOn ℝ 4 h O := contDiffOn_snd.prodMk (hψ₄.prodMk (hV.prodMk hCurv))
  have hMap : MapsTo h O U := fun z hz => hPos z hz
  simp only [max_le_iff] at hVal
  have hEK : e p ∈ closedBall 0 M := by
    apply mem_closedBall_zero_iff.mpr
    change max ‖p.2‖ (max ‖ψ p‖ ‖A p‖) ≤ M
    exact max_le hVal.1 (max_le hVal.2.1 hVal.2.2.2.2)
  have hHK : h p ∈ K := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hLower⟩
    change max ‖p.2‖ (max ‖ψ p‖ (max ‖V p‖ ‖curvatureTrace S p‖)) ≤ M
    exact max_le hVal.1 (max_le hVal.2.1 (max_le hVal.2.2.1 hVal.2.2.2.1))
  have hAreaEq : area S =ᶠ[𝓝 p] H ∘ h := by
    filter_upwards [hO.mem_nhds hp] with z hz
    have hψr : HasDerivAt (conformalTrace S z.1) (V z) z.2 := by
      have h := (hψ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
      change HasDerivAt (ψ ∘ fun r => (z.1, r)) (V z) z.2
      simpa only [V, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, one_smul] using
        ((h.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).hasDerivAt)
    have hRadius :
        deriv (areaRadius (conformalTrace S z.1)) z.2 = ψ z ^ 2 + 2 * z.2 * ψ z * V z := by
      change deriv (id * conformalTrace S z.1 ^ 2) z.2 = _
      rw [((hasDerivAt_id z.2).mul (hψr.pow 2)).deriv]
      norm_num [Pi.pow_apply, ψ, Function.uncurry]
      ring
    unfold area areaMass
    rw [hRadius]
    rfl
  constructor
  · intro m hm
    change ‖iteratedFDeriv ℝ m (E ∘ e) p‖ ≤ _
    apply scheduledTube_comp_jet_le hO isOpen_univ (hE.of_le (by exact_mod_cast hm)).contDiffOn
      (he.of_le (by exact_mod_cast hm)) (fun _ _ => mem_univ _) hp
    · exact fun i hi => (hEBound i (hi.trans hm) _ hEK).trans (le_max_left _ _)
    · intro i hi hi'
      have hi₅ := hi'.trans hm
      have hAt : ∀ {f : F → ℝ}, ContDiffOn ℝ 5 f O → ContDiffAt ℝ i f p :=
        fun hf => (hf.contDiffAt (hO.mem_nhds hp)).of_le (by exact_mod_cast hi₅)
      refine (scheduledTube_prod_jet_le contDiffAt_snd ((hAt hψ).prodMk (hAt hA))
        (hR i hi) ?_).trans (le_self_pow₀ hB (by omega))
      exact scheduledTube_prod_jet_le (hAt hψ) (hAt hA) (hψJet i hi hi₅) (hAJet i hi hi₅)
  · intro m hm
    rw [(hAreaEq.iteratedFDeriv ℝ m).eq_of_nhds]
    apply scheduledTube_comp_jet_le hO hU (hH.of_le (by exact_mod_cast hm))
      (hh.of_le (by exact_mod_cast hm)) hMap hp
    · exact fun i hi => (hHBound i (hi.trans hm) _ hHK).trans (le_max_right _ _)
    · intro i hi hi'
      have hi₄ := hi'.trans hm
      have hAt : ∀ {f : F → ℝ}, ContDiffOn ℝ 4 f O → ContDiffAt ℝ i f p :=
        fun hf => (hf.contDiffAt (hO.mem_nhds hp)).of_le (by exact_mod_cast hi₄)
      refine (scheduledTube_prod_jet_le contDiffAt_snd ((hAt hψ₄).prodMk ((hAt hV).prodMk (hAt hCurv)))
        (hR i hi) ?_).trans (le_self_pow₀ hB (by omega))
      exact scheduledTube_prod_jet_le (hAt hψ₄) ((hAt hV).prodMk (hAt hCurv))
        (hψJet i hi (by omega))
        (scheduledTube_prod_jet_le (hAt hV) (hAt hCurv) (hDeriv i hi hi₄) (hCurvJet i hi hi₄))

end QG.Scalar.Fields
