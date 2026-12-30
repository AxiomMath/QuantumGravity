import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeAnnular
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior

/-! The first fixed-carrier pointwise decay estimate for the original Newton entrance. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private cutoff_eqOnJets from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNestedCutoff
open private cutoff_value_L4_le_ball from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior

set_option maxHeartbeats 1300000

private theorem unit_ball_shell {z x : Space3} (hz : (3 / 4 : ℝ) ≤ ‖z‖) (hx : x ∈ closedBall z (1 / 4)) :
    (1 / 2 : ℝ) ≤ ‖x‖ := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have h := norm_add_le (z-x) x
  rw [sub_add_cancel, norm_sub_rev z x] at h
  linarith

private theorem CarrierEntranceSlice.small_auxiliary_far
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Space3, R < ‖x‖ → ∀ j, ‖auxiliarySlot (a t) j x‖ ≤ ε := by
  have hend (j : AuxiliarySlot) :
      Tendsto (auxiliarySlot (a t) j) (Bornology.cobounded Space3) (𝓝 0) :=
    ((E.slice t).regular _ (auxiliarySlot_mem _ j)).2.1
  have h (j : AuxiliarySlot) : ∀ᶠ x : Space3 in Bornology.cobounded Space3, ‖auxiliarySlot (a t) j x‖ ≤ ε := by
    filter_upwards [(hend j).eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  have hAll := eventually_all.mpr h
  rw [Metric.cobounded_eq_cocompact] at hAll
  obtain ⟨R,hR⟩ := (mem_cocompact_iff_closedBall_compl_subset (0 : Space3)).mp hAll
  refine ⟨max 0 R, le_max_left _ _, fun x hx => hR ?_⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  exact (le_max_right 0 R).trans_lt hx

private theorem CarrierEntranceSlice.dilatedBallValueL4
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), 0 < r →
      auxiliaryBallValueL4 (dilatedAux (a t) r) z ≤ C * r ^ (-1 / 2 : ℝ) := by
  let f (j : AuxiliarySlot) := auxiliarySlot (a t) j
  let W := volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 12 : ℝ)
  let P (j : AuxiliarySlot) := (W * eLpNorm (f j) 6 volume).toReal
  have hW : W < (⊤ : ℝ≥0∞) := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (isCompact_closedBall (0 : Space3) (1 / 4)).measure_lt_top.ne
  refine ⟨∑ j, P j, Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun r z hr => ?_⟩
  unfold auxiliaryBallValueL4
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hReg := (E.slice t).regular (f j) (auxiliarySlot_mem _ j)
  have hf : Continuous (f j) := hReg.1.continuous
  have e : auxiliarySlot (dilatedAux (a t) r) j = fun x => f j (r • x) :=
    funext (auxiliarySlot_dilatedAux _ _ _)
  have hBall := annular_eLpNorm_four hf (closedBall z (1 / 4)) hr
  rw [(volume : Measure Space3).addHaar_closedBall_center z] at hBall
  change _ ≤ ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * (W * eLpNorm (f j) 6 volume) at hBall
  have hFinite : ENNReal.ofReal (r ^ (-1 / 2 : ℝ)) * (W * eLpNorm (f j) 6 volume) < (⊤ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hW hReg.2.2.2.eLpNorm_lt_top)
  dsimp only [P]
  rw [e, ← toReal_eLpNorm, mul_comm, ← ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hFinite.ne hBall

/-- The rescaled Hessian inherits the annular value decay down to
inverse distance, since the fixed-carrier free remainder is faster. -/
private theorem CarrierEntranceSlice.annular_hessian_L4_of_ballValue
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    {p Rval Cval : ℝ} (hp : -1 ≤ p) (hRval : 1 ≤ Rval) (hCval : 0 ≤ Cval)
    (hVal : ∀ (r : ℝ) (z : Space3), Rval ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryBallValueL4 (dilatedAux (a t) r) z ≤ Cval * r ^ p) :
    ∃ R C : ℝ, Rval ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux (a t) r)) ≤ C * r ^ p := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := CarrierEntranceSlice.annularLoad_bound c
  obtain ⟨μ,C,hμ,hC,hInterior⟩ := exists_entranceBall_hessian_L4 c (A := 2 * K) (by positivity)
  obtain ⟨B₀,hB₀,hSource⟩ := hLoad E hu (η := 1 / 2) (by norm_num) 1
  let M := min (min μ (δ / 2)) 1
  have hM : 0 < M := lt_min (lt_min hμ (by positivity)) zero_lt_one
  have hMμ : M ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hMδ : M < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hM₁ : M ≤ 1 := min_le_right _ _
  obtain ⟨T,hT,hFar⟩ := E.small_auxiliary_far t (ε := M / 2) (by positivity)
  let R := max Rval (max (2*T+1) (2*B₀/M))
  refine ⟨R,C * (Cval + 2 * B₀),le_max_left _ _,by positivity,fun r z hr hz => ?_⟩
  have hrVal : Rval ≤ r := (le_max_left _ _).trans hr
  have hr₁ : 1 ≤ r := hRval.trans hrVal
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hTr : 2*T+1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hFr : 2*B₀/M ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  let F := B₀/r
  have hF : 0 ≤ F := div_nonneg hB₀ hr₀.le
  have hFM : F ≤ M / 2 := by
    dsimp [F]
    apply (div_le_iff₀ hr₀).mpr
    have h := (div_le_iff₀ hM).mp hFr
    nlinarith only [h]
  have hF₁ : F ≤ 1 := by linarith only [hFM, hM₁]
  let b := dilatedAux (a t) r
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) := by
    rw [show auxiliarySlot b j = fun x => auxiliarySlot (a t) j (r • x) from
      funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (show ContDiff ℝ ∞ (fun x : Space3 => r • x) from contDiff_id.const_smul r)
  have hSup (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1 / 4)) :
      ‖auxiliarySlot b j x‖ ≤ M / 2 := by
    have hxn : 1 / 2 ≤ ‖x‖ := unit_ball_shell hz hx
    have hf : T < ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le]
      exact (show T < r / 2 by linarith).trans_le (by nlinarith [mul_le_mul_of_nonneg_left hxn hr₀.le])
    change ‖auxiliarySlot (dilatedAux (a t) r) j x‖ ≤ M / 2
    rw [auxiliarySlot_dilatedAux]
    exact hFar (r • x) hf j
  have hBounds (j : AuxiliarySlot) (x : Space3) (hx : x ∈ closedBall z (1 / 4)) :
      ‖divergence (fun i p => physicalVacuumFlux c b p i j) x‖ ≤ (2 * K) *
        ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot b l.1) l.2 x‖) ^ 2 +
         M * (∑ l : (AuxiliarySlot × Axis) × Axis,
          ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖) + 2 * F) := by
    let G := ∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot b l.1) l.2 x‖
    let H := ∑ l : (AuxiliarySlot × Axis) × Axis,
      ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖
    have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hGrad (j : AuxiliarySlot) (k : Axis) : ‖partialD (auxiliarySlot b j) k x‖ ≤ G :=
      Finset.single_le_sum (f := fun l => ‖partialD (auxiliarySlot b l.1) l.2 x‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ (j,k))
    have hHess (j : AuxiliarySlot) (i k : Axis) :
        ‖partialD (partialD (auxiliarySlot b j) k) i x‖ ≤ H :=
      Finset.single_le_sum (f := fun l => ‖partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2 x‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ ((j,k),i))
    have hs : M / 2 + B₀ / r ^ 1 < δ := by rw [pow_one]; change M / 2 + F < δ; linarith
    have h := hSource t r x hr₀ (unit_ball_shell hz hx) (V := M/2) (div_nonneg hM.le (by norm_num)) hG hH hs
      (fun l => hSup l x hx) hGrad hHess j
    rw [pow_one] at h
    change _ ≤ K * ((G + F) ^ 2 + (M/2 + F) * (H + F)) at h
    refine h.trans ?_
    have h₁ : (G + F) ^ 2 ≤ 2 * G ^ 2 + 2 * F := by
      nlinarith [sq_nonneg (G-F), mul_le_mul_of_nonneg_left hF₁ hF]
    have h₂ : (M/2 + F) * (H + F) ≤ M * H + F := by
      calc
        _ ≤ M * (H + F) :=
          mul_le_mul_of_nonneg_right (by linarith only [hFM]) (add_nonneg hH hF)
        _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left hF hM₁)
    change _ ≤ (2 * K) * (G ^ 2 + M * H + 2 * F)
    have h₃ := add_le_add h₁ h₂
    have h₄ := mul_le_mul_of_nonneg_left h₃ hK.le
    nlinarith [mul_nonneg hK.le (mul_nonneg hM.le hH), mul_nonneg hK.le hF]
  have h := hInterior hb z hM.le hMμ (show 0 ≤ 2 * F by positivity)
    (fun j x hx => (hSup j x hx).trans (by linarith [hM.le])) hBounds
  have hFpow : F ≤ B₀ * r ^ p := by
    dsimp [F]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hp) hB₀
  refine h.trans ?_
  calc
    _ ≤ C * (Cval * r ^ p + 2 * (B₀ * r ^ p)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hVal r z hrVal hz)
        (mul_le_mul_of_nonneg_left hFpow (by norm_num))) hC.le
    _ = _ := by ring

/-- At each fixed phase of the original entrance, the rescaled auxiliary
Hessian has (O(r^{-1/2})) (L^4) cost near every point on the unit sphere. -/
theorem CarrierEntranceSlice.annular_hessian_L4
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux (a t) r)) ≤
        C * r ^ (-1 / 2 : ℝ) := by
  obtain ⟨C,hC,hVal⟩ := E.dilatedBallValueL4 t
  exact E.annular_hessian_L4_of_ballValue hu t ha (p := -1 / 2) (Rval := 1) (by norm_num) le_rfl hC
    (fun r z hr _ => hVal r z (zero_lt_one.trans_le hr))

private theorem morrey_ball_le_global_norm {f : Function3} (hf : MemLp f 4 volume)
    (z : Space3) : (eLpNorm f 4 (volume.restrict (ball z 1))).toReal ≤ lpNorm f 4 volume := by
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem morrey_global_of_L4 {K P : ℝ} (hK : 0 ≤ K)
    (hMorrey : ∀ (f : Function3), ContDiff ℝ 1 f →
      ∀ (x : Space3) (r : ℝ), 0 < r →
        ‖f x‖ ≤ K *
          (r ^ (-3 / 4 : ℝ) * (eLpNorm f 4 (volume.restrict (ball x r))).toReal +
            r ^ (1 / 4 : ℝ) *
              ∑ i : Axis, (eLpNorm (partialD f i) 4 (volume.restrict (ball x r))).toReal))
    (z : Space3) (g : Function3) (hg : ContDiff ℝ 1 g) (hg₀ : MemLp g 4 volume)
    (hg₁ : ∀ k, MemLp (partialD g k) 4 volume)
    (hb₀ : lpNorm g 4 volume ≤ P) (hb₁ : ∀ k, lpNorm (partialD g k) 4 volume ≤ P) :
    ‖g z‖ ≤ (4 * K) * P := by
  have h := hMorrey g hg z 1 zero_lt_one
  simp only [Real.one_rpow, one_mul] at h
  have hs : ∑ k : Axis, (eLpNorm (partialD g k) 4 (volume.restrict (ball z 1))).toReal ≤ 3 * P := by
    calc
      _ ≤ ∑ _ : Axis, P := Finset.sum_le_sum fun k _ => (morrey_ball_le_global_norm (hg₁ k) z).trans (hb₁ k)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by decide, Nat.cast_ofNat]
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add ((morrey_ball_le_global_norm hg₀ z).trans hb₀)
    hs) hK).trans_eq (by ring))

private theorem compact_pointwise_of_L4 {K : ℝ} (hK : 0 ≤ K)
    (hMorrey : ∀ (f : Function3), ContDiff ℝ 1 f →
      ∀ (x : Space3) (r : ℝ), 0 < r →
        ‖f x‖ ≤ K *
          (r ^ (-3 / 4 : ℝ) * (eLpNorm f 4 (volume.restrict (ball x r))).toReal +
            r ^ (1 / 4 : ℝ) *
              ∑ i : Axis, (eLpNorm (partialD f i) 4 (volume.restrict (ball x r))).toReal))
    {f : Function3} (hf : ContDiff ℝ 2 f) (hfK : HasCompactSupport f)
    (z : Space3) {V H : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hv : lpNorm f 4 volume ≤ V)
    (hh : ∀ i k, lpNorm (partialD (partialD f k) i) 4 volume ≤ H) :
    ‖f z‖ ≤ (4 * K) * (V + H) ∧
      ∀ i, ‖partialD f i z‖ ≤ (4 * K) * (V + H) := by
  have hfd (i : Axis) : ContDiff ℝ 1 (partialD f i) := partialD_smooth (m := 1) hf i
  have hfdK (i : Axis) : HasCompactSupport (partialD f i) := hfK.fderiv_apply ℝ (axis i)
  have hfdm (i : Axis) : MemLp (partialD f i) 4 volume :=
    (hfd i).continuous.memLp_of_hasCompactSupport (hfdK i)
  have hfddm (i k : Axis) : MemLp (partialD (partialD f k) i) 4 volume :=
    (partialD_continuous (hfd k) i).memLp_of_hasCompactSupport ((hfdK k).fderiv_apply ℝ (axis i))
  have hd (i : Axis) : lpNorm (partialD f i) 4 volume ≤ V + H := by
    have h := compact_partialD_lpNorm_four_interpolate hf hfK i (ε := 1) zero_lt_one
    simp only [one_mul, mul_one] at h
    have hc : 3 / (4 : ℝ) * lpNorm f 4 volume ≤ V :=
      (mul_le_of_le_one_left lpNorm_nonneg (by norm_num)).trans hv
    exact h.trans ((add_le_add (hh i i) hc).trans_eq (add_comm H V))
  have hvP : lpNorm f 4 volume ≤ V + H := hv.trans (le_add_of_nonneg_right hH)
  have hhP (i k : Axis) : lpNorm (partialD (partialD f k) i) 4 volume ≤ V + H :=
    (hh i k).trans (le_add_of_nonneg_left hV)
  exact ⟨morrey_global_of_L4 hK hMorrey z f (hf.of_le (by decide))
    (hf.continuous.memLp_of_hasCompactSupport hfK) hfdm hvP hd,
    fun i => morrey_global_of_L4 hK hMorrey z (partialD f i) (hfd i) (hfdm i)
      (fun k => hfddm k i) (hd i) (fun k => hhP k i)⟩

private theorem cutoff_pointwise_of_L4 {K : ℝ} (hK : 0 ≤ K)
    (hMorrey : ∀ (f : Function3), ContDiff ℝ 1 f →
      ∀ (x : Space3) (r : ℝ), 0 < r →
        ‖f x‖ ≤ K *
          (r ^ (-3 / 4 : ℝ) * (eLpNorm f 4 (volume.restrict (ball x r))).toReal +
            r ^ (1 / 4 : ℝ) *
              ∑ i : Axis, (eLpNorm (partialD f i) 4 (volume.restrict (ball x r))).toReal))
    {χ : Function3} (hχ : ContDiff ℝ 2 χ) (hχK : HasCompactSupport χ)
    (a : Aux) (z : Space3) (he : χ =ᶠ[𝓝 z] 1)
    (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) (j : AuxiliarySlot) :
    let b := cutAux χ a
    let P := auxiliaryValueL4 b + auxiliaryHessianL4 b
    ‖auxiliarySlot a j z‖ ≤ (4 * K) * P ∧
      ∀ i, ‖partialD (auxiliarySlot a j) i z‖ ≤ (4 * K) * P := by
  let b := cutAux χ a
  let f := auxiliarySlot b j
  let V := auxiliaryValueL4 b
  let H := auxiliaryHessianL4 b
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (auxiliarySlot (cutAux χ a) j)
    rw [auxiliarySlot_cutAux]
    exact hχ.mul (ha j)
  have hfK : HasCompactSupport f := by
    change HasCompactSupport (auxiliarySlot (cutAux χ a) j)
    rw [auxiliarySlot_cutAux]
    exact hχK.mul_right
  have hv : lpNorm f 4 volume ≤ V :=
    Finset.single_le_sum (f := fun k => lpNorm (auxiliarySlot b k) 4 volume)
      (fun _ _ => lpNorm_nonneg) (Finset.mem_univ j)
  have hh (i k : Axis) : lpNorm (partialD (partialD f k) i) 4 volume ≤ H := by
    let g (l : (AuxiliarySlot × Axis) × Axis) :=
      lpNorm (partialD (partialD (auxiliarySlot b l.1.1) l.1.2) l.2) 4 volume
    let l : (AuxiliarySlot × Axis) × Axis := ((j,k),i)
    have hle : g l ≤ ∑ p, g p :=
      Finset.single_le_sum (f := g) (fun _ _ => lpNorm_nonneg) (Finset.mem_univ l)
    exact hle
  obtain ⟨hValue,hDeriv,_⟩ := cutoff_eqOnJets (ψ := χ) a he j
  obtain ⟨hval,hder⟩ := compact_pointwise_of_L4 hK hMorrey hf hfK z hV hH hv hh
  change ‖auxiliarySlot a j z‖ ≤ (4 * K) * (V + H) ∧
    ∀ i, ‖partialD (auxiliarySlot a j) i z‖ ≤ (4 * K) * (V + H)
  refine ⟨?_, fun i => ?_⟩
  · calc
      _ = ‖auxiliarySlot (cutAux χ a) j z‖ := congrArg norm hValue.symm
      _ ≤ _ := hval
  · calc
      _ = ‖partialD (auxiliarySlot (cutAux χ a) j) i z‖ := congrArg norm (hDeriv i).symm
      _ ≤ _ := hder i

/-- Morrey on the core of the first cutoff yields the pointwise value
and first gradient from the local auxiliary (W^{2,4}) estimate. -/
private theorem exists_cutoff_pointwise_of_L4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Aux) (z : Space3),
      (∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) → ∀ j,
      let b := cutAux (entranceBallCutoff z 0) a
      let P := auxiliaryValueL4 b + auxiliaryHessianL4 b
      ‖auxiliarySlot a j z‖ ≤ C * P ∧ ∀ i, ‖partialD (auxiliarySlot a j) i z‖ ≤ C * P := by
  obtain ⟨K,hK,hMorrey⟩ := exists_morrey_ball_constant
  refine ⟨4 * K, by positivity, fun a z ha j => ?_⟩
  have he : entranceBallCutoff z 0 =ᶠ[𝓝 z] 1 := by
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : 0 < (1 / 8 : ℝ))] with x hx
    exact entranceBallCutoff_zero_eq_one z hx
  exact cutoff_pointwise_of_L4 hK.le hMorrey
    ((entranceBallCutoff_smooth z 0).of_le (by simp)) (entranceBallCutoff_compact z 0) a z he ha j

private theorem CarrierEntranceSlice.spatial_decay_of_ballValue
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    {p Rval V : ℝ} (hp : -1 ≤ p) (hRval : 1 ≤ Rval) (hV : 0 ≤ V)
    (hVal : ∀ (r : ℝ) (z : Space3), Rval ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryBallValueL4 (dilatedAux (a t) r) z ≤ V * r ^ p) :
    ∃ R C : ℝ, Rval ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ C * ‖x‖ ^ p ∧
        ∀ i, ‖partialD (auxiliarySlot (a t) j) i x‖ ≤ C * ‖x‖ ^ (p - 1) := by
  obtain ⟨R,H,hR,hH,hHess⟩ := E.annular_hessian_L4_of_ballValue hu t ha hp hRval hV hVal
  obtain ⟨C,hC,hMorrey⟩ := exists_cutoff_pointwise_of_L4
  refine ⟨R,C * (V+H),hR,by positivity,fun x hx j => ?_⟩
  let r := ‖x‖
  let z := r⁻¹ • x
  have hr : 0 < r := zero_lt_one.trans_le (hRval.trans (hR.trans hx))
  have hz : ‖z‖ = 1 := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hxz : r • z = x := by dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let b := dilatedAux (a t) r
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot b j) := by
    rw [show auxiliarySlot b j = fun y => auxiliarySlot (a t) j (r • y) from
      funext (auxiliarySlot_dilatedAux _ _ _)]
    exact ((ha j).of_le (by simp)).comp (show ContDiff ℝ 2 (fun y : Space3 => r • y) from contDiff_id.const_smul r)
  obtain ⟨hm₀,hm₁⟩ := hMorrey b z hb j
  have hUpper : C * (auxiliaryValueL4 (cutAux (entranceBallCutoff z 0) b) +
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) b)) ≤ C * (V+H) * r ^ p :=
    (mul_le_mul_of_nonneg_left (add_le_add
      ((cutoff_value_L4_le_ball b (fun j => (hb j).continuous) z 0).trans (hVal r z (hR.trans hx) (by rw [hz]; norm_num)))
      (hHess r z hx (by rw [hz]; norm_num))) hC.le).trans_eq (by ring)
  refine ⟨?_,fun i => ?_⟩
  · have hm := hm₀.trans hUpper
    change ‖auxiliarySlot (dilatedAux (a t) r) j z‖ ≤ _ at hm
    rw [auxiliarySlot_dilatedAux, hxz] at hm
    exact hm
  · have hm := (hm₁ i).trans hUpper
    change ‖partialD (auxiliarySlot (dilatedAux (a t) r) j) i z‖ ≤ _ at hm
    rw [show auxiliarySlot (dilatedAux (a t) r) j = fun y => auxiliarySlot (a t) j (r • y) from
      funext (auxiliarySlot_dilatedAux _ _ _),
      partialD_spatialDilate ((ha j).of_le (by simp)), Pi.smul_apply, smul_eq_mul, hxz, norm_mul,
      Real.norm_of_nonneg hr.le] at hm
    change _ ≤ C * (V + H) * r ^ (p - 1)
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ C * (V+H) * r ^ p := hm
      _ = _ := by
        rw [mul_left_comm r]
        congr 1
        calc
          _ = r ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]

/-- At each fixed carrier, frequency and phase, the original auxiliary
values and their spatial first derivatives decay at least as (r^{-1/2})
and (r^{-3/2}). The constants are uniform over the spatial end. -/
theorem CarrierEntranceSlice.first_spatial_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ C * ‖x‖ ^ (-1 / 2 : ℝ) ∧
        ∀ i, ‖partialD (auxiliarySlot (a t) j) i x‖ ≤ C * ‖x‖ ^ (-3 / 2 : ℝ) := by
  obtain ⟨C,hC,hVal⟩ := E.dilatedBallValueL4 t
  have h := E.spatial_decay_of_ballValue hu t ha (p := -1 / 2) (Rval := 1) (by norm_num) le_rfl hC
    (fun r z hr _ => hVal r z (zero_lt_one.trans_le hr))
  rwa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] at h

private theorem dilatedBallValueL4_of_value
    {a : Aux} (ha : ∀ j, Continuous (auxiliarySlot a j)) {R₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hVal : ∀ (x : Space3), R₀ ≤ ‖x‖ → ∀ j, ‖auxiliarySlot a j x‖ ≤ C₀ / ‖x‖) :
    ∃ R V : ℝ, 1 ≤ R ∧ 0 ≤ V ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryBallValueL4 (dilatedAux a r) z ≤ V * r ^ (-1 : ℝ) := by
  let R₁ : ℝ := max 1 (2 * R₀)
  let W := volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 4 : ℝ)
  let V := ∑ _j : AuxiliarySlot, 2 * C₀ * W.toReal
  have hR₁ : 1 ≤ R₁ := le_max_left _ _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hW : W < (⊤ : ℝ≥0∞) := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (isCompact_closedBall (0 : Space3) (1 / 4)).measure_lt_top.ne
  have hb (r : ℝ) (z : Space3) (hr : R₁ ≤ r) (hz : (3 / 4 : ℝ) ≤ ‖z‖) :
      auxiliaryBallValueL4 (dilatedAux a r) z ≤ V * r ^ (-1 : ℝ) := by
    have hpos : 0 < r := zero_lt_one.trans_le (hR₁.trans hr)
    unfold auxiliaryBallValueL4
    dsimp only [V]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    let A := closedBall z (1 / 4)
    let f := auxiliarySlot (dilatedAux a r) j
    have he : f = fun x => auxiliarySlot a j (r • x) := funext (auxiliarySlot_dilatedAux _ _ _)
    have hf : Continuous f := by
      rw [he]
      exact (ha j).comp (by fun_prop : Continuous (fun x : Space3 => r • x))
    have hbound : ∀ᵐ x ∂volume.restrict A, ‖f x‖ ≤ 2 * C₀ / r := by
      filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := z) (ε := 1 / 4))] with x hx
      have hxnorm : r / 2 ≤ ‖r • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hpos.le, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using unit_ball_shell hz hx) hpos.le
      have hfar : R₀ ≤ ‖r • x‖ := by
        have hR := (le_max_right 1 (2 * R₀)).trans hr
        linarith
      rw [he]
      exact (hVal _ hfar j).trans ((div_le_div_of_nonneg_left hC₀ (half_pos hpos) hxnorm).trans_eq (by ring))
    have hNorm := eLpNorm_le_of_ae_bound (p := (4 : ℝ≥0∞)) hf.aestronglyMeasurable hbound
    rw [Measure.restrict_apply_univ, (volume : Measure Space3).addHaar_closedBall_center z] at hNorm
    norm_num only [ENNReal.toReal_ofNat] at hNorm
    change eLpNorm f 4 (volume.restrict A) ≤ W * ENNReal.ofReal (2 * C₀ / r) at hNorm
    rw [← toReal_eLpNorm]
    refine (ENNReal.toReal_mono (ENNReal.mul_lt_top hW ENNReal.ofReal_lt_top).ne hNorm).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.rpow_neg_one]
    ring
  exact ⟨R₁,V,hR₁,hV,hb⟩

/-- A fixed-phase inverse-distance value estimate improves the spatial first
derivatives to inverse-square decay for the same auxiliary graph. -/
theorem CarrierEntranceSlice.first_spatial_decay_of_value
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    {R₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hVal : ∀ (x : Space3), R₀ ≤ ‖x‖ → ∀ j, ‖auxiliarySlot (a t) j x‖ ≤ C₀ / ‖x‖) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ C / ‖x‖ ∧
        ∀ i, ‖partialD (auxiliarySlot (a t) j) i x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨R₁,V,hR₁,hV,hb⟩ := dilatedBallValueL4_of_value (fun j => (ha j).continuous) hC₀ hVal
  obtain ⟨R,C,hR,hC,h⟩ := E.spatial_decay_of_ballValue hu t ha (p := -1) le_rfl hR₁ hV hb
  refine ⟨R,C,hR₁.trans hR,hC,fun x hx j => ?_⟩
  simpa only [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (norm_nonneg x),
    Real.rpow_one, Real.rpow_two, div_eq_mul_inv] using h x hx j

/-- With the inverse-distance value price, the rescaled cutoff Hessian
has spatial Lebesgue L⁴ cost O(r⁻¹), uniformly over the unit sphere. -/
theorem CarrierEntranceSlice.annular_hessian_L4_of_value
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    {R₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hVal : ∀ (x : Space3), R₀ ≤ ‖x‖ → ∀ j, ‖auxiliarySlot (a t) j x‖ ≤ C₀ / ‖x‖) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → (3 / 4 : ℝ) ≤ ‖z‖ →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) (dilatedAux (a t) r)) ≤ C / r := by
  obtain ⟨R₁,V,hR₁,hV,hb⟩ := dilatedBallValueL4_of_value (fun j => (ha j).continuous) hC₀ hVal
  obtain ⟨R,C,hR,hC,h⟩ := E.annular_hessian_L4_of_ballValue hu t ha (p := -1) le_rfl hR₁ hV hb
  refine ⟨R,C,hR₁.trans hR,hC,fun r z hr hz => ?_⟩
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using h r z hr hz

end QG.Scalar.Geometry.AuxiliaryPrice
