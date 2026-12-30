import QG.Boson.PhaseLimit

/-! Addition and deterministic translation of Wick phases. A finite
cylinder sees the orthogonal projection of the shift. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Boson.WickForm
open ScalarModel Recognition

variable {H : Hilbert} (S : Sectors H) (b : WhiteBasis) (P Q R : WickForm)

private def diffB {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E →L[ℝ] ℝ) := A - B

private theorem diffB_apply (B C : WhiteBilinear) (x y : realFrameSpace) :
    diffB B C x y = B x y - C x y := rfl

def sub : WickForm where
  B := diffB P.B Q.B
  L := P.L - Q.L
  r := P.r - Q.r
  symm x y := by simp only [diffB_apply, P.symm x y, Q.symm x y]
  hs b := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      (((P.hs b).add (Q.hs b)).mul_left 2)
    simp only [diffB_apply]
    nlinarith [sq_nonneg (P.B (b i.1) (b i.2) + Q.B (b i.1) (b i.2))]

theorem poly_sub {n : ℕ} (a : Fin n → ℝ) :
    (P.sub Q).poly b n a = P.poly b n a - Q.poly b n a := by
  simp only [poly_eq, sub, diffB_apply, sub_apply, Finset.sum_sub_distrib]
  ring

theorem action_add (he : ∀ n a, R.poly b n a = P.poly b n a + Q.poly b n a)
    (t : ℝ) (v : H.E) :
    P.action S b t (Q.action S b t v) = R.action S b t v := by
  refine tendsto_nhds_unique ((unitary_tendsto_apply (P.tendsto S b t) (Q.tendsto S b t v)).congr ?_)
    (R.tendsto S b t v)
  intro n
  unfold step
  rw [S.cylinder_mul, S.cylinder_apply, S.cylinder_apply]
  have h : P.poly b n + Q.poly b n = R.poly b n := funext fun a => (he n a).symm
  rw [h]

theorem action_vac_dist (t : ℝ) :
    dist (P.action S b t S.vac) (Q.action S b t S.vac) ≤ Real.sqrt ((P.sub Q).moment b) * |t| := by
  have he := Q.action_add S b (P.sub Q) P (fun n a => by rw [poly_sub]; ring) t S.vac
  rw [← he, LinearIsometryEquiv.dist_map, dist_eq_norm]
  exact (P.sub Q).vac_bound S b t

theorem action_tendsto {ι : Type} {l : Filter ι} {A : ι → WickForm}
    (ha : Tendsto (fun i => ((A i).sub P).moment b) l (𝓝 0)) (t : ℝ) (v : H.E) :
    Tendsto (fun i => (A i).action S b t v) l (𝓝 (P.action S b t v)) := by
  apply unitary_tendsto_of_total S.M_total
  intro u
  rw [tendsto_iff_dist_tendsto_zero]
  have he := ha.sqrt.mul_const |t|
  rw [Real.sqrt_zero, zero_mul] at he
  apply squeeze_zero (fun _ => dist_nonneg) _ he
  intro i
  rw [action_M, action_M, LinearIsometryEquiv.dist_map]
  exact (A i).action_vac_dist S b P t

theorem step_vac_dist (t : ℝ) (n : ℕ) :
    dist (P.step S b t n S.vac) (Q.step S b t n S.vac) ^ 2 ≤
      t^2 * (P.sub Q).moment b := by
  have hm := ((P.sub Q).mem b n).integrable_sq
  have he := (P.sub Q).bound b n
  simp_rw [poly_sub] at hm he
  exact (S.cylinder_dist b (P.measurable b n) (Q.measurable b n) hm t).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem step_tendsto {A : ℕ → WickForm}
    (ha : Tendsto (fun i => ((A i).sub P).moment b) atTop (𝓝 0)) (t : ℝ) (v : H.E) :
    Tendsto (fun i => (A i).step S b t i v) atTop (𝓝 (P.action S b t v)) := by
  apply unitary_tendsto_of_total S.M_total
  intro u
  have hd : Tendsto (fun n => dist ((A n).step S b t n S.vac) (P.step S b t n S.vac)) atTop (𝓝 0) := by
    have ht := (ha.const_mul (t^2)).sqrt
    rw [mul_zero, Real.sqrt_zero] at ht
    apply squeeze_zero (fun _ => dist_nonneg) _ ht
    intro n
    exact Real.le_sqrt_of_sq_le ((A n).step_vac_dist S b P t n)
  have hv := (P.tendsto S b t S.vac).congr_dist (f₂ := fun n => (A n).step S b t n S.vac)
    (by simpa only [dist_comm] using hd)
  simp_rw [step_M, action_M]
  exact ((S.M u).continuous.tendsto _).comp hv

private theorem linear_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) {u : E} {p : ℕ → E}
    (h : Tendsto p atTop (𝓝 u)) :
    Tendsto (fun i => ‖(L + (2 : ℝ) • B (p i)) - (L + (2 : ℝ) • B u)‖ ^ 2) atTop (𝓝 0) := by
  have hc : Continuous fun v => L + (2 : ℝ) • B v :=
    continuous_const.add (B.continuous.const_smul (2 : ℝ))
  have he := tendsto_iff_dist_tendsto_zero.mp ((hc.tendsto u).comp h)
  simpa only [Function.comp_def, dist_eq_norm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] using he.pow 2

set_option maxHeartbeats 650000 in
theorem translated_tendsto (u : realFrameSpace) :
    Tendsto (fun n => ((P.translated (project b n u)).sub (P.translated u)).moment b)
      atTop (𝓝 0) := by
  have hl := linear_tendsto P.L P.B (project_tendsto b u)
  have hr : Continuous (fun v => (P.translated v).r) :=
    (continuous_const.add P.L.continuous).add (P.B.continuous.clm_apply continuous_id)
  have ht := (((hr.tendsto u).comp (project_tendsto b u)).sub_const (P.translated u).r).pow 2
  have h := hl.add ht
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  simp only [moment, matrix, sub, diffB_apply, translated, sub_self, zero_pow (by decide : 2 ≠ 0),
    tsum_zero, mul_zero, zero_add]
  exact h

theorem action_translate {f : Amp} (hf : Amplitude f) (t : ℝ) (v : H.E) :
    P.action S b t (S.displacement f v) =
      S.displacement f ((P.translated (shift f)).action S b t v) := by
  have ht := (P.translated (shift f)).step_tendsto S b
    (A := fun n => P.translated (project b n (shift f))) (P.translated_tendsto b _) t v
  refine tendsto_nhds_unique ((P.tendsto S b t (S.displacement f v)).congr ?_)
    (((S.displacement f).continuous.tendsto _).comp ht)
  intro n
  change P.step S b t n (S.displacement f v) = S.displacement f
    ((P.translated (project b n (shift f))).step S b t n v)
  rw [step, step, S.cylinder_apply, S.cylinder_apply,
    S.joint_translate b hf (bb_comp (waveBB t) (P.measurable b n))]
  simp only [Function.comp_def, poly_translate]

end QG.Boson.WickForm
