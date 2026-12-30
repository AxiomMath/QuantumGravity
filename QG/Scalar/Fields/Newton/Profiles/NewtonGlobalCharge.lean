import QG.Scalar.Fields.Newton.Profiles.NewtonColourCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTaylor
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSpectral
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitThreshold
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Spectral.Continuous

/-! Bounded continuous colour charge multipliers on high-occupation columns. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Laboratory
open private affineFactor_eq affineTransition_smooth from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
open private boundedSmul from QG.Spectral.Continuous
open private spectralBounded_sum from QG.Scalar.Fields.Occupation.LocalizerSum

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def radialCharge (c : Constants) (B t r : ℝ) : ℝ :=
  if c.length * r ≤ (Real.sqrt B)⁻¹ then min ((c.length * r) ^ 2) (t ^ 2) else 0

private def chargePerturbation (e r : ℝ) : ℝ :=
  e * (r / (1 + r))

private def perturbedChargeLeg (c : Constants) (B t e : ℝ) (p : Space3) : ℝ :=
  radialCharge c B t ‖p‖ + chargePerturbation e ‖p‖

private theorem perturbedChargeLeg_measurable (c : Constants) (B t e : ℝ) :
    Measurable (perturbedChargeLeg c B t e) := by
  have hf : Measurable (fun p : Space3 => c.length * ‖p‖) :=
    measurable_const.mul continuous_norm.measurable
  change Measurable (fun p : Space3 =>
    (if c.length * ‖p‖ ≤ (Real.sqrt B)⁻¹ then min ((c.length * ‖p‖) ^ 2) (t ^ 2)
      else 0) + e * (‖p‖ / (1 + ‖p‖)))
  exact (((hf.pow_const 2).min measurable_const).ite
    (measurableSet_le hf measurable_const) measurable_const).add
    (measurable_const.mul (continuous_norm.measurable.div
      (measurable_const.add continuous_norm.measurable)))

private theorem perturbedChargeLeg_ae_ne (c : Constants) (B t : ℝ)
    {e : ℝ} (he : 0 < e) (z : ℝ) : ∀ᵐ p : Space3 ∂volume, perturbedChargeLeg c B t e p ≠ z := by
  let P (r : ℝ) : Prop := c.length * r ≤ (Real.sqrt B)⁻¹
  let f (r : ℝ) : ℝ := radialCharge c B t r + chargePerturbation e r
  have hIncreasing {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hCase : P r ↔ P s) :
      f r < f s := by
    have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
    have hCap : radialCharge c B t r ≤ radialCharge c B t s := by
      by_cases h : P r
      · have hs : P s := hCase.mp h
        dsimp only [P] at h hs
        simp only [radialCharge, ite_eq_left h, ite_eq_left hs]
        exact min_le_min (by gcongr) le_rfl
      · have hs : ¬ P s := mt hCase.mpr h
        dsimp only [P] at h hs
        simp only [radialCharge, ite_eq_right h, ite_eq_right hs, le_rfl]
    have hDist : r / (1 + r) < s / (1 + s) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [hrs]
    exact add_lt_add_of_le_of_lt hCap (mul_lt_mul_of_pos_left hDist he)
  have hUnique {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hCase : P r ↔ P s)
      (hEq : f r = f s) : r = s :=
    le_antisymm
      (le_of_not_gt fun h => (hIncreasing hs h hCase.symm).ne hEq.symm)
      (le_of_not_gt fun h => (hIncreasing hr h hCase).ne hEq)
  have hNull (b : Prop) :
      (volume : Measure Space3) {p | (P ‖p‖ ↔ b) ∧ f ‖p‖ = z} = 0 := by
    let D : Set Space3 := {p | (P ‖p‖ ↔ b) ∧ f ‖p‖ = z}
    change (volume : Measure Space3) D = 0
    by_cases hD : D.Nonempty
    · obtain ⟨q, hq⟩ := hD
      refine measure_mono_null (t := sphere (0 : Space3) ‖q‖) ?_
        (Measure.addHaar_sphere volume 0 _)
      intro p (hp : p ∈ D)
      rw [mem_sphere, dist_zero_right]
      exact hUnique (norm_nonneg p) (norm_nonneg q) (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)
    · rw [Set.not_nonempty_iff_eq_empty.mp hD, measure_empty]
  apply ae_iff.mpr
  refine measure_mono_null (t :=
    {p : Space3 | (P ‖p‖ ↔ True) ∧ f ‖p‖ = z} ∪
    {p : Space3 | (P ‖p‖ ↔ False) ∧ f ‖p‖ = z}) ?_ (measure_union_null (hNull True) (hNull False))
  intro p hp
  have hz : f ‖p‖ = z := not_not.mp hp
  by_cases h : P ‖p‖
  · exact Or.inl ⟨iff_true_intro h, hz⟩
  · exact Or.inr ⟨iff_false_intro h, hz⟩

private def perturbedCharge (c : Constants) (B t e : ℝ) : ShellObservable ℝ :=
  sharpAdditiveObservable (perturbedChargeLeg c B t e) (perturbedChargeLeg_measurable c B t e)

private theorem perturbedCharge_append (c : Constants) (B t e : ℝ) (m : ℕ)
    (p : Shell 1) (q : Shell m) :
    (perturbedCharge c B t e).value (1+m) (Fin.append p q) =
      perturbedChargeLeg c B t e (p 0) + (perturbedCharge c B t e).value m q := by
  change ∑ j : Fin (1+m), perturbedChargeLeg c B t e ((Fin.append p q) j) = _
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
  rfl

private theorem chargePerturbation_bounds {e : ℝ} (he : 0 ≤ e) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ chargePerturbation e r ∧ chargePerturbation e r ≤ e := by
  have hd : 0 < 1 + r := by linarith
  exact ⟨mul_nonneg he (div_nonneg hr hd.le),
    mul_le_of_le_one_right he ((div_le_one₀ hd).mpr (by linarith))⟩

private theorem charge_shell_bounds (c : Constants) (B t : ℝ) {e : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1) {m n : ℕ} (hm : m ≤ n) (p : Shell m) :
    (newtonColourCharge c B t).value m p ∈ Icc 0 ((n : ℝ) * (t ^ 2 + 1)) ∧
    (perturbedCharge c B t e).value m p ∈ Icc 0 ((n : ℝ) * (t ^ 2 + 1)) ∧
    dist ((newtonColourCharge c B t).value m p) ((perturbedCharge c B t e).value m p)
      ≤ (n : ℝ) * e := by
  let q := ∑ i : Fin m, radialCharge c B t ‖p i‖
  let d := ∑ i : Fin m, chargePerturbation e ‖p i‖
  have hReal : (newtonColourCharge c B t).value m p = q := rfl
  have hPert : (perturbedCharge c B t e).value m p = q + d := by
    change ∑ i : Fin m, (radialCharge c B t ‖p i‖ + chargePerturbation e ‖p i‖) = q + d
    exact Finset.sum_add_distrib
  have hRad (r : ℝ) : 0 ≤ radialCharge c B t r ∧ radialCharge c B t r ≤ t ^ 2 := by
    unfold radialCharge
    split_ifs
    · exact ⟨le_min (sq_nonneg _) (sq_nonneg _), min_le_right _ _⟩
    · exact ⟨le_rfl, sq_nonneg _⟩
  have hq₀ : 0 ≤ q := Finset.sum_nonneg fun i _ => (hRad ‖p i‖).1
  have hq : q ≤ (n : ℝ) * t ^ 2 := calc
    q ≤ ∑ _ : Fin m, t ^ 2 := Finset.sum_le_sum fun i _ => (hRad ‖p i‖).2
    _ = (m : ℝ) * t ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
  have hd₀ : 0 ≤ d := Finset.sum_nonneg fun i _ =>
    (chargePerturbation_bounds he _ (norm_nonneg (p i))).1
  have hd : d ≤ (n : ℝ) * e := calc
    d ≤ ∑ _ : Fin m, e := Finset.sum_le_sum fun i _ =>
      (chargePerturbation_bounds he _ (norm_nonneg (p i))).2
    _ = (m : ℝ) * e := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) he
  have hd₁ : d ≤ (n : ℝ) := hd.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) he₁)
  rw [hReal, hPert, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg hd₀]
  refine ⟨⟨hq₀, ?_⟩, ⟨add_nonneg hq₀ hd₀, ?_⟩, hd⟩ <;> rw [mul_add, mul_one] <;> linarith

private theorem charge_compressed_diff (A B : ShellObservable ℝ) {f g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ m ≤ n, ∀ p : Shell m, ‖f (A.value m p) - g (B.value m p)‖ ≤ η) :
    ‖((A.spectral completedSectors).bounded f - (B.spectral completedSectors).bounded g) *
      newtonHitQ n‖ ≤ η := by
  let S := completedSectors
  let D : ShellObservable (ℝ × ℝ × ℝ) :=
    { value := fun m p => (m, A.value m p, B.value m p)
      measurable := fun m => measurable_const.prodMk ((A.measurable m).prodMk (B.measurable m))
      perm := fun m σ p => by rw [(A.perm m σ p), (B.perm m σ p)] }
  let J (p : ℝ × ℝ × ℝ) : ℂ := f p.2.1 - g p.2.2
  let u (p : ℝ × ℝ × ℝ) : ℂ := if p.1 ≤ (n : ℝ) ∧ ‖J p‖ ≤ η then J p else 0
  have hJ : Measurable J :=
    (hf.1.comp measurable_snd.fst).sub (hg.1.comp measurable_snd.snd)
  have hu (p : ℝ × ℝ × ℝ) : ‖u p‖ ≤ η := by
    unfold u
    split_ifs with hp
    · exact hp.2
    · simpa only [norm_zero] using hη
  have hub : IsBoundedBorel u :=
    ⟨hJ.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le hJ.norm measurable_const)) measurable_const, η, hu⟩
  have hEq : ((D.spectral S).bounded u) =
      ((A.spectral S).bounded f - (B.spectral S).bounded g) * newtonHitQ n := by
    apply ContinuousLinearMap.ext
    intro v
    apply S.ext
    intro m
    let w := newtonHitQ n v
    let a := (A.spectral S).bounded f w
    let b := (B.spectral S).bounded g w
    have hs : S.wave m (a - b) =ᵐ[volume] S.wave m a - S.wave m b := by
      have hneg : S.wave m (-b) =ᵐ[volume] -S.wave m b := by
        simpa only [neg_one_smul] using S.wave_smul m (-1 : ℂ) b
      simpa only [sub_eq_add_neg] using
        (S.wave_add m a (-b)).trans (EventuallyEq.rfl.add hneg)
    change S.wave m ((D.spectral S).bounded u v) =ᵐ[volume] S.wave m (a - b)
    have hQ := ShellObservable.number.spectral_event S (Iic (n : ℝ)) measurableSet_Iic m v
    change ∀ᵐ p ∂volume, S.wave m w p = if (m : ℝ) ≤ n then S.wave m v p else 0 at hQ
    filter_upwards [D.spectral_bounded S hub m v, hs, A.spectral_bounded S hf m w,
      B.spectral_bounded S hg m w, hQ] with p hD hsub ha hb hw
    change S.wave m a p = f (A.value m p) • S.wave m w p at ha
    change S.wave m b p = g (B.value m p) • S.wave m w p at hb
    rw [hD, hsub, Pi.sub_apply, ha, hb, hw]
    by_cases hm : m ≤ n
    · have hm' : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
      simp only [u, D, J, hm', h m hm p, and_self, ite_true, sub_smul]
    · have hm' : ¬ (m : ℝ) ≤ n := fun hle => hm (Nat.cast_le.mp hle)
      simp only [u, D, hm', false_and, ite_false, zero_smul, smul_zero, sub_zero]
  rw [← hEq]
  exact boundedNorm _ hub hη hu

private theorem charge_threshold_step {χ : ℝ → ℝ} (hχ : Continuous χ) (N : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (d : ℕ) (a : Fin d → ℝ) (z : Fin d → ℂ),
      ∀ q ∈ Icc 0 N, ‖(χ q : ℂ) - ∑ i, if q ≤ a i then z i else 0‖ ≤ η := by
  let F (x : ℝ) : ℂ := ((χ (max 0 (-x)) * max 0 (min 1 (N + 1 + x)) : ℝ) : ℂ)
  have hF : Continuous F := Complex.continuous_ofReal.comp
    ((hχ.comp (continuous_const.max continuous_neg)).mul
    (continuous_const.max (continuous_const.min (continuous_const.add continuous_id))))
  have hBot : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-N - 1)] with x hx
    simp [F, max_eq_left (show min 1 (N + 1 + x) ≤ 0 from
      (min_le_right _ _).trans (by linarith))]
  have hTop : Tendsto F atTop (𝓝 ((χ 0 : ℝ) : ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max 0 (-N))] with x hx
    have h₀ : -x ≤ 0 := by linarith [le_trans (le_max_left 0 (-N)) hx]
    have h₁ : 1 ≤ N + 1 + x := by linarith [le_trans (le_max_right 0 (-N)) hx]
    simp [F, max_eq_left h₀, min_eq_left h₁]
  obtain ⟨d, a, z, hStep⟩ := newton_hit_threshold_step F hF hBot hTop hη
  refine ⟨d, fun i => -a i, z, fun q hq => ?_⟩
  have hEval : F (-q) = (χ q : ℂ) := by
    have h₁ : 1 ≤ N + 1 + -q := by linarith [hq.2]
    simp [F, max_eq_right hq.1, min_eq_left h₁]
  simpa only [hEval, le_neg] using hStep (-q)

/-- Bounded continuous functions of the colour charge preserve the common
number cut and the uniform selected occupation of the output columns. -/
theorem newton_colour_charge_columns {ι : Type} {V : Set Space3} {n k : ℕ}
    {X : ι → Op completedHilbert} (hX : NewtonHitColumns V n k X)
    (c : Constants) (B t : ℝ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hb : ∃ M : ℝ, ∀ q, |χ q| ≤ M) :
    NewtonHitColumns V n k (fun i =>
      ((newtonColourCharge c B t).spectral completedSectors).bounded (fun q => (χ q : ℂ)) * X i) := by
  let A := newtonColourCharge c B t
  let S := completedSectors
  let f (q : ℝ) : ℂ := (χ q : ℂ)
  let T := (A.spectral S).bounded f
  have hfcont : Continuous f := Complex.continuous_ofReal.comp hχ
  obtain ⟨M, hM⟩ := hb
  have hf : IsBoundedBorel f :=
    ⟨hfcont.measurable, M, fun q => by simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hM q⟩
  have hQ : Commute (newtonHitQ n) T :=
    bounded_commutes_of_events (A.spectral S) _ (fun _ hE =>
      shell_commute S ShellObservable.number A measurableSet_Iic hE) hf
  obtain ⟨C, hC, hBound⟩ := hX.bounded
  change NewtonHitColumns V n k (fun i => T * X i)
  refine ⟨⟨(‖T‖ + 1) * C, by positivity, fun i => (norm_mul_le _ _).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hBound i) (norm_nonneg _) (by positivity))⟩,
    fun i => by rw [← mul_assoc, hQ.eq, mul_assoc, hX.count], ?_⟩
  apply NewtonHitUniform.approx
  intro ε hε
  let η := ε / C
  have hη : 0 < η := div_pos hε hC
  let N := (n : ℝ) * (t ^ 2 + 1)
  obtain ⟨ρ, hρ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 N) hfcont.continuousOn)
    (η / 2) (half_pos hη)
  let e := min 1 (ρ / ((n : ℝ) + 1) / 2)
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he₁ : e ≤ 1 := min_le_left _ _
  have heρ : (n : ℝ) * e < ρ := by
    calc
      (n : ℝ) * e ≤ (n + 1 : ℝ) * e :=
        mul_le_mul_of_nonneg_right (by linarith) he.le
      _ ≤ (n + 1 : ℝ) * (ρ / ((n : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ρ / 2 := by
        rw [← mul_div_assoc, mul_comm ((n : ℝ) + 1),
          div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      _ < ρ := half_lt_self hρ
  let D := perturbedCharge c B t e
  obtain ⟨d, a, z, hStep⟩ := charge_threshold_step hχ N (half_pos hη)
  let g (j : Fin d) : ℝ → ℂ := z j • ind (Iic (a j))
  have hg (j : Fin d) : IsBoundedBorel (g j) :=
    bbSmul (z j) (indBB measurableSet_Iic)
  obtain ⟨hSum, hCalc⟩ := spectralBounded_sum (D.spectral S) Finset.univ g hg
  let R (j : Fin d) : Op completedHilbert := (D.spectral S).P (Iic (a j))
  have hRay (j : Fin d) : (D.spectral S).bounded (g j) = z j • R j := by
    apply ContinuousLinearMap.ext
    intro v
    rw [boundedSmul (D.spectral S) (z j) (indBB measurableSet_Iic) v,
      boundedInd (D.spectral S) measurableSet_Iic]
    rfl
  have hApprox : ‖(T - ∑ j, z j • R j) * newtonHitQ n‖ ≤ η := by
    simp_rw [← hRay]
    rw [← hCalc]
    apply charge_compressed_diff A D hf hSum n hη.le
    intro m hm p
    obtain ⟨hq, hd, hdifference⟩ := charge_shell_bounds c B t he.le he₁ hm p
    have hNear : ‖f (A.value m p) - f (D.value m p)‖ ≤ η / 2 := by
      rw [← dist_eq_norm]
      exact (hClose _ hq _ hd (hdifference.trans_lt heρ)).le
    have hStep' : ‖f (D.value m p) - (∑ j, g j) (D.value m p)‖ ≤ η / 2 := by
      simpa only [Finset.sum_apply, f, g, Pi.smul_apply, ind, indicator_apply, mem_Iic,
        Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hStep _ hd
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (D.value m p)) _).trans
      ((add_le_add hNear hStep').trans_eq (add_halves _))
  have hUniform (j : Fin d) : NewtonHitUniform V k (fun i => R j * X i) :=
    (hX.ray D _ (perturbedChargeLeg_measurable c B t e)
      (perturbedCharge_append c B t e)
      (Or.inr fun q => (perturbedChargeLeg_ae_ne c B t he q).mono fun _ hq _ => hq)
      (fun _ => a j)).uniform
  refine ⟨fun i => ∑ j, z j • (R j * X i),
    NewtonHitUniform.sum Finset.univ _ (fun j _ => (hUniform j).smul (z j)), fun i => ?_⟩
  calc
    _ = ‖((T - ∑ j, z j • R j) * newtonHitQ n) * X i‖ := by
      rw [mul_assoc, hX.count, sub_mul, Finset.sum_mul]
      simp only [smul_mul_assoc]
    _ ≤ η * C := (norm_mul_le _ _).trans (mul_le_mul hApprox (hBound i) (norm_nonneg _) hη.le)
    _ = ε := div_mul_cancel₀ _ hC.ne'

/-- The logarithmic colour profile preserves the same column conditions. -/
theorem newton_colour_log_factor_columns {ι : Type} {V : Set Space3} {n k : ℕ}
    {X : ι → Op completedHilbert} (hX : NewtonHitColumns V n k X) (c : Constants) (B t : ℝ)
    {δ a l : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hl : 2 ≤ l) :
    NewtonHitColumns V n k (fun i => ((newtonColourCharge c B t).spectral completedSectors).bounded
      (fun q => (newtonColourLogFactor δ a l q : ℂ)) * X i) :=
  newton_colour_charge_columns hX c B t (newtonColourFactor_smooth hδ ha hl).1.continuous
    ⟨1, newtonColourLogFactor_abs_le_one δ a l⟩

/-- The affine colour profile preserves the same column conditions. -/
theorem newton_colour_affine_factor_columns {ι : Type} {V : Set Space3} {n k : ℕ}
    {X : ι → Op completedHilbert} (hX : NewtonHitColumns V n k X) (c : Constants) (B t : ℝ)
    (δ l : ℝ) :
    NewtonHitColumns V n k (fun i => ((newtonColourCharge c B t).spectral completedSectors).bounded
      (fun q => (newtonColourAffineFactor δ l q : ℂ)) * X i) := by
  have hχ : Continuous (newtonColourAffineFactor δ l) := by
    rw [affineFactor_eq]
    exact affineTransition_smooth.continuous.comp (continuous_const.mul continuous_id)
  exact newton_colour_charge_columns hX c B t hχ ⟨1, newtonColourAffineFactor_abs_le_one δ l⟩

end QG.Scalar.Fields
