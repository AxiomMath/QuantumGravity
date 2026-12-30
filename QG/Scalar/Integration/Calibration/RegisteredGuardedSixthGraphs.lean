import QG.Scalar.Fields.Occupation.GuardEnergy
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Centered cube graphs for the free and rounded energies of the registered receiver. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields

variable {H : Hilbert} {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {b : Guard.Cut x s J} {P G : Op x.H}

def receiverCenteredCube (L a t : ℝ) : ℂ := ((t / L - a : ℝ) : ℂ) ^ 3

private theorem centeredCube_measurable (L a : ℝ) : Measurable (receiverCenteredCube L a) := by
  unfold receiverCenteredCube
  fun_prop

private theorem centeredCube_norm_sq (L a t : ℝ) :
    ‖receiverCenteredCube L a t‖ ^ 2 = |t / L - a| ^ 6 := by
  simp only [receiverCenteredCube, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]

private theorem graph_commutes_of_events (A : Spectrum H) (D : Op H)
    (hD : ∀ E, MeasurableSet E → Commute D (A.P E)) {f : ℝ → ℂ} (hf : Measurable f)
    {v w : H.E} (hw : Graph (A.mult f) v w) : Graph (A.mult f) (D v) (D w) := by
  apply (graphBandIff A hf).mpr
  intro n
  have hCut := DFunLike.congr_fun (bounded_commutes_of_events A D hD (cutBB hf n)).eq v
  have hBand := DFunLike.congr_fun (hD _ (bandMeas hf n)).eq w
  change D (A.bounded (cut f n) v) = A.bounded (cut f n) (D v) at hCut
  change D (A.P (band f n) w) = A.P (band f n) (D w) at hBand
  rw [← hCut, (graphBandIff A hf).mp hw n, hBand]

/-- The literal guard column and the sharp projection preserve the rounded
centered cube graph, expressed in the same physical units as free energy. -/
theorem receiverGuard_roundedCube {S : Sectors x.H} (h : GuardInput S b P G)
    (L a : ℝ) {v w : x.H.E}
    (hw : Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))) v w) :
    Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e)))
      (G (b.guardOp (P v))) (G (b.guardOp (P w))) ∧
    Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))) (P v) (P w) := by
  have hf := (centeredCube_measurable L a).comp
    (measurable_const.mul measurable_id : Measurable (fun e : ℝ => c.mass * e))
  exact ⟨graph_commutes_of_events b.a (G * b.guardOp * P) (fun E hE => (h.events E hE).2) hf hw,
    graph_commutes_of_events b.a P (fun E hE => (h.events E hE).1) hf hw⟩

/-- On each original shell the difference of the two cube graph values is
multiplication by the difference of the physical centered cubes. -/
theorem receiverGuard_centeredCube_difference_wave {S : Sectors x.H}
    (h : GuardInput S b P G) (hF : x.F = S.fock c.hbar) (L a : ℝ) {v u r : x.H.E}
    (hu : Graph (x.F.energy.mult (receiverCenteredCube L a)) v u)
    (hr : Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))) v r)
    (n : ℕ) :
    ∀ᵐ k ∂volume, S.wave n (u - r) k =
      (receiverCenteredCube L a (freeTotal c.hbar k).1 -
        receiverCenteredCube L a (c.mass * Guard.A c k)) • S.wave n v k := by
  rw [hF] at hu
  rw [h.rounded] at hr
  have hf := (S.energy_graph (centeredCube_measurable L a) v u).mp hu n
  have hMeas : Measurable (fun e => receiverCenteredCube L a (c.mass * e)) :=
    (centeredCube_measurable L a).comp (measurable_const.mul measurable_id)
  have hg := ((roundedObservable c).spectral_graph S hMeas v r).mp hr n
  rw [show u - r = u + (-1 : ℂ) • r by simp [sub_eq_add_neg]]
  filter_upwards [hf, hg, S.wave_add n u ((-1 : ℂ) • r), S.wave_smul n (-1 : ℂ) r]
    with k hFree hRounded hAdd hNeg
  change _ = receiverCenteredCube L a (c.mass * Guard.A c k) • S.wave n v k at hRounded
  rw [hAdd]
  change S.wave n u k + S.wave n ((-1 : ℂ) • r) k = _
  change _ = (-1 : ℂ) • S.wave n r k at hNeg
  rw [hNeg, hFree, hRounded, sub_smul]
  simp [sub_eq_add_neg]

private theorem abs_sub_pow_six_le (y a : ℝ) :
    |y - a| ^ 6 ≤ 64 * (|y| ^ 6 + |a| ^ 6) := by
  let m := max |y| |a|
  have hsum : |y - a| ≤ 2 * m := (abs_sub _ _).trans
    (by linarith [le_max_left (|y|) (|a|), le_max_right (|y|) (|a|)])
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hsum 6
  rw [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 64))
  change (max |y| |a|) ^ 6 ≤ _
  rcases le_total |y| |a| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg y) 6)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg a) 6)

private theorem integrable_centered_six {μ : Measure ℝ} [IsFiniteMeasure μ]
    {y : ℝ → ℝ} (hy : Measurable y) (a : ℝ) :
    Integrable (fun t => |y t - a| ^ 6) μ ↔ Integrable (fun t => |y t| ^ 6) μ := by
  constructor
  · intro h
    refine (((h.add (integrable_const (|-a| ^ 6))).const_mul 64).mono'
      (hy.abs.pow_const 6).aestronglyMeasurable (.of_forall fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    simpa only [Pi.add_apply, sub_neg_eq_add, sub_add_cancel] using abs_sub_pow_six_le (y t - a) (-a)
  · intro h
    refine (((h.add (integrable_const (|a| ^ 6))).const_mul 64).mono'
      ((hy.sub_const a).abs.pow_const 6).aestronglyMeasurable (.of_forall fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    simpa only [Pi.add_apply] using abs_sub_pow_six_le (y t) a

open private shellMoment spectral_shellMoment shellMoment_mono shellMoment_mul freeEnergy_lintegral
  from QG.Scalar.Fields.Occupation.SpatialEnergy

open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

private theorem physical_six_domains (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : x.H.E) {L : ℝ} (hL : 0 < L) :
    Integrable (fun t => |t / L| ^ 6) (x.F.energy.law v) ↔
      Integrable (fun e => |c.mass * e / L| ^ 6) (((roundedObservable c).spectral S).law v) := by
  let f (e : ℝ) := |c.mass * e / L| ^ 6
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hfree : (∫⁻ t, ENNReal.ofReal (|t / L| ^ 6) ∂x.F.energy.law v) =
      shellMoment S v (fun n (k : Shell n) => f (sumEnergy c k id)) := by
    simpa only [f, mul_div_cancel₀ _ hm.ne'] using freeEnergy_lintegral S hF v hf
  have hrounded := spectral_shellMoment (roundedObservable c) S v hf
  rw [← lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable (fun t : ℝ => |t / L| ^ 6)).aestronglyMeasurable
      (.of_forall fun _ => by positivity),
    ← lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (.of_forall fun _ => by positivity)]
  change _ ↔ (∫⁻ e, ENNReal.ofReal (f e) ∂((roundedObservable c).spectral S).law v) ≠ ⊤
  rw [hfree, hrounded]
  let K : ℝ := (64 / 65 : ℝ) ^ 16
  have hK : 0 < K := by dsimp [K]; positivity
  have hcompare (n : ℕ) (k : Shell n) :
      K ^ 6 * f (sumEnergy c k id) ≤ f (Guard.A c k) ∧
      f (Guard.A c k) ≤ f (sumEnergy c k id) := by
    obtain ⟨hlo, hhi, _⟩ := guardA_bounds c k
    have hσ : 0 ≤ sumEnergy c k id := Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)
    have hr : 0 ≤ Guard.A c k := (mul_nonneg hK.le hσ).trans hlo
    simp only [f, abs_of_nonneg (div_nonneg (mul_nonneg hm.le hσ) hL.le),
      abs_of_nonneg (div_nonneg (mul_nonneg hm.le hr) hL.le), ← mul_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) (by
      calc
        _ = c.mass * (K * sumEnergy c k id) / L := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hm.le) hL.le) 6,
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hm.le) hL.le) 6⟩
  have hUpper := shellMoment_mono S v (fun n k => (hcompare n k).2)
  have hLower := shellMoment_mono S v (fun n k => (hcompare n k).1)
  have hFm (n : ℕ) : Measurable (fun k : Shell n => f (sumEnergy c k id)) :=
    hf.comp (by unfold sumEnergy frequency; fun_prop)
  rw [shellMoment_mul S v hFm (pow_nonneg hK.le 6)] at hLower
  constructor
  · intro h
    exact ne_top_of_le_ne_top h hUpper
  · intro h
    by_contra hbad
    have hK' : 0 < ENNReal.ofReal (K ^ 6) := ENNReal.ofReal_pos.mpr (pow_pos hK 6)
    rw [hbad, ENNReal.mul_top hK'.ne'] at hLower
    exact h (top_unique hLower)

/-- Free and physically rescaled rounded centered cubes have the same
maximal domain. The comparison uses the global shell bounds, independently
of the retained support or any rate estimate. -/
theorem receiverGuard_centeredCube_domain {S : Sectors x.H} (h : GuardInput S b P G)
    (hF : x.F = S.fock c.hbar) (v : x.H.E) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    v ∈ (x.F.energy.mult (receiverCenteredCube L a)).domain ↔
      v ∈ (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))).domain := by
  have hMass : Measurable (fun e : ℝ => c.mass * e) := measurable_const.mul measurable_id
  have hf : Measurable (fun e => receiverCenteredCube L a (c.mass * e)) :=
    (centeredCube_measurable L a).comp hMass
  rw [h.rounded, x.F.energy.domain _ (centeredCube_measurable L a),
    ((roundedObservable c).spectral S).domain _ hf]
  simp only [centeredCube_norm_sq]
  let := x.F.energy.finite v
  let := ((roundedObservable c).spectral S).finite v
  have hFree : Measurable (fun t : ℝ => t / L) := measurable_id.div_const L
  have hRounded : Measurable (fun e : ℝ => c.mass * e / L) := hMass.div_const L
  rw [integrable_centered_six hFree a, integrable_centered_six hRounded a]
  exact physical_six_domains S hF v hL

/-- Both free graphs exist on the literal input and output. The two
free-minus-rounded comparisons give the exact residual for transport. -/
theorem receiverGuard_centeredCube_graphs {S : Sectors x.H} (h : GuardInput S b P G)
    (hF : x.F = S.fock c.hbar) {v u : x.H.E} {L : ℝ} (hL : 0 < L) (a : ℝ)
    (hu : Graph (x.F.energy.mult (receiverCenteredCube L a)) v u) :
    let T := G * b.guardOp * P
    let F := x.F.energy.mult (receiverCenteredCube L a)
    let R := b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))
    ∃ r w : x.H.E, Graph R v r ∧ Graph R (T v) (T r) ∧ Graph F (T v) w ∧
      w = T u + ((w - T r) - T (u - r)) := by
  intro T F R
  obtain ⟨r, hr⟩ := graphExists.mp ((receiverGuard_centeredCube_domain h hF v hL a).mp hu.choose)
  have hrT := (receiverGuard_roundedCube h L a hr).1
  obtain ⟨w, hw⟩ := graphExists.mp
    ((receiverGuard_centeredCube_domain h hF (T v) hL a).mpr hrT.choose)
  refine ⟨r, w, hr, hrT, hw, ?_⟩
  rw [map_sub]
  abel

end QG.Scalar.Integration
