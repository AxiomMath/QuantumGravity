import QG.Scalar.Integration.Calibration.RegisteredGuardedSixth

/-! Joint shell law and aperture estimates for the guarded centered cube. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Classical

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {b : Guard.Cut x s J} {P G : Op x.H}

open private centeredCube_measurable from QG.Scalar.Integration.Calibration.RegisteredGuardedSixthGraphs
open private weighted_support from QG.Scalar.Fields.Occupation.SpatialEnergy

/-- Physical free energy paired with the installed rounded coordinate. -/
def receiverFreeRoundedObservable (c : Constants) : ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal c.hbar k).1, (roundedObservable c).value n k)
  measurable n := (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable n)).prodMk
    ((roundedObservable c).measurable n)
  perm n σ k := Prod.ext (congrArg (fun z : Four => z.1) ((ShellObservable.charge c.hbar).perm n σ k))
    ((roundedObservable c).perm n σ k)

def receiverCubeAperture (c : Constants) (L a ρ : ℝ) : Set ℝ :=
  {e | |c.mass * e / L - a| ≤ ρ}

def receiverNormalizedGap (c : Constants) (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / L - c.mass * p.2 / L

private theorem aperture_measurable (c : Constants) (L a ρ : ℝ) :
    MeasurableSet (receiverCubeAperture c L a ρ) := by
  unfold receiverCubeAperture
  exact measurableSet_le (by fun_prop) measurable_const

private theorem lift_free_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : ℝ → ℂ} (hf : Measurable f) {v u : x.H.E}
    (h : Graph (x.F.energy.mult f) v u) :
    Graph (((receiverFreeRoundedObservable c).spectral S).mult (fun z => f z.1)) v u := by
  rw [hF] at h
  exact ((receiverFreeRoundedObservable c).spectral_graph S (hf.comp measurable_fst) v u).mpr
    ((S.energy_graph hf v u).mp h)

private theorem lift_rounded_graph {S : Sectors x.H} (hGuard : GuardInput S b P G)
    {f : ℝ → ℂ} (hf : Measurable f) {v u : x.H.E}
    (h : Graph (b.a.mult f) v u) :
    Graph (((receiverFreeRoundedObservable c).spectral S).mult (fun z => f z.2)) v u := by
  rw [hGuard.rounded] at h
  exact ((receiverFreeRoundedObservable c).spectral_graph S (hf.comp measurable_snd) v u).mpr
    (((roundedObservable c).spectral_graph S hf v u).mp h)

/-- Nonnegative density on the narrow rounded aperture from the first
three powers of the normalized physical rounding gap, squared. -/
def receiverCubeApertureCost (c : Constants) (L a ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 ∈ receiverCubeAperture c L a ρ then
    27 * ρ ^ 4 * |receiverNormalizedGap c L z| ^ 2 +
      27 * ρ ^ 2 * |receiverNormalizedGap c L z| ^ 4 +
      3 * |receiverNormalizedGap c L z| ^ 6
  else 0

def receiverRoundedCubeTail (c : Constants) (L a ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 ∈ receiverCubeAperture c L a ρ then 0 else |c.mass * z.2 / L - a| ^ 6

private def cubeDifference (c : Constants) (L a : ℝ) (z : ℝ × ℝ) : ℂ :=
  receiverCenteredCube L a z.1 - receiverCenteredCube L a (c.mass * z.2)

private theorem cubeDifference_measurable (c : Constants) (L a : ℝ) :
    Measurable (cubeDifference c L a) :=
  ((centeredCube_measurable L a).comp measurable_fst).sub
    ((centeredCube_measurable L a).comp (measurable_const.mul measurable_snd))

private theorem difference_graph {S : Sectors x.H} (hGuard : GuardInput S b P G)
    (hF : x.F = S.fock c.hbar) {L a : ℝ} {v u r : x.H.E}
    (hu : Graph (x.F.energy.mult (receiverCenteredCube L a)) v u)
    (hr : Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))) v r) :
    Graph (((receiverFreeRoundedObservable c).spectral S).mult (cubeDifference c L a))
      v (u - r) := by
  have hf := centeredCube_measurable L a
  have hg : Measurable (fun e => receiverCenteredCube L a (c.mass * e)) :=
    hf.comp (measurable_const.mul measurable_id)
  have hu' := lift_free_graph S hF hf hu
  have hr' := lift_rounded_graph hGuard hg hr
  have hf' : Measurable (fun z : ℝ × ℝ => receiverCenteredCube L a z.1) :=
    hf.comp measurable_fst
  have hg' : Measurable (fun z : ℝ × ℝ => receiverCenteredCube L a (c.mass * z.2)) :=
    hg.comp measurable_snd
  have hEq : cubeDifference c L a =
      (fun z : ℝ × ℝ => receiverCenteredCube L a z.1) +
        -(fun z : ℝ × ℝ => receiverCenteredCube L a (c.mass * z.2)) := by
    ext z; simp only [cubeDifference, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rw [hEq]
  simpa only [sub_eq_add_neg, neg_one_smul] using
    graphAdd hf' (hg'.const_smul (-1 : ℂ)) hu' (graphSmul hg' hr' (-1 : ℂ))

private theorem cube_sub_sq (r g : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ) :
    |(r + g) ^ 3 - r ^ 3| ^ 2 ≤
      27 * ρ ^ 4 * |g| ^ 2 + 27 * ρ ^ 2 * |g| ^ 4 + 3 * |g| ^ 6 := by
  let A := 3 * ρ ^ 2 * |g|
  let B := 3 * ρ * |g| ^ 2
  let C := |g| ^ 3
  have hAbs : |(r + g) ^ 3 - r ^ 3| ≤ A + B + C := by
    rw [show (r + g) ^ 3 - r ^ 3 = 3 * r ^ 2 * g + 3 * r * g ^ 2 + g ^ 3 by ring]
    calc
      _ ≤ |3 * r ^ 2 * g + 3 * r * g ^ 2| + |g ^ 3| := abs_add_le ..
      _ ≤ (|3 * r ^ 2 * g| + |3 * r * g ^ 2|) + |g ^ 3| :=
        add_le_add (abs_add_le ..) le_rfl
      _ ≤ _ := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)), A, B, C]
        gcongr
  refine (pow_le_pow_left₀ (abs_nonneg _) hAbs 2).trans ?_
  have hs : (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
    nlinarith only [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]
  exact hs.trans_eq (by dsimp [A, B, C]; ring)

private theorem cube_sub_tail (r g : ℝ) (hg : |g| ≤ |r|) :
    |(r + g) ^ 3 - r ^ 3| ^ 2 ≤ 57 * |r| ^ 6 := by
  have h := cube_sub_sq r g le_rfl
  refine h.trans ?_
  calc
    _ ≤ 27 * |r| ^ 4 * |r| ^ 2 + 27 * |r| ^ 2 * |r| ^ 4 + 3 * |r| ^ 6 := by gcongr
    _ = 57 * |r| ^ 6 := by ring

private theorem aperture_cost_measurable (c : Constants) (L a ρ : ℝ) :
    Measurable (receiverCubeApertureCost c L a ρ) := by
  unfold receiverCubeApertureCost receiverNormalizedGap
  exact Measurable.ite (measurable_snd (aperture_measurable c L a ρ)) (by fun_prop)
    measurable_const

private theorem joint_support (S : Sectors x.H) (v : x.H.E) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B)
    (h : ∀ n, ∀ᵐ k ∂volume, (receiverFreeRoundedObservable c).value n k ∉ B → S.wave n v k = 0) :
    ∀ᵐ z ∂((receiverFreeRoundedObservable c).spectral S).law v, z ∈ B := by
  rw [(receiverFreeRoundedObservable c).spectral_law, Measure.ae_sum_iff]
  intro i
  exact (ae_map_iff ((receiverFreeRoundedObservable c).label_measurable i).aemeasurable hB).mpr
    (weighted_support S v i (h i.1))

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos.2 (div_pos c.quantum c.gravity)

private theorem shell_rounded_nonneg (c : Constants) {n : ℕ} (k : Shell n) :
    0 ≤ Guard.A c k := by
  unfold Guard.A
  exact Finset.sum_nonneg fun i _ =>
    rounded_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private theorem normalized_gap_shell (c : Constants) {n : ℕ} (k : Shell n) (L : ℝ) :
    receiverNormalizedGap c L ((receiverFreeRoundedObservable c).value n k) =
      (c.mass / L) * (sumEnergy c k id - Guard.A c k) := by
  have hm := mass_pos c
  have hE : (freeTotal c.hbar k).1 = c.mass * sumEnergy c k id := by
    rw [mul_comm]
    exact (div_eq_iff hm.ne').mp (freeTotal_div_mass c k)
  change (freeTotal c.hbar k).1 / L - c.mass * Guard.A c k / L = _
  rw [hE]
  ring

private theorem gap_le_rounded (S : Sectors x.H) (v : x.H.E) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ z ∂((receiverFreeRoundedObservable c).spectral S).law v,
      |receiverNormalizedGap c L z| ≤ c.mass * z.2 / L := by
  apply joint_support S v (B := {z | |receiverNormalizedGap c L z| ≤ c.mass * z.2 / L})
  · exact measurableSet_le (by unfold receiverNormalizedGap; fun_prop) (by fun_prop)
  intro n
  refine .of_forall fun k hk => (hk ?_).elim
  change |receiverNormalizedGap c L ((receiverFreeRoundedObservable c).value n k)| ≤
    c.mass * Guard.A c k / L
  rw [normalized_gap_shell c k L, abs_of_nonneg
    (mul_nonneg (div_nonneg (mass_pos c).le hL.le) (guard_rounding_gap c k).1)]
  have hs : 0 ≤ sumEnergy c k id := (shell_rounded_nonneg c k).trans (guardA_bounds c k).2.1
  have hHalf : (1 / 2 : ℝ) * sumEnergy c k id ≤ Guard.A c k :=
    (mul_le_mul_of_nonneg_right (by norm_num) hs).trans (guardA_bounds c k).1
  rw [mul_comm c.mass, mul_div_assoc, mul_comm (Guard.A c k)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hHalf]) (div_nonneg (mass_pos c).le hL.le)

/-- A bounded rounded aperture makes the three gap moments finite on any
column of the original joint shell law. -/
theorem receiverCubeApertureCost_integrable (S : Sectors x.H) (v : x.H.E)
    {L ρ : ℝ} (hL : 0 < L) (a : ℝ) :
    Integrable (receiverCubeApertureCost c L a ρ)
      (((receiverFreeRoundedObservable c).spectral S).law v) := by
  let K := ρ + |a|
  let : IsFiniteMeasure (((receiverFreeRoundedObservable c).spectral S).law v) :=
    ((receiverFreeRoundedObservable c).spectral S).finite v
  refine (integrable_const (27 * ρ ^ 4 * K ^ 2 + 27 * ρ ^ 2 * K ^ 4 + 3 * K ^ 6)).mono'
    (aperture_cost_measurable c L a ρ).aestronglyMeasurable ?_
  filter_upwards [gap_le_rounded S v hL] with z hz
  by_cases h : z.2 ∈ receiverCubeAperture c L a ρ
  · have h' : |c.mass * z.2 / L - a| ≤ ρ := h
    have hg : |receiverNormalizedGap c L z| ≤ K :=
      hz.trans (by linarith only [le_abs_self (c.mass * z.2 / L - a), le_abs_self a, h'])
    rw [receiverCubeApertureCost, ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  · rw [receiverCubeApertureCost, ite_eq_right h, norm_zero]
    positivity

/-- The physical retained support bounds the normalized rounding gap by
an L⁻¹/⁶⁴ factor times the affine rounded displacement from the center. -/
theorem receiverGuard_normalizedGap_ae {S : Sectors x.H} (hGuard : GuardInput S b P G)
    (v : x.H.E) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    let y := G (b.guardOp (P v))
    ∀ᵐ z ∂((receiverFreeRoundedObservable c).spectral S).law y,
      |receiverNormalizedGap c L z| ≤
        2 * (c.mass / L) ^ (1 / 64 : ℝ) * (1 + |a|) * (1 + |c.mass * z.2 / L - a|) := by
  intro y
  let ε := 2 * (c.mass / L) ^ (1 / 64 : ℝ)
  apply joint_support S y
    (B := {z | |receiverNormalizedGap c L z| ≤ ε * (1 + |a|) * (1 + |c.mass * z.2 / L - a|)})
  · exact measurableSet_le (by unfold receiverNormalizedGap; fun_prop) (by fun_prop)
  intro n
  filter_upwards [hGuard.wave_retained S v n] with k hk hbad
  apply hk
  intro hs
  apply hbad
  let z := c.mass * Guard.A c k / L
  have hz : 0 ≤ z := by
    have hA : 0 ≤ Guard.A c k := shell_rounded_nonneg c k
    exact div_nonneg (mul_nonneg (mass_pos c).le hA) hL.le
  have hscale := div_pos (mass_pos c) hL
  change |receiverNormalizedGap c L ((receiverFreeRoundedObservable c).value n k)| ≤
    ε * (1 + |a|) * (1 + |z - a|)
  rw [normalized_gap_shell c k L, abs_of_nonneg
    (mul_nonneg hscale.le (guard_rounding_gap c k).1)]
  have hP : z ^ (63 / 64 : ℝ) ≤ 1 + z := by
    by_cases h : z ≤ 1
    · exact (Real.rpow_le_one hz h (by norm_num)).trans (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num :
        (63 / 64 : ℝ) ≤ 1)).trans_eq (Real.rpow_one z)).trans (by linarith)
  have hZ : 1 + z ≤ (1 + |a|) * (1 + |z - a|) := by
    nlinarith only [le_abs_self (z - a), le_abs_self a, mul_nonneg (abs_nonneg a) (abs_nonneg (z-a))]
  calc
    _ ≤ (c.mass / L) * (2 * Guard.A c k ^ (63 / 64 : ℝ)) :=
      mul_le_mul_of_nonneg_left (guard_rounding_gap_of_ratio c hs.2) hscale.le
    _ = ε * z ^ (63 / 64 : ℝ) := by
      dsimp [ε, z]
      have hp : (c.mass / L) ^ (1 / 64 : ℝ) * (c.mass / L) ^ (63 / 64 : ℝ) =
          c.mass / L := by
        rw [← Real.rpow_add hscale, show (1 / 64 + 63 / 64 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [show c.mass * Guard.A c k / L = c.mass / L * Guard.A c k by ring,
        Real.mul_rpow hscale.le (shell_rounded_nonneg c k)]
      rw [show 2 * (c.mass / L) ^ (1 / 64 : ℝ) *
        ((c.mass / L) ^ (63 / 64 : ℝ) * Guard.A c k ^ (63 / 64 : ℝ)) =
          2 * ((c.mass / L) ^ (1 / 64 : ℝ) * (c.mass / L) ^ (63 / 64 : ℝ)) *
            Guard.A c k ^ (63 / 64 : ℝ) by ring, hp]
      ring
    _ ≤ ε * ((1 + |a|) * (1 + |z - a|)) := mul_le_mul_of_nonneg_left (hP.trans hZ) (by positivity)
    _ = _ := by ring


private theorem tail_graph_norm {S : Sectors x.H} (hGuard : GuardInput S b P G)
    {L a ρ : ℝ} {v r : x.H.E}
    (hr : Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))) v r) :
    let A := (receiverFreeRoundedObservable c).spectral S
    let Q := (receiverCubeAperture c L a ρ)ᶜ
    Integrable (receiverRoundedCubeTail c L a ρ) (A.law v) ∧
      ‖b.a.P Q r‖ ^ 2 = ∫ z, receiverRoundedCubeTail c L a ρ z ∂A.law v := by
  intro A Q
  let f (e : ℝ) := receiverCenteredCube L a (c.mass * e)
  have hf : Measurable f := (centeredCube_measurable L a).comp (measurable_const.mul measurable_id)
  have hQ := (aperture_measurable c L a ρ).compl
  have hC : Graph (b.a.mult (ind Q * f)) v (b.a.P Q r) := by
    rw [← boundedInd b.a hQ]
    exact boundedAfterGraph hf (indBB hQ) hr
  have hM : Measurable (fun z : ℝ × ℝ => (ind Q * f) z.2) :=
    ((indBB hQ).1.mul hf).comp measurable_snd
  have hJ := lift_rounded_graph hGuard ((indBB hQ).1.mul hf) hC
  have hEq (z : ℝ × ℝ) : ‖(ind Q * f) z.2‖ ^ 2 = receiverRoundedCubeTail c L a ρ z := by
    by_cases hz : z.2 ∈ receiverCubeAperture c L a ρ
    · simp [Q, ind, f, hz, receiverRoundedCubeTail]
    · have hNot : z.2 ∈ Q := hz
      simp only [Pi.mul_apply, ind, indicator_of_mem hNot, Pi.one_apply, one_mul, receiverRoundedCubeTail,
        ite_eq_right hz, f, receiverCenteredCube, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
  exact ⟨by simpa only [hEq] using (A.domain _ hM _).mp hJ.choose,
    by simpa only [hEq] using graphNorm A hM hJ⟩

private theorem norm_cubeDifference (c : Constants) (L a : ℝ) (z : ℝ × ℝ) :
    ‖cubeDifference c L a z‖ ^ 2 =
      |((c.mass * z.2 / L - a) + receiverNormalizedGap c L z) ^ 3 -
        (c.mass * z.2 / L - a) ^ 3| ^ 2 := by
  rw [show c.mass * z.2 / L - a + receiverNormalizedGap c L z = z.1 / L - a by
    unfold receiverNormalizedGap
    ring]
  simp only [cubeDifference, receiverCenteredCube, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

private theorem output_gap_tail {S : Sectors x.H} (hGuard : GuardInput S b P G)
    (v : x.H.E) {L a ρ : ℝ} (hL : 0 < L) (hWidth : 0 ≤ ρ)
    (hρ : 2 * (c.mass / L) ^ (1 / 64 : ℝ) * (1 + |a|) * (1 + ρ) ≤ ρ) :
    let y := G (b.guardOp (P v))
    ∀ᵐ z ∂((receiverFreeRoundedObservable c).spectral S).law y,
      z.2 ∉ receiverCubeAperture c L a ρ → |receiverNormalizedGap c L z| ≤ |c.mass * z.2 / L - a| := by
  intro y
  filter_upwards [receiverGuard_normalizedGap_ae hGuard v hL a] with z hz hOut
  let ε := 2 * (c.mass / L) ^ (1 / 64 : ℝ) * (1 + |a|)
  let t := |c.mass * z.2 / L - a|
  have ht : ρ < t := lt_of_not_ge hOut
  change ε * (1 + ρ) ≤ ρ at hρ
  have hε₁ : ε ≤ 1 := by
    by_contra hbad
    have hLt := mul_lt_mul_of_pos_right (lt_of_not_ge hbad)
      (show 0 < 1 + ρ from by linarith)
    linarith only [hρ, hLt]
  have hA : ε * (1 + t) ≤ t := by
    nlinarith only [hρ, mul_nonneg (sub_nonneg.mpr hε₁) (sub_nonneg.mpr ht.le)]
  exact hz.trans hA


/-- The rounded sixth moment outside the actual narrow aperture is
nonincreasing under the literal ordered guard. -/
theorem receiverGuard_roundedCubeTail_le {S : Sectors x.H} (hGuard : GuardInput S b P G)
    {L a ρ : ℝ} {v r : x.H.E}
    (hr : Graph (b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))) v r) :
    let A := (receiverFreeRoundedObservable c).spectral S
    let y := G (b.guardOp (P v))
    (∫ z, receiverRoundedCubeTail c L a ρ z ∂A.law y) ≤
      ∫ z, receiverRoundedCubeTail c L a ρ z ∂A.law v := by
  intro A y
  let T := G * b.guardOp * P
  let Q := (receiverCubeAperture c L a ρ)ᶜ
  have hQ := (aperture_measurable c L a ρ).compl
  have hrY := (receiverGuard_roundedCube hGuard L a hr).1
  rw [← (tail_graph_norm hGuard (ρ := ρ) hrY).2, ← (tail_graph_norm hGuard (ρ := ρ) hr).2]
  have hcomm := DFunLike.congr_fun (hGuard.events Q hQ).2.eq r
  change T (b.a.P Q r) = b.a.P Q (T r) at hcomm
  change ‖b.a.P Q (T r)‖ ^ 2 ≤ ‖b.a.P Q r‖ ^ 2
  rw [← hcomm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [one_mul] using T.le_of_opNorm_le hGuard.normInput (b.a.P Q r)) 2

/-- The two narrow-aperture gap costs, native rounded tail and native
free sixth moment controlling the exact residual. -/
def receiverCubeApertureBudget (S : Sectors x.H) (b : Guard.Cut x s J)
    (P G : Op x.H) (L a ρ : ℝ) (v : x.H.E) : ℝ :=
  let A := (receiverFreeRoundedObservable c).spectral S
  let y := G (b.guardOp (P v))
  let C := receiverCubeApertureCost c L a ρ
  let Q := receiverRoundedCubeTail c L a ρ
  2 * ((∫ z, C z ∂A.law y) + (∫ z, C z ∂A.law v) + 59 * (∫ z, Q z ∂A.law v) +
    2 * (∫ t, |t / L - a| ^ 6 ∂x.F.energy.law v))

set_option maxHeartbeats 1000000 in
/-- The exact residual is controlled by the lower gap moments inside the
rounded aperture on both literal columns. On its complement the
physical guard gap is absorbed by the rounded centered displacement and
the rounded tail is transported back to the original input. -/
theorem receiverGuardCubeResidual_aperture_bound {S : Sectors x.H} (hGuard : GuardInput S b P G)
    (hF : x.F = S.fock c.hbar) {L a ρ : ℝ} (hL : 0 < L) (hWidth : 0 ≤ ρ)
    (hρ : 2 * (c.mass / L) ^ (1 / 64 : ℝ) * (1 + |a|) * (1 + ρ) ≤ ρ)
    {v d : x.H.E} (hd : receiverGuardCubeResidual b P G L a v d) :
    ‖d‖ ^ 2 ≤ receiverCubeApertureBudget S b P G L a ρ v := by
  let T := G * b.guardOp * P
  let A := (receiverFreeRoundedObservable c).spectral S
  let C := receiverCubeApertureCost c L a ρ
  let Q := receiverRoundedCubeTail c L a ρ
  let H (z : ℝ × ℝ) := |z.1 / L - a| ^ 6
  let f := receiverCenteredCube L a
  let Δ := cubeDifference c L a
  have hf := centeredCube_measurable L a
  have hΔ := cubeDifference_measurable c L a
  obtain ⟨u, r, w, hu, hr, hw, he⟩ := hd
  have hrY := (receiverGuard_roundedCube hGuard L a hr).1
  have hIn := difference_graph hGuard hF hu hr
  have hOut : Graph (A.mult Δ) (T v) (w - T r) := difference_graph hGuard hF hw hrY
  have hN (z : x.H.E) : ‖T z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using T.le_of_opNorm_le hGuard.normInput z
  have hC (z : x.H.E) : Integrable C (A.law z) :=
    receiverCubeApertureCost_integrable S z (ρ := ρ) hL a
  have hFree (z : ℝ × ℝ) : ‖f z.1‖ ^ 2 = H z := by
    simp only [f, H, receiverCenteredCube, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
  have hFreeInt : Integrable H (A.law v) := by
    have hF' : Measurable (fun z : ℝ × ℝ => f z.1) := hf.comp measurable_fst
    simpa only [hFree] using (A.domain _ hF' _).mp (lift_free_graph S hF hf hu).choose
  have hFreeEq : (∫ z, H z ∂A.law v) = ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law v := by
    have hF' : Measurable (fun z : ℝ × ℝ => f z.1) := hf.comp measurable_fst
    have hNative : ‖u‖ ^ 2 = ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law v := by
      simpa only [receiverCenteredCube, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
        using graphNorm x.F.energy hf hu
    exact ((graphNorm A hF' (lift_free_graph S hF hf hu)).trans
      (integral_congr_ae (.of_forall fun z => hFree z))).symm.trans hNative
  have hCore {z : ℝ × ℝ} (hz : z.2 ∈ receiverCubeAperture c L a ρ) :
      ‖Δ z‖ ^ 2 ≤ C z := by
    rw [norm_cubeDifference, show C z = _ by exact ite_eq_left hz]
    exact cube_sub_sq (c.mass * z.2 / L - a) (receiverNormalizedGap c L z) hz
  have hTailIn := tail_graph_norm hGuard (ρ := ρ) hr
  have hTailOut := tail_graph_norm hGuard (ρ := ρ) hrY
  have hBIn : ‖u - r‖ ^ 2 ≤ (∫ z, C z ∂A.law v) + 2 * (∫ z, Q z ∂A.law v) +
      2 * (∫ z, H z ∂A.law v) := by
    rw [graphNorm A hΔ hIn]
    have hI (a1 a2 : ℝ × ℝ → ℝ) (ha1 : Integrable a1 (A.law v)) (ha2 : Integrable a2 (A.law v)) :
        (∫ z, a1 z + a2 z ∂A.law v) = (∫ z, a1 z ∂A.law v) + (∫ z, a2 z ∂A.law v) :=
      integral_add ha1 ha2
    have hQI : Integrable (fun z => 2 * Q z) (A.law v) := hTailIn.1.const_mul 2
    have hHI := hFreeInt.const_mul 2
    have hFirst : Integrable (fun z => C z + 2 * Q z) (A.law v) := (hC v).add hQI
    rw [← integral_const_mul, ← integral_const_mul, ← hI C _ (hC v) hQI,
      ← hI _ _ hFirst hHI]
    apply integral_mono_ae ((A.domain _ hΔ _).mp hIn.choose) (hFirst.add hHI)
    refine .of_forall fun z => ?_
    change ‖Δ z‖ ^ 2 ≤ C z + 2 * Q z + 2 * H z
    by_cases hz : z.2 ∈ receiverCubeAperture c L a ρ
    · rw [show Q z = 0 from ite_eq_left hz, mul_zero, add_zero]
      exact (hCore hz).trans (le_add_of_nonneg_right (by dsimp [H]; positivity))
    · have hB := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f z.1) (f (c.mass * z.2))) 2
      have hS : (‖f z.1‖ + ‖f (c.mass * z.2)‖) ^ 2 ≤
          2 * (‖f z.1‖ ^ 2 + ‖f (c.mass * z.2)‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖f z.1‖ - ‖f (c.mass * z.2)‖)]
      have hQ : ‖f (c.mass * z.2)‖ ^ 2 = Q z := by
        simp only [Q, receiverRoundedCubeTail, ite_eq_right hz, f, receiverCenteredCube, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
      rw [show C z = 0 from ite_eq_right hz]
      exact (hB.trans hS).trans_eq (by rw [hFree, hQ]; ring)
  have hBOut : ‖w - T r‖ ^ 2 ≤ (∫ z, C z ∂A.law (T v)) +
      57 * (∫ z, Q z ∂A.law v) := by
    have hY : ‖w - T r‖ ^ 2 ≤ (∫ z, C z ∂A.law (T v)) +
        57 * (∫ z, Q z ∂A.law (T v)) := by
      have hQI : Integrable (fun z => 57 * Q z) (A.law (T v)) := hTailOut.1.const_mul 57
      have hI : (∫ z, C z + 57 * Q z ∂A.law (T v)) =
          (∫ z, C z ∂A.law (T v)) + 57 * (∫ z, Q z ∂A.law (T v)) := by
        rw [← integral_const_mul]
        exact integral_add (hC _) hQI
      rw [graphNorm A hΔ hOut, ← hI]
      apply integral_mono_ae ((A.domain _ hΔ _).mp hOut.choose) ((hC _).add hQI)
      filter_upwards [output_gap_tail hGuard v hL hWidth hρ] with z hz
      change ‖Δ z‖ ^ 2 ≤ C z + 57 * Q z
      by_cases hz' : z.2 ∈ receiverCubeAperture c L a ρ
      · simpa only [Q, receiverRoundedCubeTail, ite_eq_left hz', mul_zero, add_zero] using hCore hz'
      · rw [show C z = 0 from ite_eq_right hz', zero_add,
          show Q z = |c.mass * z.2 / L - a| ^ 6 from ite_eq_right hz', norm_cubeDifference]
        exact cube_sub_tail _ _ (hz hz')
    exact hY.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (receiverGuard_roundedCubeTail_le hGuard (ρ := ρ) hr) (by norm_num)))
  change d = (w - T r) - T (u - r) at he
  have hNorm : ‖d‖ ≤ ‖w - T r‖ + ‖u - r‖ := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hN _))
  have hBound := (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
    (show (‖w - T r‖ + ‖u - r‖) ^ 2 ≤ 2 * (‖w - T r‖ ^ 2 + ‖u - r‖ ^ 2) by
      nlinarith only [sq_nonneg (‖w - T r‖ - ‖u - r‖)])
  refine hBound.trans ((mul_le_mul_of_nonneg_left (add_le_add hBOut hBIn) (by norm_num)).trans_eq ?_)
  change _ = 2 * ((∫ z, C z ∂A.law (T v)) + (∫ z, C z ∂A.law v) +
    59 * (∫ z, Q z ∂A.law v) + 2 * (∫ t, |t / L - a| ^ 6 ∂x.F.energy.law v))
  rw [← hFreeEq]
  ring

end QG.Scalar.Integration
