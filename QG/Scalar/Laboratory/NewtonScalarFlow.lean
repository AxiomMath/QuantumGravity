import QG.Scalar.Laboratory.InstalledNewton
import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-! Joint regularity and the exact cancellation of the scalar linear flow. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open scoped Nat

namespace QG.Scalar.Laboratory

open ScalarModel QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (energyData_smul x_add x_smul coordinates_add coordinates_smul)
open QG.Scalar.Fields (ellPhase ellPhase_coordinates)

variable {c : Constants} {x : Realized c}

private theorem scalar_energyData_add (c : Constants) (u v : Label) :
    energyData c (u + v) = energyData c u + energyData c v := by
  funext k
  simp only [energyData, toEnergy, weightedAmp, QG.Boson.amplitude_add_label,
    Pi.add_apply, smul_add]

private def scalarPlane (c : Constants) (p q : Test) (u : Fin 2 → ℝ) : Amp :=
  u 0 • energyData c (momentumPulse p) + u 1 • energyData c (momentumPulse q)

private theorem scalarPlane_smooth (c : Constants) (p q : Test) :
    QG.Canonical.TangentBuffer.SmoothFamily (scalarPlane c p q) Set.univ := by
  let v := energyData c (momentumPulse p)
  let w := energyData c (momentumPulse q)
  have hv := QG.Canonical.CarrierLabels.smoothLabels c (momentumPulse p)
  have hw := QG.Canonical.CarrierLabels.smoothLabels c (momentumPulse q)
  refine ⟨fun u _ m => x_add (x_smul _ (hv m)) (x_smul _ (hw m)), fun m => ?_⟩
  have he (u : Fin 2 → ℝ) : coordinates m (scalarPlane c p q u) =
      u 0 • coordinates m v + u 1 • coordinates m w := by
    simp only [scalarPlane, coordinates_add (x_smul _ (hv m)) (x_smul _ (hw m)),
      coordinates_smul _ (hv m), coordinates_smul _ (hw m), v, w]
  simp only [Function.comp_def, he]
  exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).smul contDiff_const |>.add
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).smul contDiff_const)).contDiffOn

/-- The signed scalar reading at the exact flow, with each exterior
reference subtracted before averaging. -/
def scalarNewtonSignal (B : QG.Canonical.Background x) (p q : Test) (a t : ℝ) : ℝ :=
  scalarSignAverage p q a (fun z h => c.hbar * newtonFlowPhase B t z h)

private def scalarPlaneRead (B : QG.Canonical.Background x) (p q : Test)
    (u : (Fin 2 → ℝ) × ℝ) : ℝ :=
  c.hbar * ell c (amplitude c.hbar (momentumPulse q)) (B.flow (scalarPlane c p q u.1) u.2)

private theorem scalarPlaneRead_smooth (B : QG.Canonical.Background x) (p q : Test) :
    ∃ (U : Set (Fin 2 → ℝ)) (T : ℝ), IsOpen U ∧ 0 ∈ U ∧ 0 < T ∧
      ContDiffOn ℝ ∞ (scalarPlaneRead B p q) (U ×ˢ Ioo (-T) T) := by
  let δ := B.small
  have hδ : δ ∈ Ioc 0 B.small := ⟨B.positive.2.1, le_rfl⟩
  have hz : xNorm 6 (scalarPlane c p q 0) ≤ δ := by
    change xNorm 6 ((0 : ℝ) • _ + (0 : ℝ) • _) ≤ δ
    simp only [zero_smul, add_zero]
    have hzero : xWeight 6 (0 : Amp) = 0 := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [xNorm, hzero, QG.Boson.normAmp_zero] using hδ.1.le
  obtain ⟨N⟩ := B.buffer.near 2 (scalarPlane c p q) univ 0 δ isOpen_univ (mem_univ _)
    (scalarPlane_smooth c p q) hz hδ
  refine ⟨N.domain, N.horizon, N.openDomain, N.centre,
    (div_pos B.positive.2.2.1 hδ.1).trans N.timeBuffer, ?_⟩
  apply (contDiffOn_const.mul ((ellPhase c (momentumPulse q)).contDiff.comp_contDiffOn
    (N.planes 0))).congr
  intro u hu
  have hX := ((N.equation u.1 hu.1).2.2.1.2 u.2 (Ioo_subset_Icc_self hu.2)).2.1 0
  exact congrArg (c.hbar * ·) (ellPhase_coordinates _ _ hX).symm

private def scalarLine (r s : ℝ) (a : ℝ) : Fin 2 → ℝ := ![a * r, a * s]

private theorem scalarLine_eq (r s a : ℝ) : scalarLine r s a = a • (![r,s] : Fin 2 → ℝ) := by
  funext i
  fin_cases i <;> rfl

private theorem scalar_signals_plane (B : QG.Canonical.Background x) (p q : Test) (a t : ℝ) :
    scalarNewtonSignal B p q a t =
      (∑ i : Bool, ∑ j : Bool, fairSign j *
        (scalarPlaneRead B p q (scalarLine (fairSign i) (fairSign j) a,t) -
          scalarPlaneRead B p q (scalarLine 0 (fairSign j) a,t))) / 4 := by
  have hp (r s : ℝ) :
      scalarPlane c p q (scalarLine r s a) =
        energyData c ((a * r) • momentumPulse p + (a * s) • momentumPulse q) := by
    simp [scalarPlane, scalarLine, scalar_energyData_add, energyData_smul]
  simp only [scalarNewtonSignal, scalarSignAverage, scalarPlaneRead, hp, mul_zero, zero_smul,
    zero_add, newtonFlowPhase]

private theorem scalar_line_joint_smooth (B : QG.Canonical.Background x) (p q : Test)
    {U : Set (Fin 2 → ℝ)} {T : ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) (hT : 0 < T)
    (hs : ContDiffOn ℝ ∞ (scalarPlaneRead B p q) (U ×ˢ Ioo (-T) T)) (r s : ℝ) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => scalarPlaneRead B p q (scalarLine r s y.1,y.2)) 0 := by
  have hN : U ×ˢ Ioo (-T) T ∈ 𝓝 (0 : (Fin 2 → ℝ) × ℝ) :=
    (hU.prod isOpen_Ioo).mem_nhds ⟨h0, neg_lt_zero.mpr hT, hT⟩
  have h : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (y.1 • (![r,s] : Fin 2 → ℝ), y.2)) :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have h' : ContDiffAt ℝ ∞ (scalarPlaneRead B p q)
      ((0 : ℝ × ℝ).1 • (![r,s] : Fin 2 → ℝ), (0 : ℝ × ℝ).2) := by
    have hc := hs.contDiffAt hN
    change ContDiffAt ℝ ∞ (scalarPlaneRead B p q) ((0 : Fin 2 → ℝ), (0 : ℝ)) at hc
    simpa only [Prod.fst_zero, Prod.snd_zero, zero_smul] using hc
  simpa only [scalarLine_eq, Function.comp_def] using h'.comp (0 : ℝ × ℝ) h.contDiffAt

/-- The common plane buffer gives a genuinely joint smooth scalar signal
on strength and wait in a neighborhood of the vacuum. -/
theorem scalarNewtonSignal_joint_smooth (B : QG.Canonical.Background x) (p q : Test) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => scalarNewtonSignal B p q y.1 y.2) 0 := by
  obtain ⟨U,T,hU,h0,hT,hs⟩ := scalarPlaneRead_smooth B p q
  simp_rw [scalar_signals_plane]
  refine (ContDiffAt.div_const ?_ 4)
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.mul
    ((scalar_line_joint_smooth B p q hU h0 hT hs _ _).sub
      (scalar_line_joint_smooth B p q hU h0 hT hs _ _))

/-- At every wait on one common signed interval, the derivative of the
signed scalar reading with respect to the loading amplitude is exactly zero. -/
theorem scalarNewtonSignal_linear_cancel (B : QG.Canonical.Background x) (p q : Test) :
    ∃ T > (0 : ℝ), ∀ t ∈ Ioo (-T) T, HasDerivAt (fun a => scalarNewtonSignal B p q a t) 0 0 := by
  obtain ⟨U,T,hU,h0,hT,hs⟩ := scalarPlaneRead_smooth B p q
  refine ⟨T,hT,fun t ht => ?_⟩
  have hN : U ×ˢ Ioo (-T) T ∈ 𝓝 ((0 : Fin 2 → ℝ), t) :=
    (hU.prod isOpen_Ioo).mem_nhds ⟨h0, ht⟩
  let F (u : Fin 2 → ℝ) := scalarPlaneRead B p q (u,t)
  have hF : DifferentiableAt ℝ F 0 := by
    have hL : DifferentiableAt ℝ (fun u : Fin 2 → ℝ => (u,t)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    have hD := (hs.contDiffAt hN).differentiableAt (by norm_num)
    have hC : DifferentiableAt ℝ (scalarPlaneRead B p q ∘ fun u : Fin 2 → ℝ => (u,t)) 0 :=
      hD.comp 0 hL
    exact hC
  let A := fderiv ℝ F 0
  have hl (r s : ℝ) : HasDerivAt (fun a => scalarPlaneRead B p q (scalarLine r s a,t))
      (A (![r,s])) 0 := by
    have hline : HasDerivAt (fun a : ℝ => a • (![r,s] : Fin 2 → ℝ)) (![r,s]) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (![r,s] : Fin 2 → ℝ)
    simpa only [scalarLine_eq, A, F, Function.comp_def] using
      hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (zero_smul _ _).symm
  have hdiff (i j : Bool) : HasDerivAt
      (fun a => fairSign j * (scalarPlaneRead B p q (scalarLine (fairSign i) (fairSign j) a,t) -
        scalarPlaneRead B p q (scalarLine 0 (fairSign j) a,t)))
      (fairSign j * A (![fairSign i, 0])) 0 := by
    have he : (![fairSign i, fairSign j] : Fin 2 → ℝ) - ![0, fairSign j] = ![fairSign i,0] := by
      funext k
      fin_cases k <;> simp
    rw [← he, map_sub]
    exact ((hl _ _).sub (hl _ _)).const_mul _
  have ht' := (HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset Bool)) =>
    HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset Bool)) => hdiff i j).div_const 4
  rw [show (∑ i : Bool, ∑ j : Bool, fairSign j * A (![fairSign i, 0])) / 4 = 0 by
    simp only [Fintype.sum_bool, fairSign, Bool.false_eq_true, ite_false, ite_true]
    ring] at ht'
  simpa only [scalar_signals_plane, Finset.sum_apply] using ht'

/-- Simultaneously exchanging both signs negates the scalar average. -/
theorem scalarNewtonSignal_odd_amplitude (B : QG.Canonical.Background x) (p q : Test) (a t : ℝ) :
    scalarNewtonSignal B p q (-a) t = -scalarNewtonSignal B p q a t := by
  simp only [scalarNewtonSignal, scalarSignAverage, Fintype.sum_bool, fairSign,
    Bool.false_eq_true, ite_false, ite_true, mul_neg, mul_one, neg_mul, neg_neg]
  ring

private theorem quadratic_taylor_of_odd {f : ℝ → ℝ} {t K : ℝ} (ht : 0 < t)
    (hs : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 3 f s)
    (hodd : (fun s => f (-s)) =ᶠ[𝓝 0] (fun s => -f s))
    (hK : ∀ s ∈ Icc 0 t, |iteratedDeriv 3 f s| ≤ K) :
    |f t - t * deriv f 0| ≤ K * t^3 / 2 := by
  have hzero : f 0 = 0 := by
    have hz := hodd.self_of_nhds
    simp only [neg_zero] at hz
    linarith
  have htwo : iteratedDeriv 2 f 0 = 0 := by
    have h := hodd.iteratedDeriv_eq 2
    rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg] at h
    simp only [neg_zero, neg_sq, one_pow, one_smul] at h
    linarith
  have hmem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hu := uniqueDiffOn_Icc ht
  have hchange (n : ℕ) (hn : n ≤ 3) {s : ℝ} (hm : s ∈ Icc 0 t) :
      iteratedDerivWithin n f (Icc 0 t) s = iteratedDeriv n f s := by
    exact iteratedDerivWithin_eq_iteratedDeriv hu ((hs s hm).of_le (by exact_mod_cast hn)) hm
  have hTaylor : taylorWithinEval f 2 (Icc 0 t) 0 t = t * deriv f 0 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hchange 0 (by decide) hmem, hchange 1 (by decide) hmem,
      hchange 2 (by decide) hmem, hzero, htwo, iteratedDeriv_one]
  have he := taylor_mean_remainder_bound (n := 2) ht.le
    (fun s hs' => (hs s hs').contDiffWithinAt) (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩)
    (fun s hm => by simpa only [hchange 3 le_rfl hm, Real.norm_eq_abs] using hK s hm)
  rw [hTaylor] at he
  norm_num [Real.norm_eq_abs] at he
  exact he

private theorem scalar_iteratedDeriv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (z : ℝ × ℝ) (g : ℝ →L[ℝ] ℝ × ℝ) (t : ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ n f (z + g t)) :
    iteratedDeriv n (fun u => f (z + g u)) t =
      iteratedFDeriv ℝ n f (z + g t) (fun _ => g 1) := by
  let D (y : ℝ × ℝ) := f (z + y)
  have hD : ContDiffAt ℝ n D (g t) :=
    hf.comp (g t) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨S, hS, hDS⟩ := hD.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUS, hU, ht⟩ := mem_nhds_iff.mp hS
  have hV : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n (D ∘ g) t _ = _
  rw [← iteratedFDerivWithin_of_isOpen n hV (show t ∈ g ⁻¹' U from ht),
    g.iteratedFDerivWithin_comp_right (hDS.mono hUS) hU.uniqueDiffOn hV.uniqueDiffOn ht le_rfl,
    iteratedFDerivWithin_of_isOpen n hU ht]
  change iteratedFDeriv ℝ n (fun y => f (z + y)) (g t) _ = _
  rw [iteratedFDeriv_comp_add_left]
  rfl

private def timeAxis : ℝ →L[ℝ] ℝ × ℝ :=
  (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

private def amplitudeAxis : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)

private theorem partial_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (a t : ℝ) (n : ℕ) (hf : ContDiffAt ℝ n f (a,t)) :
    iteratedDeriv n (fun s => f (a,s)) t =
      iteratedFDeriv ℝ n f (a,t) (fun _ => (0,1)) := by
  simpa [timeAxis] using scalar_iteratedDeriv_affine (f := f) (a,0) timeAxis t n
    (by simpa [timeAxis] using hf)

private theorem partial_amplitude {f : ℝ × ℝ → ℝ} (a t : ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ n f (a,t)) :
    iteratedDeriv n (fun u => f (u,t)) a =
      iteratedFDeriv ℝ n f (a,t) (fun _ => (1,0)) := by
  simpa [amplitudeAxis] using scalar_iteratedDeriv_affine (f := f) (0,t) amplitudeAxis a n
    (by simpa [amplitudeAxis] using hf)

private def directional (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  fderiv ℝ f y v

private theorem directional_smooth {f : ℝ × ℝ → ℝ} {y v : ℝ × ℝ} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ (n + 1) f y) : ContDiffAt ℝ n (directional v f) y :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem directional_iterate_eq {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (v : ℝ × ℝ) (n : ℕ) (hf : ContDiffAt ℝ (n : ℕ∞ω) f y) :
    (directional v)^[n] f y = iteratedFDeriv ℝ n f y (fun _ => v) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : ContDiffAt ℝ ((n : ℕ∞ω) + 1) f y := by simpa using hf
    have h' : ContDiffAt ℝ (n : ℕ∞ω) (fderiv ℝ f) y := h.fderiv_right le_rfl
    rw [Function.iterate_succ_apply, ih (directional_smooth h), iteratedFDeriv_succ_apply_right]
    exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ =>
      A (fun _ => v)) ((ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left h' le_rfl)

private theorem directional_comm {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f y) (u v : ℝ × ℝ) :
    directional u (directional v f) y = directional v (directional u f) y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have he (a b : ℝ × ℝ) : directional a (directional b f) y =
      fderiv ℝ (fderiv ℝ f) y a b := by
    change (fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ b ∘ fderiv ℝ f) y) a = _
    rw [((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl
  rw [he, he]
  exact (hf.isSymmSndFDerivAt (by simp)).eq u v

private theorem directional_congr {f g : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (h : f =ᶠ[𝓝 y] g) (v : ℝ × ℝ) : directional v f =ᶠ[𝓝 y] directional v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) hz

private theorem directional_comm_three {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hf : ContDiffAt ℝ 4 f y) (u v : ℝ × ℝ) :
    directional u ((directional v)^[3] f) y = (directional v)^[3] (directional u f) y := by
  have h₁ : ContDiffAt ℝ 3 (directional v f) y :=
    directional_smooth (hf.of_le (by decide))
  have h₂ : ContDiffAt ℝ 2 (directional v (directional v f)) y :=
    directional_smooth (h₁.of_le (by decide))
  have hmid : directional u (directional v (directional v f)) =ᶠ[𝓝 y]
      directional v (directional u (directional v f)) := by
    filter_upwards [h₁.eventually (by decide)] with z hz
    exact directional_comm (hz.of_le (by decide)) u v
  have hinner : directional u (directional v f) =ᶠ[𝓝 y] directional v (directional u f) := by
    filter_upwards [hf.eventually (by decide)] with z hz
    exact directional_comm (hz.of_le (by decide)) u v
  exact (directional_comm h₂ u v).trans ((directional_congr hmid v).self_of_nhds.trans
    (directional_congr (directional_congr hinner v) v).self_of_nhds)

private theorem cubic_taylor_of_odd {f : ℝ → ℝ} {a K : ℝ} (ha : 0 < a)
    (hs : ∀ s ∈ Icc 0 a, ContDiffAt ℝ 3 f s)
    (hodd : ∀ s, f (-s) = -f s) (h₁ : deriv f 0 = 0)
    (hK : ∀ s ∈ Icc 0 a, |iteratedDeriv 3 f s| ≤ K) : |f a| ≤ K * a^3 / 2 := by
  simpa only [h₁, mul_zero, sub_zero] using quadratic_taylor_of_odd ha hs
    (Eventually.of_forall hodd) hK

private theorem scalar_mixed_deriv_zero {S : ℝ × ℝ → ℝ} {t : ℝ}
    (hS : ContDiffAt ℝ 4 S (0,t))
    (hZero : (fun s => directional (1,0) S (0,s)) =ᶠ[𝓝 t] (fun _ => 0)) :
    directional (1,0) ((directional (0,1))^[3] S) (0,t) = 0 := by
  let H := directional (1,0) S
  have hH : ContDiffAt ℝ 3 H (0,t) := directional_smooth (hS.of_le (by decide))
  calc
    _ = (directional (0,1))^[3] H (0,t) := directional_comm_three hS (1,0) (0,1)
    _ = iteratedFDeriv ℝ 3 H (0,t) (fun _ => (0,1)) := directional_iterate_eq (0,1) 3 hH
    _ = iteratedDeriv 3 (fun s => H (0,s)) t := (partial_time 0 t 3 hH).symm
    _ = 0 := hZero.iteratedDeriv_eq 3 |>.trans iteratedDeriv_const_zero

set_option maxHeartbeats 1000000 in
private theorem scalar_third_time_of_smooth (F : ℝ → ℝ → ℝ)
    (hSmooth : ContDiffAt ℝ 6 (fun y : ℝ × ℝ => F y.1 y.2) 0)
    (hLinear : ∃ T > (0 : ℝ), ∀ t ∈ Ioo (-T) T, HasDerivAt (fun a => F a t) 0 0)
    (hOddF : ∀ a t, F (-a) t = -F a t) :
    ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ a t : ℝ, 0 < a → a < r → |t| < r →
      |iteratedDeriv 3 (F a) t| ≤ K * a^3 := by
  let S (y : ℝ × ℝ) := F y.1 y.2
  let d : ℝ × ℝ := (0,1)
  let w : ℝ × ℝ := (1,0)
  let G := (directional d)^[3] S
  have hS : ContDiffAt ℝ 6 S 0 := hSmooth
  have hG {y : ℝ × ℝ} (hy : ContDiffAt ℝ 6 S y) : ContDiffAt ℝ 3 G y := by
    have h₁ : ContDiffAt ℝ 5 (directional d S) y := directional_smooth (hy.of_le (by decide))
    have h₂ : ContDiffAt ℝ 4 (directional d (directional d S)) y :=
      directional_smooth (h₁.of_le (by decide))
    exact directional_smooth (h₂.of_le (by decide))
  have hCont : ContinuousAt (fun y => |iteratedFDeriv ℝ 3 G y (fun _ => w)|) 0 := by
    let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => ℝ × ℝ) ℝ (fun _ => w)
    have hh := (hG hS).continuousAt_iteratedFDeriv (k := 3) (by decide)
    exact (eval.continuous.continuousAt.comp hh).abs
  let K := |iteratedFDeriv ℝ 3 G 0 (fun _ => w)| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hD : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), |iteratedFDeriv ℝ 3 G y (fun _ => w)| < K :=
    hCont.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨R,hR,hLoc⟩ := Metric.eventually_nhds_iff.mp ((hS.eventually (by decide)).and hD)
  obtain ⟨T,hT,hLin⟩ := hLinear
  let r := min R T
  refine ⟨K, hK, r, lt_min hR hT, fun a t ha har htr => ?_⟩
  have hLoc' {a t : ℝ} (ha : |a| < R) (ht : |t| < R) :
      ContDiffAt ℝ 6 S (a,t) ∧ |iteratedFDeriv ℝ 3 G (a,t) (fun _ => w)| < K :=
    hLoc (by simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
      using max_lt ha ht)
  have htrR : |t| < R := htr.trans_le (min_le_left _ _)
  have htrT : |t| < T := htr.trans_le (min_le_right _ _)
  have hS₀ := (hLoc' (a := 0) (by simpa only [abs_zero] using hR) htrR).1
  have hAmp : deriv (fun a => G (a,t)) 0 = 0 := by
    have hEq : (fun s => directional w S (0,s)) =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp htrR).1 (abs_lt.mp htrR).2,
        Ioo_mem_nhds (abs_lt.mp htrT).1 (abs_lt.mp htrT).2] with s hs hs'
      have h := (hLoc' (a := 0) (by simpa only [abs_zero] using hR) (abs_lt.mpr hs)).1
      have hp := partial_amplitude (f := S) 0 s 1 (h.of_le (by decide))
      rw [iteratedDeriv_one, iteratedFDeriv_one_apply] at hp
      exact hp.symm.trans (hLin s hs').deriv
    have he := partial_amplitude (f := G) 0 t 1 ((hG hS₀).of_le (by decide))
    rw [iteratedDeriv_one, iteratedFDeriv_one_apply] at he
    exact he.trans (scalar_mixed_deriv_zero (hS₀.of_le (by decide)) hEq)
  let g (a : ℝ) := iteratedDeriv 3 (F a) t
  have hg (u : ℝ) (hu : |u| < R) : g u = G (u,t) := by
    have h : ContDiffAt ℝ 3 S (u,t) := (hLoc' hu htrR).1.of_le (by decide)
    exact (partial_time u t 3 h).trans (directional_iterate_eq d 3 h).symm
  have hOdd (u : ℝ) : g (-u) = -g u := by
    change iteratedDeriv 3 (F (-u)) t = _
    rw [show F (-u) = fun s => -F u s from funext (hOddF u), iteratedDeriv_fun_neg]
  have hDiff (u : ℝ) (hu : |u| < R) : ContDiffAt ℝ 3 (fun a => G (a,t)) u :=
    (hG (hLoc' hu htrR).1).comp u (contDiffAt_id.prodMk contDiffAt_const)
  have hs (u : ℝ) (hu : u ∈ Icc 0 a) : |u| < R := by
    rw [abs_of_nonneg hu.1]
    exact (hu.2.trans_lt har).trans_le (min_le_left _ _)
  have he : (fun a => G (a,t)) =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const
      (show |(0 : ℝ)| < R by simpa only [abs_zero])] with u hu
    exact (hg u hu).symm
  have hder : deriv g 0 = 0 := (he.deriv_eq.symm.trans hAmp)
  have hsmall (u : ℝ) (hu : u ∈ Icc 0 a) : ContDiffAt ℝ 3 g u := by
    apply (hDiff u (hs u hu)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const (hs u hu)] with s hs
    exact hg s hs
  have hbound (u : ℝ) (hu : u ∈ Icc 0 a) : |iteratedDeriv 3 g u| ≤ K := by
    have hEq : g =ᶠ[𝓝 u] (fun a => G (a,t)) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const (hs u hu)] with s hs
      exact hg s hs
    rw [hEq.iteratedDeriv_eq 3, partial_amplitude u t 3 (hG (hLoc' (hs u hu) htrR).1)]
    exact (hLoc' (hs u hu) htrR).2.le
  exact (cubic_taylor_of_odd ha hsmall hOdd hder hbound).trans
    (div_le_self (mul_nonneg hK.le (pow_nonneg ha.le _)) (by norm_num))

/-- Joint smoothness on the selected flow, the exact sign exchange, and
cancellation along the full vacuum time axis give the uniform cubic
bound for the third time derivative on a common signed slab. -/
theorem scalarNewtonSignal_third_time (B : QG.Canonical.Background x) (p q : Test) :
    ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ a t : ℝ, 0 < a → a < r → |t| < r →
      |iteratedDeriv 3 (scalarNewtonSignal B p q a) t| ≤ K * a^3 :=
  scalar_third_time_of_smooth (scalarNewtonSignal B p q)
    ((scalarNewtonSignal_joint_smooth B p q).of_le (by simp))
    (scalarNewtonSignal_linear_cancel B p q) (scalarNewtonSignal_odd_amplitude B p q)

/-- The time Taylor step consumes the time-reversal germ, the signed
quartic initial force with fifth-order error, and the uniform cubic
third-time-derivative bound. It uses the same two positive settings
as the Newton phase limits. -/
theorem scalarNewtonSignal_remainder_of_time_derivatives
    (B : QG.Canonical.Background x) (p q : Test) {K : ℝ}
    (hodd : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (fun s => scalarNewtonSignal B p q a (-s)) =ᶠ[𝓝 0]
        (fun s => -scalarNewtonSignal B p q a s))
    (hinit : ∀ᶠ a : ℝ in 𝓝[>] 0,
      |deriv (scalarNewtonSignal B p q a) 0 + 14 * Real.pi * c.G * linkEnergy q p * a^3| ≤
        K * a^5)
    (hthird : ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      ∀ s ∈ Icc 0 y.2, |iteratedDeriv 3 (scalarNewtonSignal B p q y.1) s| ≤ K * y.1^3) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      |scalarNewtonSignal B p q y.1 y.2 + 14 * Real.pi * c.G * linkEnergy q p * y.1^3 * y.2|
        ≤ K * y.1^3 * y.2^3 / 2 + K * y.1^5 * y.2 := by
  let S := scalarNewtonSignal B p q
  have hsmooth : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => S y.1 y.2) 0 :=
    (scalarNewtonSignal_joint_smooth B p q).of_le (by simp)
  have hloc := hsmooth.eventually (by decide)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp hloc
  have hP : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ |a| < r := by
    have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    exact hp.and (continuous_abs.continuousAt.continuousWithinAt.eventually_lt_const
      (show |(0 : ℝ)| < r by simpa only [abs_zero]))
  filter_upwards [((hodd.and hinit).prod_mk hP), hP.prod_mk hP, hthird] with y hH hy h3
  have hy₂ := hy.2.1
  have hc (s : ℝ) (hs : s ∈ Icc 0 y.2) : ContDiffAt ℝ 3 (S y.1) s := by
    have hdist : dist (y.1,s) (0 : ℝ × ℝ) < r := by
      rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero, abs_of_nonneg hs.1]
      exact max_lt hy.1.2 (hs.2.trans_lt (le_abs_self _ |>.trans_lt hy.2.2))
    have hL : ContDiffAt ℝ 3 (fun v : ℝ => (y.1,v)) s :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hR hdist).comp s hL
  have hrate := quadratic_taylor_of_odd hy₂ hc hH.1.1 h3
  let Q := 14 * Real.pi * c.G * linkEnergy q p
  have he :
      S y.1 y.2 + Q * y.1^3 * y.2 =
        (S y.1 y.2 - y.2 * deriv (S y.1) 0) + y.2 * (deriv (S y.1) 0 + Q * y.1^3) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hrate ?_)
  rw [abs_mul, abs_of_pos hy₂]
  simpa only [mul_comm y.2] using mul_le_mul_of_nonneg_left hH.1.2 hy₂.le

/-- The signed scalar phase has the Newton remainder on the exact elapsed
flow once the signed initial slope and time reversal have been identified. -/
theorem scalarNewtonSignal_newton_remainder
    (B : QG.Canonical.Background x) (p q : Test) (hlink : 0 < linkEnergy q p)
    (hodd : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (fun s => scalarNewtonSignal B p q a (-s)) =ᶠ[𝓝 0]
        (fun s => -scalarNewtonSignal B p q a s))
    (hinit : ∃ K > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      |deriv (scalarNewtonSignal B p q a) 0 + 14 * Real.pi * c.G * linkEnergy q p * a^3| ≤
        K * a^5) :
    ∃ K > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      let D := 14 * Real.pi * y.1^3 * y.2 * linkEnergy q p
      |scalarNewtonSignal B p q y.1 y.2 + D * c.G| ≤
        D * (K * (y.1^2 + y.2^2)) := by
  obtain ⟨Ki,hKi,hi⟩ := hinit
  obtain ⟨Kt,hKt,r,hr,hT⟩ := scalarNewtonSignal_third_time B p q
  let K := max Ki Kt
  have hK : 0 < K := hKi.trans_le (le_max_left _ _)
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hray : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ |s| < r :=
    hp.and (continuous_abs.continuousAt.continuousWithinAt.eventually_lt_const
      (show |(0 : ℝ)| < r by simpa only [abs_zero]))
  have hthird : ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      ∀ s ∈ Icc 0 y.2, |iteratedDeriv 3 (scalarNewtonSignal B p q y.1) s| ≤ K * y.1^3 := by
    filter_upwards [hray.prod_mk hray] with y hy s hs
    have ht : |s| < r := by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((le_abs_self _).trans_lt hy.2.2)
    exact (hT _ _ hy.1.1 ((le_abs_self _).trans_lt hy.1.2) ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hy.1.1.le _))
  have hinit' : ∀ᶠ a : ℝ in 𝓝[>] 0,
      |deriv (scalarNewtonSignal B p q a) 0 + 14 * Real.pi * c.G * linkEnergy q p * a^3| ≤
        K * a^5 := by
    filter_upwards [hi,hp] with a h ha
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha.le _))
  let d := 14 * Real.pi * linkEnergy q p
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨K / d, div_pos hK hd, ?_⟩
  filter_upwards [scalarNewtonSignal_remainder_of_time_derivatives B p q hodd hinit' hthird,
    hp.prod_mk hp] with y h hy
  have hA : 0 ≤ K * y.1^3 * y.2^3 := by obtain ⟨_,_⟩ := hy; positivity
  calc
    _ = |scalarNewtonSignal B p q y.1 y.2 + 14 * Real.pi * c.G * linkEnergy q p * y.1^3 * y.2| := by
      congr 1
      ring
    _ ≤ K * y.1^3 * y.2^3 / 2 + K * y.1^5 * y.2 := h
    _ ≤ K * y.1^3 * y.2^3 + K * y.1^5 * y.2 := by linarith
    _ = _ := by
      have he : (14 * Real.pi * y.1^3 * y.2 * linkEnergy q p) = d * (y.1^3 * y.2) := by
        dsimp only [d]
        ring
      rw [he]
      field_simp [hd.ne']
      ring

end QG.Scalar.Laboratory
