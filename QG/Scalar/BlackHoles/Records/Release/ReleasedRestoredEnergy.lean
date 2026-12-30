import QG.Scalar.BlackHoles.Records.Release.ReleasedEnergyMoments
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral
import QG.Scalar.Measurements.NullFaces.Operators.FaceReplacingProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Restore the regular left energy of the original occupied dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace SchwartzMap Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding bandProject blockVector
open QG.Canonical.BH (bandProject blockVector)
open QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven

namespace QG.Scalar.Records

open private releaseEnergyWeight releaseEnergyWeight_borel
  from QG.Scalar.BlackHoles.Records.Release.ReleasedEnergyMoments

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private def centeredClip (a s : ℝ) (n : ℕ) (e : ℝ) : ℂ :=
  ((min a |e - s| ^ n : ℝ) : ℂ)

private theorem centeredClip_borel {X : Type} [MeasurableSpace X] {e : X → ℝ}
    (he : Measurable e) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) (n : ℕ) :
    IsBoundedBorel (fun z => centeredClip a s n (e z)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    ((measurable_const.min (he.sub measurable_const).abs).pow_const _), a ^ n, fun z => ?_⟩
  change ‖((min a |e z - s| ^ n : ℝ) : ℂ)‖ ≤ a ^ n
  have hn : 0 ≤ min a |e z - s| := le_min ha (abs_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn _)]
  exact pow_le_pow_left₀ hn (min_le_left _ _) n

/-- Clipped centered moments of the untranslated line price, including the
actual clock speed of this dyad. This reads the original right leg. -/
def releaseRestoredLineMoment (R : ℝ) (j n : ℕ) : Op (B.clock.H j) :=
  (B.clock.join j).right.pull (B.clock.line.P.bounded
    (fun p => centeredClip (R / 50) 0 n (clockSpeed B.clock.s j * p)))

/-- Centered moments of the raw exterior generator on the same joined
carrier. The exterior spectrum is the one in `highGenerator`. -/
def releaseUnwoundClockMoment (R : ℝ) (j n : ℕ) (D : Spectrum (B.clock.H j)) :
    Op (B.clock.H j) :=
  D.bounded (centeredClip (R / 50) R n)

private def exteriorLabel (j : ℕ) (z : ℝ × ℝ) : ℝ :=
  z.1 + clockSpeed B.clock.s j * z.2

private theorem exteriorLabel_measurable (j : ℕ) : Measurable (exteriorLabel B j) :=
  measurable_fst.add (measurable_const.mul measurable_snd)

/-- Compatibility on one column of the original regular dyad. The
coordinates are the regular left energy and the original right momentum.
The sum uses the native speed. These identities concern one vector at a
time so no commutation across the original and added sectors is assumed. -/
structure RestoredClockColumn (j : ℕ) (D : Spectrum (B.clock.H j))
    (v : (B.clock.H j).E) where
  joint : Spectral (B.clock.H j) (ℝ × ℝ)
  left : ∀ g : ℝ → ℂ, IsBoundedBorel g →
    joint.bounded (g ∘ Prod.fst) v = (B.clock.join j).left.pull (B.clock.data.C.bounded g) v
  line : ∀ g : ℝ → ℂ, IsBoundedBorel g →
    joint.bounded (g ∘ Prod.snd) v = (B.clock.join j).right.pull (B.clock.line.P.bounded g) v
  exterior : Measure.map (exteriorLabel B j) (joint.law v) = D.law v

private theorem clipped_split {a X Y Z : ℝ} (ha : 0 ≤ a)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h : X ≤ Y + Z) :
    min a X ≤ min a Y + min a Z := by
  by_cases hy : a ≤ Y
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min ha hZ))
  by_cases hz : a ≤ Z
  · rw [min_eq_left hz]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min ha hY))
  rw [min_eq_right (le_of_lt (lt_of_not_ge hy)), min_eq_right (le_of_lt (lt_of_not_ge hz))]
  exact (min_le_right _ _).trans h

private theorem restoredClip_split (R : ℝ) (hR : 0 ≤ R) (e p : ℝ) (n : ℕ) :
    ‖centeredClip (R / 50) R n e‖ ^ 2 ≤
      (2 : ℝ) ^ (2 * n) * (‖centeredClip (R / 50) R n (e + p)‖ ^ 2 +
        ‖centeredClip (R / 50) 0 n p‖ ^ 2) := by
  have hX : |e - R| ≤ |e + p - R| + |p - 0| := by
    simpa only [sub_zero, show e + p - R - p = e - R by ring] using
      abs_sub (e + p - R) p
  let a := R / 50
  let X := min a |e - R|
  let Y := min a |e + p - R|
  let Z := min a |p - 0|
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hX₀ : 0 ≤ X := le_min ha (abs_nonneg _)
  have hY₀ : 0 ≤ Y := le_min ha (abs_nonneg _)
  have hZ₀ : 0 ≤ Z := le_min ha (abs_nonneg _)
  have hXY : X ≤ 2 * max Y Z := by
    refine (clipped_split ha (abs_nonneg _) (abs_nonneg _) hX).trans ?_
    linarith [le_max_left Y Z, le_max_right Y Z]
  have hMax : max Y Z ^ (2 * n) ≤ Y ^ (2 * n) + Z ^ (2 * n) := by
    rcases le_total Y Z with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hY₀ _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hZ₀ _)
  change ‖((X ^ n : ℝ) : ℂ)‖ ^ 2 ≤
    (2 : ℝ) ^ (2 * n) * (‖((Y ^ n : ℝ) : ℂ)‖ ^ 2 + ‖((Z ^ n : ℝ) : ℂ)‖ ^ 2)
  rw [Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hX₀ _), abs_of_nonneg (pow_nonneg hY₀ _),
    abs_of_nonneg (pow_nonneg hZ₀ _)]
  simp only [← pow_mul, Nat.mul_comm n 2]
  exact (pow_le_pow_left₀ hX₀ hXY _).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hMax (by positivity))

private theorem spectral_bounded_norm_sq {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) {g : X → ℂ} (hg : IsBoundedBorel g) (u : H.E) :
    ‖S.bounded g u‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂S.law u := by
  apply graphNorm S hg.1
  rw [S.agrees _ hg]
  exact ⟨Submodule.mem_top, rfl⟩

set_option maxHeartbeats 1300000 in
/-- Restoring the regular left energy costs the actual line momentum
power as well as the unwound generator power. The regular band is exactly
the one used by the original release moment. -/
theorem releaseEnergyMoment_sq_le_unwound_line (R : ℝ) (hR : 0 ≤ R) (j n : ℕ)
    (D : Spectrum (B.clock.H j)) (v : (B.clock.H j).E)
    (K : RestoredClockColumn B j D v) :
    ‖releaseEnergyMoment B R j n v‖ ^ 2 ≤
      (2 : ℝ) ^ (2 * n) * (‖releaseUnwoundClockMoment B R j n D v‖ ^ 2 +
        ‖releaseRestoredLineMoment B R j n v‖ ^ 2) := by
  let a := R / 50
  let speed := clockSpeed B.clock.s j
  let g := releaseEnergyWeight R j n
  let u := fun z : ℝ × ℝ => centeredClip a R n (z.1 + speed * z.2)
  let p := fun z : ℝ × ℝ => centeredClip a 0 n (speed * z.2)
  let μ := K.joint.law v
  let : IsFiniteMeasure μ := K.joint.finite v
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg := releaseEnergyWeight_borel R hR j n
  obtain ⟨M, hM⟩ := hg.2
  have hgb : IsBoundedBorel (g ∘ Prod.fst : ℝ × ℝ → ℂ) :=
    ⟨hg.1.comp measurable_fst, M, fun z => hM z.1⟩
  have hu : IsBoundedBorel u :=
    centeredClip_borel (measurable_fst.add (measurable_const.mul measurable_snd)) ha R n
  have hp : IsBoundedBorel p :=
    centeredClip_borel (measurable_const.mul measurable_snd) ha 0 n
  have hP : K.joint.bounded p v = releaseRestoredLineMoment B R j n v :=
    K.line (fun p => centeredClip a 0 n (speed * p))
      (centeredClip_borel (measurable_const.mul measurable_id) ha 0 n)
  have hClip : IsBoundedBorel (centeredClip a R n) := centeredClip_borel measurable_id ha R n
  have hU : ‖releaseUnwoundClockMoment B R j n D v‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μ := by
    rw [releaseUnwoundClockMoment, spectral_bounded_norm_sq _ hClip, ← K.exterior,
      integral_map (exteriorLabel_measurable B j).aemeasurable
        (hClip.1.norm.pow_const 2).aestronglyMeasurable]
    rfl
  rw [releaseEnergyMoment, ← K.left g hg, hU, ← hP]
  change ‖K.joint.bounded (g ∘ Prod.fst) v‖ ^ 2 ≤
    (2 : ℝ) ^ (2 * n) * ((∫ z, ‖u z‖ ^ 2 ∂μ) + ‖K.joint.bounded p v‖ ^ 2)
  rw [spectral_bounded_norm_sq _ hgb, spectral_bounded_norm_sq _ hp]
  have hi {s : ℝ × ℝ → ℂ} (hs : IsBoundedBorel s) : Integrable (fun z => ‖s z‖ ^ 2) μ := by
    obtain ⟨M, hM⟩ := hs.2
    apply (integrable_const (M ^ 2)).mono'
      ((hs.1.norm.pow_const _).aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM z) _
  rw [← integral_add (hi hu) (hi hp), ← integral_const_mul]
  apply integral_mono (hi hgb) ((hi hu).add (hi hp) |>.const_mul _)
  intro z
  change ‖g z.1‖ ^ 2 ≤ (2 : ℝ) ^ (2 * n) * (‖u z‖ ^ 2 + ‖p z‖ ^ 2)
  by_cases hz : z.1 ∈ Icc (r j / 2) (2 * r j)
  · simpa only [Function.comp_apply, g, releaseEnergyWeight, indicator_of_mem hz,
      u, p, centeredClip, a] using restoredClip_split R hR z.1 (speed * z.2) n
  · change ‖releaseEnergyWeight R j n z.1‖ ^ 2 ≤ _
    rw [releaseEnergyWeight, indicator_of_notMem hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity


/-- The raw exterior spectrum in the canonical high-clock witness, before
its saturation and spatial switch are applied. -/
def releaseExteriorSpectrum (j : ℕ) (hj : B.clock.s.floor ≤ j) : Spectrum (B.clock.H j) :=
  (Classical.choose_spec (B.clock.clock j hj)).2.choose

/-- On the original regular band the native exterior phase carries both
the regular-energy and line-momentum phases on their respective legs. -/
theorem releaseExteriorSpectrum_pair_phase (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (t : ℝ) (u : x.H.E) (v : B.clock.line.H.E)
    (hBand : bandProject B.clock.data j u = u) :
    (releaseExteriorSpectrum B j hj).bounded (forward 1 t) ((B.clock.join j).pair u v) =
      (B.clock.join j).pair (B.clock.data.C.bounded (forward 1 t) u)
        (B.clock.line.P.bounded (forward 1 (clockSpeed B.clock.s j * t)) v) := by
  let d := B.clock.data
  let E := d.C.P (Icc (r j / 2) (2 * r j))
  let U := d.C.bounded (forward 1 t)
  have hP : Commute d.P U :=
    QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C ⟨d.projected.2.1, d.projected.1⟩
      d.form.2.2.1 (forwardBB 1 t)
  have hEcut (X : Set ℝ) (hX : MeasurableSet X) : Commute E (d.C.P X) := by
    show E * d.C.P X = d.C.P X * E
    rw [← d.C.inter _ _ measurableSet_Icc hX, ← d.C.inter _ _ hX measurableSet_Icc, inter_comm]
  have hE : Commute E U := by
    apply QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C _ hEcut (forwardBB 1 t)
    refine ⟨?_, d.C.symm _ measurableSet_Icc⟩
    change d.C.P _ * d.C.P _ = E
    rw [← d.C.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]
  have hEU : Commute (bandProject d j) U := hE.mul_left hP
  have hBandTime :
      bandProject B.clock.data j (B.clock.data.C.bounded (forward 1 t) u) =
        B.clock.data.C.bounded (forward 1 t) u := by
    change ((bandProject d j) * U) u = U u
    rw [hEU.eq, mul_apply_eq_comp, hBand]
  unfold releaseExteriorSpectrum
  rw [(Classical.choose_spec (B.clock.clock j hj)).2.choose_spec.1 t u v]
  simp only [hBandTime, sub_apply, one_apply_eq_self, hBand, sub_self, smul_zero, add_zero]

private theorem bandProject_idempotent (j : ℕ) :
    bandProject B.clock.data j * bandProject B.clock.data j = bandProject B.clock.data j := by
  let d := B.clock.data
  let E := d.C.P (Icc (r j / 2) (2 * r j))
  have hE : E * E = E := by
    change d.C.P _ * d.C.P _ = _
    rw [← d.C.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]
  have hComm : Commute d.P E := d.form.2.2.1 _ measurableSet_Icc
  change (E * d.P) * (E * d.P) = E * d.P
  rw [hComm.mul_mul_mul_comm E d.P, hE, d.projected.2.1]

/-- The joint spectral resolution of the original left energy and right
line momentum, before any exterior switch or saturation. -/
def releaseClockJointSpectrum (j : ℕ) : Spectral (B.clock.H j) (ℝ × ℝ) :=
  QG.Scalar.Laboratory.faceJointQuadratureSpectrum (B.clock.join j)
    B.clock.data.C B.clock.line.P

private theorem releaseClockJoint_bounded (j : ℕ) {g h : ℝ → ℂ}
    (hg : IsBoundedBorel g) (hh : IsBoundedBorel h) :
    (releaseClockJointSpectrum B j).bounded (fun p => g p.1 * h p.2) =
      (B.clock.join j).left.pull (B.clock.data.C.bounded g) *
        (B.clock.join j).right.pull (B.clock.line.P.bounded h) :=
  (QG.Scalar.Laboratory.faceJointQuadrature_exists (B.clock.join j)
    B.clock.data.C B.clock.line.P).choose_spec.2 hg hh

private theorem spectrum_bounded_one {H : Hilbert} (T : Spectrum H) :
    T.bounded (1 : ℝ → ℂ) = 1 :=
  ContinuousLinearMap.ext (boundedOne T)

/-- The right marginal is the native line momentum acting on the whole
joined carrier. -/
def releaseRightMomentumSpectrum (j : ℕ) : Spectrum (B.clock.H j) :=
  (marginal (releaseClockJointSpectrum B j) measurable_snd).spectral

theorem releaseRightMomentum_bounded (j : ℕ) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    (releaseRightMomentumSpectrum B j).bounded g =
      (B.clock.join j).right.pull (B.clock.line.P.bounded g) := by
  rw [releaseRightMomentumSpectrum, marginalBounded _ measurable_snd hg]
  simpa only [Pi.one_apply, one_mul, spectrum_bounded_one,
    (B.clock.join j).left.total, Function.comp_def] using
    releaseClockJoint_bounded B j (bbOne (X := ℝ)) hg

/-- The native exterior phase identifies its full Borel law on every
column in the original regular band. The product construction applies to
the entire joined band, including non-product comparison profiles. -/
theorem restoredClockColumn_of_regular_band (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (v : (B.clock.H j).E)
    (hv : (B.clock.join j).left.pull (bandProject B.clock.data j) v = v) :
    Nonempty (RestoredClockColumn B j (releaseExteriorSpectrum B j hj) v) := by
  let W := B.clock.join j
  let C := B.clock.data.C
  let P := B.clock.line.P
  let E := bandProject B.clock.data j
  let D := releaseExteriorSpectrum B j hj
  let S := releaseClockJointSpectrum B j
  have hL (g : ℝ → ℂ) (hg : IsBoundedBorel g) :
      S.bounded (g ∘ Prod.fst) v = W.left.pull (C.bounded g) v := by
    have he := DFunLike.congr_fun (releaseClockJoint_bounded B j hg (bbOne (X := ℝ))) v
    simpa only [Pi.one_apply, mul_one, spectrum_bounded_one,
      (B.clock.join j).right.total, Function.comp_def] using he
  have hR (g : ℝ → ℂ) (hg : IsBoundedBorel g) :
      S.bounded (g ∘ Prod.snd) v = W.right.pull (P.bounded g) v := by
    rw [← marginalBounded S measurable_snd hg]
    exact DFunLike.congr_fun (releaseRightMomentum_bounded B j hg) v
  let q := exteriorLabel B j
  let A := (marginal S (exteriorLabel_measurable B j)).spectral
  have hPhase (t : ℝ) : A.bounded (forward 1 t) * W.left.pull E =
      D.bounded (forward 1 t) * W.left.pull E := by
    have hChar : forward 1 t ∘ q = fun z : ℝ × ℝ =>
        forward 1 t z.1 * forward 1 (clockSpeed B.clock.s j * t) z.2 := by
      funext z
      simp only [Function.comp_apply, q, exteriorLabel, forwardWave, wave, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    change (marginal S (exteriorLabel_measurable B j)).spectral.bounded (forward 1 t) *
      W.left.pull E = _
    rw [marginalBounded S (exteriorLabel_measurable B j) (forwardBB 1 t), hChar,
      releaseClockJoint_bounded B j (forwardBB 1 t) (forwardBB 1 (clockSpeed B.clock.s j * t))]
    apply onTotal (QG.Witness.pairTotal W)
    rintro ⟨u, a⟩
    dsimp only [W]
    simp only [mul_apply_eq_comp, Split.first, Split.second]
    have hu : E (E u) = E u := DFunLike.congr_fun (bandProject_idempotent B j) u
    exact (releaseExteriorSpectrum_pair_phase B j hj t (E u) a hu).symm
  refine ⟨⟨S, hL, hR, ?_⟩⟩
  change A.law v = D.law v
  let : IsFiniteMeasure (A.law v) := A.finite v
  let : IsFiniteMeasure (D.law v) := D.finite v
  apply forwardDetermines (by norm_num : 0 < (1 : ℝ)) (A.law v) (D.law v)
  intro t
  rw [← boundedDiag A (forwardBB 1 t), ← boundedDiag D (forwardBB 1 t)]
  have he := DFunLike.congr_fun (hPhase t) v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hv] at he
  rw [he]

private abbrev Dyad := {j : ℕ // B.clock.s.floor ≤ j}

set_option maxHeartbeats 1500000 in
/-- For each fixed order it suffices to control the two sums on the same
comparison profiles, each by `R^(1/2)`. Rapid Hilbert comparison returns
the estimate to the original occupied load blocks. The quantifiers include
the bare letter and both canonical axial letters separately. -/
theorem arrival_releaseEnergyMoment_eventually_of_restored_comparison
    (A : QG.Canonical.BH.Occupation B) (i : Bool)
    (hProfile : ∀ n N : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      ∃ v : (j : Dyad (B := B)) → (B.clock.H j).E,
        (∀ j : Dyad (B := B), Nonempty (RestoredClockColumn B j
          (releaseExteriorSpectrum B j j.property) (v j))) ∧
        (∑' j : Dyad (B := B), ENNReal.ofReal
          (‖releaseUnwoundClockMoment B R j n (releaseExteriorSpectrum B j j.property) (v j)‖ ^ 2)) ≤
          ENNReal.ofReal (Real.sqrt R) ∧
        (∑' j : Dyad (B := B), ENNReal.ofReal (‖releaseRestoredLineMoment B R j n (v j)‖ ^ 2)) ≤
          ENNReal.ofReal (Real.sqrt R) ∧
        (∑' j : Dyad (B := B), ENNReal.ofReal
          (‖blockVector B.clock j (arrival A i R h (ket k)) - v j‖ ^ 2)) ≤
          ENNReal.ofReal ((R ^ N)⁻¹)) :
    ∀ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : Dyad (B := B), ENNReal.ofReal
        (‖releaseEnergyMoment B R j n (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤
        ENNReal.ofReal R := by
  apply arrival_releaseEnergyMoment_eventually_of_comparison B A i
  intro n N
  let K : ℝ := (2 : ℝ) ^ (2 * n)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop ((8 * K) ^ 2), hProfile n N] with R hR hComp
  intro h k
  have hR₀ : 0 ≤ R := (sq_nonneg _).trans hR
  obtain ⟨v, hCert, hU, hP, hDiff⟩ := hComp h k
  let D (j : Dyad (B := B)) := releaseExteriorSpectrum B j j.property
  refine ⟨v, ?_, hDiff⟩
  let u (j : Dyad (B := B)) := ENNReal.ofReal (‖releaseUnwoundClockMoment B R j n (D j) (v j)‖ ^ 2)
  let p (j : Dyad (B := B)) := ENNReal.ofReal (‖releaseRestoredLineMoment B R j n (v j)‖ ^ 2)
  have hPoint (j : Dyad (B := B)) :
      ENNReal.ofReal (‖releaseEnergyMoment B R j n (v j)‖ ^ 2) ≤ ENNReal.ofReal K * (u j + p j) := by
    obtain ⟨chart⟩ := hCert j
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (releaseEnergyMoment_sq_le_unwound_line B R hR₀ j n
      (D j) (v j) chart)
  have hBig : 8 * K ≤ Real.sqrt R :=
    (Real.le_sqrt (by positivity) hR₀).mpr hR
  have hReal : K * (Real.sqrt R + Real.sqrt R) ≤ R / 4 := by
    have hh := mul_le_mul_of_nonneg_right hBig (Real.sqrt_nonneg R)
    nlinarith only [hh, Real.sq_sqrt hR₀]
  calc
    _ ≤ ∑' j, ENNReal.ofReal K * (u j + p j) := ENNReal.tsum_le_tsum hPoint
    _ = ENNReal.ofReal K * ((∑' j, u j) + ∑' j, p j) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (Real.sqrt R) + ENNReal.ofReal (Real.sqrt R)) :=
      by gcongr
    _ ≤ ENNReal.ofReal (R / 4) := by
      rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal hReal

/-- The exact two axial input columns at the load date. This identifies
the two canonical rows to which the restored comparison must apply. -/
theorem arrival_axial_eq (A : QG.Canonical.BH.Occupation B) (i : Bool)
    (R : ℝ) (h : A.first ≤ R) (k : Fin 2) :
    arrival A i R h (ket k.succ) = elapsed x (loadTime R)
      (QG.Canonical.BH.load (B.pair.ref i) w R 8
        (x.J (x.F.scaling (length c R) ((A.cols i R h).change ((A.cols i R h).one k))))) := by
  change elapsed x (loadTime R) ((A.cols i R h).enter (ket k.succ)) = _
  rw [(A.cols i R h).axial]


/-- Clock speed is positive and at most one at every canonical dyad. -/
theorem release_clockSpeed_bounds (j : ℕ) :
    0 < clockSpeed B.clock.s j ∧ clockSpeed B.clock.s j ≤ 1 := by
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ha : 0 ≤ (1 : ℝ) / ((B.clock.s.m j : ℝ) + 16) := by positivity
  have hg : 1 ≤ gain B.clock.s j := Real.one_le_rpow hr ha
  unfold clockSpeed
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hg), inv_le_one_of_one_le₀ hg⟩

private theorem clipped_clock_momentum_sq_le_graph {H : Hilbert} (P : Spectrum H)
    (R : ℝ) (hR : 0 ≤ R) (j n : ℕ) (v vN : H.E)
    (hv : Graph (P.mult (fun p : ℝ => (p : ℂ) ^ n)) v vN) :
    ‖P.bounded (fun p => centeredClip (R / 50) 0 n (clockSpeed B.clock.s j * p)) v‖ ^ 2 ≤
      clockSpeed B.clock.s j ^ (2 * n) * ‖vN‖ ^ 2 := by
  let rate := clockSpeed B.clock.s j
  let clip := fun p => centeredClip (R / 50) 0 n (rate * p)
  let μ := P.law v
  let : IsFiniteMeasure μ := P.finite v
  have hRate : 0 ≤ rate := (release_clockSpeed_bounds B j).1.le
  have hClip : IsBoundedBorel clip :=
    centeredClip_borel (measurable_const.mul measurable_id) (by positivity) 0 n
  have hP : Measurable (fun p : ℝ => (p : ℂ) ^ n) := by fun_prop
  have hGraph : ‖vN‖ ^ 2 = ∫ p, ‖(p : ℂ) ^ n‖ ^ 2 ∂μ := graphNorm P hP hv
  have hGraphInt : Integrable (fun p : ℝ => ‖(p : ℂ) ^ n‖ ^ 2) μ :=
    ((P.domain _ hP v).mp hv.1)
  have hClipInt : Integrable (fun p : ℝ => ‖clip p‖ ^ 2) μ := by
    apply (P.domain _ hClip.1 v).mp
    rw [P.agrees clip hClip]
    exact Submodule.mem_top
  have hPoint (p : ℝ) : ‖clip p‖ ^ 2 ≤ rate ^ (2 * n) * ‖(p : ℂ) ^ n‖ ^ 2 := by
    have hmin : 0 ≤ min (R / 50) |rate * p - 0| := le_min (by positivity) (abs_nonneg _)
    change ‖centeredClip (R / 50) 0 n (rate * p)‖ ^ 2 ≤ _
    rw [centeredClip, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hmin _),
      norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, ← pow_mul, Nat.mul_comm n 2,
      ← mul_pow]
    exact pow_le_pow_left₀ hmin (by rw [sub_zero, abs_mul, abs_of_nonneg hRate]; exact min_le_right _ _) _
  change ‖P.bounded clip v‖ ^ 2 ≤ rate ^ (2 * n) * ‖vN‖ ^ 2
  rw [spectral_bounded_norm_sq P hClip, hGraph, ← integral_const_mul]
  exact integral_mono hClipInt (hGraphInt.const_mul _) hPoint

/-- The bounded restoration cost is controlled by the graph of the same
order in the unscaled native momentum on the full joined column. -/
theorem releaseRestoredLineMoment_le_graph (R : ℝ) (hR : 0 ≤ R) (j n : ℕ)
    (v vN : (B.clock.H j).E)
    (hv : Graph ((releaseRightMomentumSpectrum B j).mult (fun p : ℝ => (p : ℂ) ^ n)) v vN) :
    ‖releaseRestoredLineMoment B R j n v‖ ^ 2 ≤ ‖vN‖ ^ 2 := by
  let speed := clockSpeed B.clock.s j
  let clip := fun p : ℝ => centeredClip (R / 50) 0 n (speed * p)
  have hClip : IsBoundedBorel clip :=
    centeredClip_borel (measurable_const.mul measurable_id) (by positivity) 0 n
  rw [releaseRestoredLineMoment, ← releaseRightMomentum_bounded B j hClip]
  refine (clipped_clock_momentum_sq_le_graph B _ R hR j n v vN hv).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (pow_le_one₀ (release_clockSpeed_bounds B j).1.le (release_clockSpeed_bounds B j).2) (sq_nonneg ‖vN‖)

/-- The fixed Schwartz seminorms of the undated profile control the
whole-line norm of every spatial translate. This applies to the Schwartz
profile of a fixed-order graph output with the same shift as its input. -/
theorem releaseTranslatedProfile_sq_le_seminorm (H : Hilbert) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : 𝓢(ℝ, H.E)) (d : ℝ),
      ‖(g.compSubConstCLM ℂ d).toLp 2 volume‖ ^ 2 ≤
        C * ((Finset.Iic (K, 0)).sup (schwartzSeminormFamily ℂ ℝ H.E) g) ^ 2 := by
  obtain ⟨K, C, _, hBound⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ H.E 2 (volume : Measure ℝ)
  refine ⟨K, C ^ 2, sq_nonneg _, fun g d => ?_⟩
  have hPres : MeasurePreserving (fun y : ℝ => y - d) volume volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-d))
  have hIso : ‖(g.compSubConstCLM ℂ d).toLp 2 volume‖ = ‖g.toLp 2 volume‖ := by
    rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
    congr 1
    exact eLpNorm_comp_measurePreserving g.continuous.aestronglyMeasurable hPres
  rw [hIso, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hBound g) _

/-- An `R^(1/4)` budget on the sum of the squared fixed seminorms of the
undated graph profiles supplies the `R^(1/2)` graph budget on the same
dyads. The condition holds uniformly for any translation dates. -/
theorem releaseTranslatedProfiles_sum_le_sqrt (H : Hilbert) :
    ∃ K : ℕ, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ {ι : Type} (g : ι → 𝓢(ℝ, H.E)) (d : ι → ℝ),
      (∑' j, ENNReal.ofReal (((Finset.Iic (K, 0)).sup
        (schwartzSeminormFamily ℂ ℝ H.E) (g j)) ^ 2)) ≤ ENNReal.ofReal (Real.sqrt (Real.sqrt R)) →
      (∑' j, ENNReal.ofReal (‖((g j).compSubConstCLM ℂ (d j)).toLp 2 volume‖ ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt R) := by
  obtain ⟨K, C, hC, hBound⟩ := releaseTranslatedProfile_sq_le_seminorm H
  refine ⟨K, (C ^ 2) ^ 2, fun R hR ι g d hBudget => ?_⟩
  let M (j : ι) := ((Finset.Iic (K, 0)).sup (schwartzSeminormFamily ℂ ℝ H.E) (g j)) ^ 2
  have hR₀ : 0 ≤ R := (sq_nonneg _).trans hR
  have hC₂ : C ^ 2 ≤ Real.sqrt R := (Real.le_sqrt (sq_nonneg _) hR₀).mpr hR
  have hC₄ : C ≤ Real.sqrt (Real.sqrt R) := (Real.le_sqrt hC (Real.sqrt_nonneg _)).mpr hC₂
  calc
    _ ≤ ∑' j, ENNReal.ofReal C * ENNReal.ofReal (M j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hBound (g j) (d j))
    _ = ENNReal.ofReal C * ∑' j, ENNReal.ofReal (M j) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt (Real.sqrt R)) := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      calc
        C * Real.sqrt (Real.sqrt R) ≤ Real.sqrt (Real.sqrt R) ^ 2 := by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hC₄ (Real.sqrt_nonneg _)
        _ = Real.sqrt R := Real.sq_sqrt (Real.sqrt_nonneg _)

/-- A regular-band comparison profile with unscaled line graph control
gives rapid lower-mass escape on the same canonical occupied load. -/
theorem arrival_release_lowMass_eventually_of_regular_profiles
    (A : QG.Canonical.BH.Occupation B) (i : Bool)
    (hProfile : ∀ n N : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      ∃ v w : (j : Dyad (B := B)) → (B.clock.H j).E,
        (∀ j : Dyad (B := B), (B.clock.join j).left.pull (bandProject B.clock.data j) (v j) = v j) ∧
        (∀ j : Dyad (B := B), Graph ((releaseRightMomentumSpectrum B j).mult
          (fun p : ℝ => (p : ℂ) ^ n)) (v j) (w j)) ∧
        (∑' j : Dyad (B := B), ENNReal.ofReal (‖w j‖ ^ 2)) ≤ ENNReal.ofReal (Real.sqrt R) ∧
        (∑' j : Dyad (B := B), ENNReal.ofReal (‖releaseUnwoundClockMoment B R j n
          (releaseExteriorSpectrum B j j.property) (v j)‖ ^ 2)) ≤ ENNReal.ofReal (Real.sqrt R) ∧
        (∑' j : Dyad (B := B), ENNReal.ofReal
          (‖blockVector B.clock j (arrival A i R h (ket k)) - v j‖ ^ 2)) ≤
          ENNReal.ofReal ((R ^ N)⁻¹)) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      B.Y.μ (loadTime R) (arrival A i R h v) {l | M l < 9 * R / 10} ≤
        ENNReal.ofReal ((R ^ m)⁻¹) := by
  apply arrival_release_lowMass_eventually_of_letter_moments B A i
  apply arrival_releaseEnergyMoment_eventually_of_restored_comparison B A i
  intro n N
  filter_upwards [eventually_ge_atTop (0 : ℝ), hProfile n N] with R hR hComp
  intro h k
  obtain ⟨v, w, hBand, hGraph, hMom, hUnwound, hDiff⟩ := hComp h k
  refine ⟨v, fun j => restoredClockColumn_of_regular_band B j j.property (v j) (hBand j),
    hUnwound, ?_, hDiff⟩
  exact (ENNReal.tsum_le_tsum fun (j : Dyad (B := B)) => ENNReal.ofReal_le_ofReal
    (releaseRestoredLineMoment_le_graph B R hR j n (v j) (w j) (hGraph j))).trans hMom

end QG.Scalar.Records
