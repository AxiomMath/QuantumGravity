import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedLowResidual
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonJointWave
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The common restoration phase in the native recoil Fourier coordinates. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening RecoilSpace RecoilTransform fieldContinued travelling)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalRecoilMomentum

open PhysicalPackedCoefficientSynthesis (JointContinuation)
open PhysicalOrderedLowResidual (TotalMomentum)

open private restore_wave restore_inverse from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open private physical_momentum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
open private restore_continuous restore_le lifted_action
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open PhysicalPolygonResidualSupport (recoil_commute_compLp)
open PhysicalPolygonJointWave (waveClass jointClass jointClass_sections)
open private waveClass_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonJointWave
open QG.Scalar.Binding.BindingSourceFubini (productFubini)
open QG.Boson (WaveIndex waveMeasure)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {H : Hilbert}

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem momentum_units (c : Constants) : c.length / c.hbar = c.mass⁻¹ := by
  have h : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  apply (div_eq_iff c.quantum.ne').mpr
  have hm : c.mass ≠ 0 := (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)).ne'
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- Restoration uses exactly the mass-normalized Fock momentum that the
emission enclosure adds to the carrier coordinate. -/
theorem restore_wave_momentum (X : Space3) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (restore x 0 X v) k σ =
        cis (-⟪X,Body.momentum c k⟫_ℝ) * x.F.wave n v k σ := by
  filter_upwards [restore_wave X v n] with k hk σ
  rw [hk, ← physical_momentum k, momentum_units, real_inner_smul_right]
  congr 2
  rw [div_eq_mul_inv]
  ring

/-- The restored phase shifts the spatial Fourier argument by exactly
the residual momentum. The energy argument and kernel normalization
are unchanged. -/
theorem recoilPhase_restore (q p : Four) (K : Space3) :
    recoilPhase q.1 p.1 q.2 p.2 * cis (-⟪q.2,K⟫_ℝ) =
      recoilPhase q.1 p.1 q.2 (p.2 + K) := by
  have he :
      -(p.1*q.1 + ⟪p.2,q.2⟫_ℝ) + -⟪q.2,K⟫_ℝ =
      -(p.1*q.1 + ⟪p.2 + K,q.2⟫_ℝ) := by
    rw [inner_add_left, real_inner_comm q.2 K]
    ring
  unfold recoilPhase
  rw [div_mul_eq_mul_div, ← cis_add, he]

private theorem shift_preserving (X : Space3) :
    MeasurePreserving (fun q : Four => q + (0,X)) volume volume :=
  (measurePreserving_add_right (volume : Measure ℝ) 0).prod
    (measurePreserving_add_right (volume : Measure Space3) X)

/-- Translate the position coordinate in the original recoil class. -/
def shift (X : Space3) : RecoilSpace H →ₗᵢ[ℂ] RecoilSpace H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserving X)

private theorem shift_ae (X : Space3) (u : RecoilSpace H) :
    shift X u =ᵐ[volume] fun q => u (q + (0,X)) :=
  Lp.coeFn_compMeasurePreserving u (shift_preserving X)

private def phase (X : Space3) (p : Four) : ℂ := cis ⟪p.2,X⟫_ℝ

private theorem phase_memLp (X : Space3) : MemLp (phase X) ∞ (volume : Measure Four) :=
  memLp_top_of_bound (by unfold phase cis; fun_prop) 1
    (ae_of_all _ fun p => (Complex.norm_exp_I_mul_ofReal ⟪p.2,X⟫_ℝ).le)

/-- Multiply by the spatial character on the original Fourier class. -/
def modulation (X : Space3) : RecoilSpace H →L[ℂ] RecoilSpace H :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure Four) ∞ 2 2
    ((phase_memLp X).toLp (phase X))

private theorem modulation_ae (X : Space3) (u : RecoilSpace H) :
    modulation X u =ᵐ[volume] fun p => phase X p • u p := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := H.E)).coeFn_holder (r := 2)
    ((phase_memLp X).toLp (phase X)) u, (phase_memLp X).coeFn_toLp] with p hp hPhase
  change modulation X u p = _ at hp
  rw [hp]
  exact congrArg (· • u p) hPhase

private theorem shifted_kernel (u : Four → H.E) (X : Space3) (p : Four) :
    recoilFourier (fun q => u (q + (0,X))) p.1 p.2 =
      phase X p • recoilFourier u p.1 p.2 := by
  unfold recoilFourier
  rw [← integral_smul]
  let h (q : Four) : H.E := phase X p • recoilPhase q.1 p.1 q.2 p.2 • u q
  have hI : (∫ q : Four, h (q + (0,X))) = ∫ q, h q :=
    (shift_preserving X).integral_comp (measurableEmbedding_addRight (0,X)) h
  rw [← hI]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  dsimp only [h, Prod.fst_add, Prod.snd_add, add_zero]
  rw [smul_smul]
  congr 1
  unfold phase recoilPhase
  rw [← mul_div_assoc, ← cis_add, inner_add_right, add_zero]
  congr 2
  ring

private theorem integrable_dense : Dense {u : RecoilSpace H | Integrable (⇑u)} := by
  apply (Lp.simpleFunc.dense (E := H.E) (μ := (volume : Measure Four)) (p := 2)
    ENNReal.ofNat_ne_top).mono
  intro u hu
  let v : Lp.simpleFunc H.E 2 (volume : Measure Four) := ⟨u, hu⟩
  have hInt := (SimpleFunc.memLp_iff_integrable (p := 2) (by norm_num) (by norm_num)).mp
    (Lp.simpleFunc.memLp v)
  exact hInt.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun v)

/-- Translation in the original position variable becomes the positive
spatial character under the given negative-sign recoil Fourier transform. -/
theorem fourier_shift (T : RecoilTransform H) (X : Space3) (u : RecoilSpace H) :
    T.fourier (shift X u) = modulation X (T.fourier u) := by
  let S : Set (RecoilSpace H) := {v | T.fourier (shift X v) = modulation X (T.fourier v)}
  have hS : IsClosed S :=
    isClosed_eq (T.fourier.continuous.comp (shift X).continuous)
      ((modulation X).continuous.comp T.fourier.continuous)
  apply hS.closure_subset_iff.mpr _ (integrable_dense u)
  intro v hv
  have hInt := ((shift_preserving X).integrable_comp_of_integrable hv).congr (shift_ae X v).symm
  apply Lp.ext
  filter_upwards [T.kernel (shift X v) hInt, T.kernel v hv, modulation_ae X (T.fourier v)]
    with p hShift hFourier hPhase
  rw [hShift, hPhase, hFourier, ← shifted_kernel]
  unfold recoilFourier
  apply integral_congr_ae
  exact (shift_ae X v).mono fun q hq => congrArg (recoilPhase q.1 p.1 q.2 p.2 • ·) hq

/-- The common spatial restoration acts by the sum of displacements. -/
theorem restore_add (X Y : Space3) (v : x.H.E) :
    restore x 0 (X + Y) v = restore x 0 X (restore x 0 Y v) := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  filter_upwards [restore_wave_momentum (X + Y) v n,
    restore_wave_momentum X (restore x 0 Y v) n, restore_wave_momentum Y v n]
    with k hXY hX hY
  funext σ
  rw [hXY, hX, hY, inner_add_left, neg_add, cis_add, mul_assoc]

private theorem restore_norm (X : Space3) (v : x.H.E) : ‖restore x 0 X v‖ = ‖v‖ :=
  le_antisymm (restore_le X v) (by
    simpa only [restore_inverse] using restore_le (-X) (restore x 0 X v))

private theorem restore_memLp {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {t : Z → Space3} (ht : Measurable t) {v : Z → x.H.E} (hv : MemLp v 2 μ) :
    MemLp (fun q => restore x 0 (t q) (v q)) 2 μ := by
  apply hv.congr_norm
  · exact lifted_action (T := fun v t => restore x 0 t v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => (restore_continuous v).stronglyMeasurable) ht hv.aestronglyMeasurable
  · exact ae_of_all _ fun q => (restore_norm (t q) (v q)).symm

/-- The exact common restoration lifted to square-integrable position
sections on `Four`. -/
def restored (u : RecoilSpace x.H) : RecoilSpace x.H :=
  (restore_memLp measurable_snd (Lp.memLp u)).toLp (fun q : Four => restore x 0 q.2 (u q))

theorem restored_ae (u : RecoilSpace x.H) :
    restored u =ᵐ[volume] fun q : Four => restore x 0 q.2 (u q) :=
  (restore_memLp measurable_snd (Lp.memLp u)).coeFn_toLp

private theorem shift_restored (X : Space3) (u : RecoilSpace x.H) :
    shift X (restored u) = (restore x 0 X).compLp (restored (shift X u)) := by
  apply Lp.ext
  filter_upwards [shift_ae X (restored u),
    (shift_preserving X).quasiMeasurePreserving.ae (restored_ae u),
    (restore x 0 X).coeFn_compLp (restored (shift X u)), restored_ae (shift X u),
    shift_ae X u] with q hShift hRShift hComp hR hS
  rw [hShift, hComp]
  change restored u (q + (0,X)) = restore x 0 X (restored (shift X u) q)
  rw [hRShift, hR, hS, Prod.snd_add, add_comm q.2 X, restore_add]

/-- The conjugated translation has the carrier phase and the opposite
spatial restoration on the residual Fock fibre. On a sector these
multiply to the character of carrier plus residual momentum. -/
theorem restored_fourier_shift (T : RecoilTransform x.H) (X : Space3)
    (u : RecoilSpace x.H) :
    T.fourier (restored (shift X u)) =
      (restore x 0 (-X)).compLp (modulation X (T.fourier (restored u))) := by
  have h := fourier_shift T X (restored u)
  rw [shift_restored, recoil_commute_compLp] at h
  apply Lp.ext
  filter_upwards [(restore x 0 (-X)).coeFn_compLp (modulation X (T.fourier (restored u))),
    (restore x 0 X).coeFn_compLp (T.fourier (restored (shift X u)))] with q hNeg hPos
  rw [hNeg, ← h, hPos, restore_inverse]

/-- On every physical sector the conjugated character measures
`P_f + P_rest` in the original units. -/
theorem restored_fourier_shift_wave (T : RecoilTransform x.H) (X : Space3)
    (u : RecoilSpace x.H) (n : ℕ) :
    ∀ᵐ p ∂(volume : Measure Four), ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (T.fourier (restored (shift X u)) p) k σ =
        cis ⟪p.2 + Body.momentum c k,X⟫_ℝ *
          x.F.wave n (T.fourier (restored u) p) k σ := by
  let v := T.fourier (restored u)
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  rw [restored_fourier_shift]
  filter_upwards [(restore x 0 (-X)).coeFn_compLp (modulation X v), modulation_ae X v]
    with p hComp hPhase
  change (restore x 0 (-X)).compLp (modulation X v) p = _ at hComp
  rw [hComp, hPhase, map_smul]
  filter_upwards [S.wave_smul n (phase X p) (restore x 0 (-X) (v p)),
    restore_wave_momentum (-X) (v p) n] with k hScalar hRestore σ
  change x.F.wave n _ k = _ at hScalar
  rw [congrFun hScalar σ]
  change phase X p * x.F.wave n (restore x 0 (-X) (v p)) k σ = _
  rw [hRestore, inner_neg_left, neg_neg, ← mul_assoc]
  unfold phase
  rw [← real_inner_comm X (Body.momentum c k), ← cis_add, inner_add_left]

private abbrev jointWave (i : WaveIndex) (u : RecoilSpace x.H) :=
  jointClass x.F (Lp.memLp u) i

private theorem jointWave_inner (i : WaveIndex) (u v : RecoilSpace x.H) :
    ⟪jointWave i u, jointWave i v⟫_ℂ =
      ⟪u, ((waveClass x.F i).adjoint.comp (waveClass x.F i)).compLp v⟫_ℂ := by
  let : IsSeparable (waveMeasure i) := isSeparable_of_sigmaFinite _
  rw [← (productFubini (volume : Measure Four) (waveMeasure i)).inner_map_map]
  simp only [jointWave, jointClass, LinearIsometryEquiv.apply_symm_apply]
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(waveClass_memLp x.F (Lp.memLp u) i).coeFn_toLp,
    (waveClass_memLp x.F (Lp.memLp v) i).coeFn_toLp,
    ((waveClass x.F i).adjoint.comp (waveClass x.F i)).coeFn_compLp v] with q hu hv hComp
  rw [hu, hv, hComp]
  exact ((waveClass x.F i).adjoint_inner_right (u q) (waveClass x.F i (v q))).symm

private theorem jointWave_fourier_inner (i : WaveIndex) (T : RecoilTransform x.H)
    (u v : RecoilSpace x.H) :
    ⟪jointWave i (T.fourier u), jointWave i (T.fourier v)⟫_ℂ =
      ⟪jointWave i u, jointWave i v⟫_ℂ := by
  have h := recoil_commute_compLp T ((waveClass x.F i).adjoint.comp (waveClass x.F i)) v
  rw [jointWave_inner, jointWave_inner, ← h, T.fourier.inner_map_map]

private theorem jointWave_restored_inner (i : WaveIndex) (u v : RecoilSpace x.H) :
    ⟪jointWave i (restored u), jointWave i (restored v)⟫_ℂ =
      ⟪jointWave i u, jointWave i v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hMeas (a b : RecoilSpace x.H) : Measurable
      (fun q : Four × Shell i.1 => ⟪jointWave i a q, jointWave i b q⟫_ℂ) :=
    continuous_inner.measurable.comp ((Lp.stronglyMeasurable _).measurable.prodMk
      (Lp.stronglyMeasurable _).measurable)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hMeas _ _) (hMeas _ _))).mpr
  filter_upwards [jointClass_sections x.F (Lp.memLp (restored u)) i,
    jointClass_sections x.F (Lp.memLp (restored v)) i,
    jointClass_sections x.F (Lp.memLp u) i, jointClass_sections x.F (Lp.memLp v) i,
    restored_ae u, restored_ae v] with q hu hv h₁ h₂ hR₁ hR₂
  rw [hR₁] at hu
  rw [hR₂] at hv
  filter_upwards [hu, hv, h₁, h₂, restore_wave_momentum q.2 (u q) i.1,
    restore_wave_momentum q.2 (v q) i.1] with k hru hrv hw₁ hw₂ hPhase₁ hPhase₂
  rw [hru, hrv, hw₁, hw₂, hPhase₁, hPhase₂]
  let θ := cis (-⟪q.2,Body.momentum c k⟫_ℝ)
  change ⟪θ • x.F.wave i.1 (u q) k i.2, θ • x.F.wave i.1 (v q) k i.2⟫_ℂ = _
  have hθ : ‖θ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', hθ]
  norm_num

private def momentumLaw (i : WaveIndex) (m : Four × Shell i.1 → Space3)
    (u : RecoilSpace x.H) : Measure Space3 :=
  (QG.Recognition.weight ((volume : Measure Four).prod (waveMeasure i)) (jointWave i u)).map m

private theorem momentumLaw_finite (i : WaveIndex) (m : Four × Shell i.1 → Space3)
    (u : RecoilSpace x.H) : IsFiniteMeasure (momentumLaw i m u) := by
  let ρ := QG.Recognition.weight ((volume : Measure Four).prod (waveMeasure i)) (jointWave i u)
  have : IsFiniteMeasure ρ := QG.Recognition.weightFinite (Lp.memLp (jointWave i u))
  exact ρ.isFiniteMeasure_map m

private theorem momentumLaw_charFun (i : WaveIndex) {m : Four × Shell i.1 → Space3}
    (hm : Measurable m) (u v : RecoilSpace x.H) (X : Space3)
    (hPhase : ∀ᵐ q ∂(volume : Measure Four).prod (waveMeasure i),
      jointWave i v q = cis ⟪m q,X⟫_ℝ * jointWave i u q) :
    charFun (momentumLaw i m u) X = ⟪jointWave i u, jointWave i v⟫_ℂ := by
  let φ (k : Space3) := Complex.exp ((⟪k,X⟫_ℝ : ℂ) * Complex.I)
  have hφ : Continuous φ := by unfold φ; fun_prop
  rw [charFun_apply, momentumLaw, integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  rw [QG.Recognition.weightIntegral (Lp.memLp (jointWave i u)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hPhase] with q hq
  rw [hq, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [φ, cis, Complex.real_smul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  ring_nf

private def external (i : WaveIndex) (q : Four × Shell i.1) : Space3 := q.1.2

private def total (c : Constants) (i : WaveIndex) (q : Four × Shell i.1) : Space3 :=
  q.1.2 + Body.momentum c q.2

private theorem external_measurable (i : WaveIndex) : Measurable (external i) := by
  unfold external
  fun_prop

private theorem total_measurable (c : Constants) (i : WaveIndex) :
    Measurable (total c i) := by
  unfold total Body.momentum
  fun_prop

private theorem jointWave_character (i : WaveIndex) {m : Four × Shell i.1 → Space3}
    (hm : Measurable m) (u v : RecoilSpace x.H) (X : Space3)
    (h : ∀ᵐ p ∂(volume : Measure Four), ∀ᵐ k : Shell i.1 ∂volume,
      x.F.wave i.1 (v p) k i.2 = cis ⟪m (p,k),X⟫_ℝ * x.F.wave i.1 (u p) k i.2) :
    ∀ᵐ q ∂(volume : Measure Four).prod (waveMeasure i),
      jointWave i v q = cis ⟪m q,X⟫_ℝ * jointWave i u q := by
  have hM : Measurable
      (fun q : Four × Shell i.1 => cis ⟪m q,X⟫_ℝ * jointWave i u q) :=
    (by unfold cis; fun_prop : Continuous (fun a : Space3 => cis ⟪a,X⟫_ℝ)).measurable.comp hm |>.mul
      (Lp.stronglyMeasurable _).measurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable hM)).mpr
  filter_upwards [jointClass_sections x.F (Lp.memLp u) i,
    jointClass_sections x.F (Lp.memLp v) i, h] with p hu hv hp
  filter_upwards [hu, hv, hp] with k hU hV hP
  rw [hU, hV, hP]

private theorem bare_fourier_shift_wave (T : RecoilTransform x.H) (X : Space3)
    (u : RecoilSpace x.H) (i : WaveIndex) :
    ∀ᵐ p ∂(volume : Measure Four), ∀ᵐ k : Shell i.1 ∂volume,
      x.F.wave i.1 (T.fourier (shift X u) p) k i.2 =
        cis ⟪external i (p,k),X⟫_ℝ * x.F.wave i.1 (T.fourier u p) k i.2 := by
  let v := T.fourier u
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  rw [fourier_shift]
  filter_upwards [modulation_ae X v] with p hp
  rw [hp]
  filter_upwards [S.wave_smul i.1 (phase X p) (v p)] with k hk
  change x.F.wave i.1 _ k = _ at hk
  exact (congrFun hk i.2)

/-- The law of total momentum after the common restoration and recoil
Fourier transform is the law of external recoil momentum before
restoration, in every original Fock sector and spin coordinate. -/
private theorem momentumLaw_restored (T : RecoilTransform x.H) (u : RecoilSpace x.H)
    (i : WaveIndex) :
    momentumLaw i (total c i) (T.fourier (restored u)) =
      momentumLaw i (external i) (T.fourier u) := by
  let := momentumLaw_finite i (total c i) (T.fourier (restored u))
  let := momentumLaw_finite i (external i) (T.fourier u)
  apply Measure.ext_of_charFun
  funext X
  have hPost := (restored_fourier_shift_wave T X u i.1).mono fun p hp =>
    hp.mono fun k hk => hk i.2
  have hPre := bare_fourier_shift_wave T X u i
  rw [momentumLaw_charFun i (total_measurable c i) (T.fourier (restored u))
    (T.fourier (restored (shift X u))) X
    (jointWave_character i (total_measurable c i) _ _ X hPost),
    momentumLaw_charFun i (external_measurable i) (T.fourier u) (T.fourier (shift X u)) X
      (jointWave_character i (external_measurable i) _ _ X hPre),
    jointWave_fourier_inner, jointWave_restored_inner, jointWave_fourier_inner]

private theorem momentumLaw_null_iff (i : WaveIndex) (u : RecoilSpace x.H)
    {m : Four × Shell i.1 → Space3} (hm : Measurable m)
    {A : Set Space3} (hA : MeasurableSet A) :
    momentumLaw i m u Aᶜ = 0 ↔
      ∀ᵐ q ∂(volume : Measure Four).prod (waveMeasure i), jointWave i u q ≠ 0 → m q ∈ A := by
  rw [momentumLaw, Measure.map_apply hm hA.compl, QG.Recognition.weight,
    withDensity_apply _ (hm hA.compl),
    lintegral_eq_zero_iff (by fun_prop : Measurable (fun q => ENNReal.ofReal (‖jointWave i u q‖ ^ 2)))]
  change (∀ᵐ q ∂((volume : Measure Four).prod (waveMeasure i)).restrict (m ⁻¹' Aᶜ),
    ENNReal.ofReal (‖jointWave i u q‖ ^ 2) = 0) ↔ _
  rw [ae_restrict_iff' (hm hA.compl)]
  apply eventually_congr
  exact ae_of_all _ fun q => by
    have hz : ‖jointWave i u q‖ ^ 2 ≤ 0 ↔ jointWave i u q = 0 := by
      constructor
      · intro h
        exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
          (le_antisymm h (sq_nonneg _)))
      · intro h
        simp [h]
    simp only [Set.mem_preimage, Set.mem_compl_iff, ENNReal.ofReal_eq_zero, hz]
    tauto

/-- A spatial cut on the Fourier transform before restoration becomes
the same cut on total physical momentum after restoration. -/
theorem restored_fourier_supported (T : RecoilTransform x.H) (u : RecoilSpace x.H)
    {A : Set Space3} (hA : MeasurableSet A)
    (h : ∀ᵐ p ∂(volume : Measure Four), p.2 ∉ A → T.fourier u p = 0) :
    ∀ᵐ p ∂(volume : Measure Four), BodyPlacement.Supported x (T.fourier (restored u) p)
      (fun _ k _ => p.2 + Body.momentum c k ∈ A) := by
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hi (i : WaveIndex) : ∀ᵐ p ∂(volume : Measure Four), ∀ᵐ k : Shell i.1 ∂volume,
      x.F.wave i.1 (T.fourier (restored u) p) k i.2 ≠ 0 → p.2 + Body.momentum c k ∈ A := by
    let w := jointWave i (T.fourier u)
    have hMeas : MeasurableSet {q : Four × Shell i.1 | w q ≠ 0 → external i q ∈ A} := by
      have hw : MeasurableSet {q : Four × Shell i.1 | w q = 0} :=
        measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable measurable_const
      convert hw.union (external_measurable i hA) using 1
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage]
      tauto
    have hPre : ∀ᵐ q ∂(volume : Measure Four).prod (waveMeasure i),
        jointWave i (T.fourier u) q ≠ 0 → external i q ∈ A := by
      apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
      filter_upwards [jointClass_sections x.F (Lp.memLp (T.fourier u)) i, h] with p hp h₀
      by_cases hIn : p.2 ∈ A
      · exact ae_of_all _ fun _ _ => hIn
      · have hz := S.wave_smul i.1 0 (0 : x.H.E)
        simp only [zero_smul] at hz
        filter_upwards [hp, hz] with k hJ hZero hne
        rw [hJ, h₀ hIn, ← show (S.wave i.1 0 k) i.2 = x.F.wave i.1 0 k i.2 from rfl,
          hZero, Pi.zero_apply] at hne
        exact hne.elim rfl
    have hNull := (momentumLaw_null_iff i (T.fourier u) (external_measurable i) hA).mpr hPre
    rw [← momentumLaw_restored T u i] at hNull
    have hPost := (momentumLaw_null_iff i (T.fourier (restored u)) (total_measurable c i) hA).mp hNull
    filter_upwards [Measure.ae_ae_of_ae_prod hPost,
      jointClass_sections x.F (Lp.memLp (T.fourier (restored u))) i] with p hp hw
    filter_upwards [hp, hw] with k hk hkw
    exact fun hne => hk (hkw.symm ▸ hne)
  filter_upwards [ae_all_iff.mpr hi] with p hp n
  exact ae_all_iff.mpr fun σ : Spins n => hp ⟨n,σ⟩

private def unrestoredInput (u : RecoilSpace x.H) : RecoilSpace x.H :=
  (restore_memLp measurable_snd.neg (Lp.memLp u)).toLp
    (fun q : Four => restore x 0 (-q.2) (u q))

private theorem unrestoredInput_ae (u : RecoilSpace x.H) :
    unrestoredInput u =ᵐ[volume] fun q : Four => restore x 0 (-q.2) (u q) :=
  (restore_memLp measurable_snd.neg (Lp.memLp u)).coeFn_toLp

private theorem restored_unrestoredInput (u : RecoilSpace x.H) :
    restored (unrestoredInput u) = u := by
  apply Lp.ext
  filter_upwards [restored_ae (unrestoredInput u), unrestoredInput_ae u] with q h₁ h₂
  rw [h₁, h₂]
  simpa only [neg_neg] using restore_inverse (-q.2) (u q)

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {price : Body.Calibration b} {G : Feed price P}
  {v : x.H.E} {z : QG.ScalarModel.BH.IdleLaw.Slot}

/-- The original coherent travelling and placed field before its final
common restoration. -/
def continuedInput (U : JointContinuation G v z) (g : Mat3) (a : PartnerFrame.Signs) :
    RecoilSpace x.H := unrestoredInput (U.input g a)

theorem continuedInput_ae (U : JointContinuation G v z) (a : PartnerFrame.Signs) :
    ∀ᵐ g ∂P.frame.μ, continuedInput U g a =ᵐ[volume] fun q : Four =>
      ∑ l, G.place z l (travelling G v g a z l q) := by
  filter_upwards [U.section_ae] with g hg
  filter_upwards [hg a, unrestoredInput_ae (U.input g a)] with q hU hC
  change U.input g a q = fieldContinued G v g a z q at hU
  unfold continuedInput
  rw [hC, hU, QG.Canonical.BH.IdleLaw.fieldContinued, restore_inverse]

/-- Native cut on the unshifted Fourier coefficient of the actual field
before its common restoration. -/
def ContinuedInputMomentum (U : JointContinuation G v z) (a : PartnerFrame.Signs) : Prop :=
  ∀ᵐ g ∂P.frame.μ, ∀ᵐ q ∂(volume : Measure Four),
    0.02 * r s.1 < ‖q.2‖ → G.recoil.fourier (continuedInput U g a) q = 0

/-- The native precut radius is retained in the joint total-momentum
support of the original field after restoration. -/
theorem transform_totalMomentum_le (U : JointContinuation G v z) (a : PartnerFrame.Signs)
    (d : ℝ) (h : ∀ᵐ g ∂P.frame.μ, ∀ᵐ q ∂(volume : Measure Four),
      d < ‖q.2‖ → G.recoil.fourier (continuedInput U g a) q = 0) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      BodyPlacement.Supported x (U.transform a q)
        (fun _ k _ => ‖q.2.2 + Body.momentum c k‖ ≤ d) := by
  have hFibre : ∀ᵐ g ∂P.frame.μ, ∀ᵐ q : Four ∂volume,
      BodyPlacement.Supported x (U.transform a (g,q))
        (fun _ k _ => ‖q.2 + Body.momentum c k‖ ≤ d) := by
    filter_upwards [h, U.transform_ae] with g hg hT
    have hc := restored_fourier_supported G.recoil (continuedInput U g a)
      (A := {p : Space3 | ‖p‖ ≤ d})
      (measurableSet_le continuous_norm.measurable measurable_const)
      (hg.mono fun q hq hNot => hq (lt_of_not_ge hNot))
    rw [show restored (continuedInput U g a) = U.input g a from restored_unrestoredInput _]
      at hc
    filter_upwards [hc, hT a] with q hq hEq
    change U.transform a (g,q) = _ at hEq
    rw [hEq]
    exact hq
  let μ := P.frame.μ
  let ν : Measure Four := volume
  let R := U.transform a
  have hS := (U.square a)
  have hSpin (i : WaveIndex) : ∀ᵐ q ∂μ.prod ν, ∀ᵐ k : Shell i.1 ∂volume,
      x.F.wave i.1 (R q) k i.2 ≠ 0 → ‖q.2.2 + Body.momentum c k‖ ≤ d := by
    let W := jointClass x.F hS i
    let good (q : (Mat3 × Four) × Shell i.1) :=
      W q ≠ 0 → ‖q.1.2.2 + Body.momentum c q.2‖ ≤ d
    have hGood : MeasurableSet {q | good q} := by
      have hZ : MeasurableSet {q | W q = 0} :=
        measurableSet_eq_fun (Lp.stronglyMeasurable W).measurable measurable_const
      have hM : MeasurableSet {q : (Mat3 × Four) × Shell i.1 |
          ‖q.1.2.2 + Body.momentum c q.2‖ ≤ d} :=
        measurableSet_le (by unfold Body.momentum; fun_prop) measurable_const
      convert hZ.union hM using 1
      ext q
      simp only [good, Set.mem_ofPred_eq, Set.mem_union]
      tauto
    let E : ((Mat3 × Four) × Shell i.1) ≃ᵐ Mat3 × Four × Shell i.1 :=
      MeasurableEquiv.prodAssoc
    have hJoint := Measure.ae_ae_of_ae_prod
      ((measurePreserving_prodAssoc μ ν (waveMeasure i)).quasiMeasurePreserving.ae
        (p := fun q : Mat3 × Four × Shell i.1 => good (E.symm q))
        (by
          apply (Measure.ae_prod_iff_ae_ae (E.symm.measurable hGood)).mpr
          filter_upwards [hFibre,
            Measure.ae_ae_of_ae_prod (jointClass_sections x.F hS i)] with g hg hW
          have hOuter : MeasurableSet {q : Four × Shell i.1 | good ((g,q.1),q.2)} :=
            (Measurable.prodMk (measurable_const.prodMk measurable_fst) measurable_snd) hGood
          apply (Measure.ae_prod_iff_ae_ae hOuter).mpr
          filter_upwards [hg, hW] with q hq hw
          filter_upwards [hq i.1, hw] with k hk hWk
          exact fun hne => hk i.2 (hWk ▸ hne)))
    filter_upwards [hJoint, jointClass_sections x.F hS i] with q hGoodq hW
    filter_upwards [hGoodq, hW] with k hk hw
    exact fun hne => hk (hw.symm ▸ hne)
  filter_upwards [ae_all_iff.mpr hSpin] with q hq n
  exact ae_all_iff.mpr fun σ : Spins n => hq ⟨n,σ⟩

/-- The manuscript total-momentum window follows by taking the
corresponding radius in the joint support statement. -/
theorem transform_totalMomentum (U : JointContinuation G v z) (a : PartnerFrame.Signs)
    (h : ContinuedInputMomentum U a) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four),
      TotalMomentum x s q.2.2 (U.transform a q) :=
  transform_totalMomentum_le U a (0.02 * r s.1) h

private def precutTransform : RecoilTransform x.H where
  fourier := G.precut.fourier
  kernel := G.precut.kernel

private theorem precutTransform_eq :
    (precutTransform (G := G)).fourier = G.recoil.fourier := by
  apply LinearIsometryEquiv.ext
  intro u
  let T := precutTransform (G := G)
  let S : Set (RecoilSpace x.H) := {v | T.fourier v = G.recoil.fourier v}
  have hS : IsClosed S := isClosed_eq T.fourier.continuous G.recoil.fourier.continuous
  apply hS.closure_subset_iff.mpr _ (integrable_dense u)
  intro a ha
  apply Lp.ext
  filter_upwards [T.kernel a ha, G.recoil.kernel a ha] with q h₁ h₂
  exact h₁.trans h₂.symm

/-- The native translating precut gives an exact external momentum
cut on every original old section, before the moving and pack maps. -/
theorem precut_fourier_momentum (G : Feed price P) (v : RecoilSpace x.H) :
    ∀ᵐ q ∂(volume : Measure Four),
      r s.1 ^ (1 / 4 : ℝ) < ‖q.2‖ → G.recoil.fourier (G.precut.apply v) q = 0 := by
  let T := precutTransform (G := G)
  let u := Precut.retainFourier s (T.fourier (G.precut.guarded v))
  have hA : G.precut.apply v = G.precut.fibre.compLp (T.fourier.symm u) := rfl
  rw [← precutTransform_eq (G := G), hA, recoil_commute_compLp, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [G.precut.fibre.coeFn_compLp u,
    Precut.retainFourier_ae s (T.fourier (G.precut.guarded v))] with q hq hU hlarge
  have hN : q ∉ Precut.translatingWindow s := fun h => (not_le_of_gt hlarge) h.1
  rw [hq, hU, Set.indicator_of_notMem hN, map_zero]

/-- Once the native spatial cut is known on the full continuation, the
original guarded keys lie in the low emission enclosure. -/
theorem recoilKey_residual_of_continuedInput (U : JointContinuation G v z)
    (hLow : QG.ScalarModel.BH.IdleLaw.mass s z.amount ≤ threshold s)
    (a : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 volume)
    (h : ContinuedInputMomentum U a) :
    EmissionSpace.Residual x price s P.frame.μ P.initial P.d.partner G.bodies.τ G.bodies.C
      (PhysicalPackedCoefficientSynthesis.recoilKey P (U.transform a) j) :=
  PhysicalOrderedLowResidual.recoilKey_residual G hLow U a j hk (transform_totalMomentum U a h)

end QG.Scalar.Microscopic.PhysicalRecoilMomentum
