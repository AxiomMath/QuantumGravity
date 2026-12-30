import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import QG.Recognition.Uniform
import QG.Boson.LegActions
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod

/-! The installed rim clip and a true-energy form-graph bound for its force. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace FourierTransform Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.Canonical QG.Canonical.Stations QG.Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

private theorem pilotSqrtLevels_pos (a : Arm w L) : 0 < Real.sqrt a.P :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 a.levels_positive)

/-- Exactly the symbol used by the bounded generator in the rim window. -/
def rimClip (design : PilotSettings.Design) (a : Arm w L) : SchwartzMap ℝ ℂ := by
  let d := Real.sqrt a.P
  have hd : d ≠ 0 := (pilotSqrtLevels_pos a).ne'
  have hc : HasCompactSupport (fun r => design.saturation (r / d)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      design.saturationCompact.comp_smul (inv_ne_zero hd)
  have hs : ContDiff ℝ ∞ design.saturation :=
    contDiff_infty.mpr design.saturationSmooth
  exact ((hc.mul_left (f := fun _ => d)).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := d)).mul
      (hs.comp (contDiff_id.div_const d))))

@[simp] theorem rimClip_apply (design : PilotSettings.Design) (a : Arm w L) (r : ℝ) :
    rimClip design a r = ↑(Real.sqrt a.P * design.saturation (r / Real.sqrt a.P)) :=
  rfl

theorem rimClip_eq_self (design : PilotSettings.Design) (a : Arm w L) {r : ℝ}
    (hr : |r| ≤ Real.sqrt a.P) : rimClip design a r = (r : ℂ) := by
  have hd := pilotSqrtLevels_pos a
  have h : |r / Real.sqrt a.P| ≤ design.saturationRadius := by
    rw [abs_div, abs_of_pos hd]
    exact ((div_le_iff₀ hd).2 (by simpa using hr)).trans design.saturationLarge
  rw [rimClip_apply, design.saturationIdentity _ h]
  congr 1
  field_simp

section StoneFourier

variable {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}

private theorem stoneLine_continuous (hU : Stone A U) (v : H.E) :
    Continuous (fun t => U t v) := by
  simp_rw [hU.1]
  exact continuousBoundedOrbit A v (f := wave)
    (by unfold Function.uncurry wave; fun_prop) zero_le_one fun t e => (waveNorm t e).le

private theorem stoneFourier_integrable (hU : Stone A U) (f : SchwartzMap ℝ ℂ) (v : H.E) :
    Integrable (fun ξ : ℝ => (𝓕 f) ξ • U (2 * Real.pi * ξ) v) := by
  have hc : Continuous (fun ξ : ℝ => (𝓕 f) ξ • U (2 * Real.pi * ξ) v) :=
    (𝓕 f).continuous.smul ((stoneLine_continuous hU v).comp (by fun_prop))
  refine ((𝓕 f).integrable.norm.mul_const ‖v‖).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun ξ => by rw [norm_smul, LinearIsometryEquiv.norm_map]

private def stoneFourierOp (hU : Stone A U) (f : SchwartzMap ℝ ℂ) : Op H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ ξ : ℝ, (𝓕 f) ξ • U (2 * Real.pi * ξ) v
      map_add' := fun v z => by
        simp_rw [map_add, smul_add]
        exact integral_add (stoneFourier_integrable hU f v) (stoneFourier_integrable hU f z)
      map_smul' := fun k v => by
        simp_rw [RingHom.id_apply, map_smul, smul_comm ((𝓕 f) _) k, integral_smul] }
    (∫ ξ : ℝ, ‖(𝓕 f) ξ‖) fun v => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const]

private theorem schwartzBB (f : SchwartzMap ℝ ℂ) : IsBoundedBorel (f : ℝ → ℂ) := by
  refine ⟨f.continuous.measurable, ?_⟩
  obtain ⟨C, hC⟩ := f.decay 0 0
  exact ⟨C, fun e => by simpa using hC.2 e⟩

private theorem inverseFourier_wave (f : SchwartzMap ℝ ℂ) (e : ℝ) :
    (∫ ξ : ℝ, (𝓕 f) ξ * wave (2 * Real.pi * ξ) e) = f e := by
  have h := DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) f) e
  change ((𝓕⁻ (𝓕 f) : SchwartzMap ℝ ℂ) : ℝ → ℂ) e = f e at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [wave, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc] using h

/-- Fourier inversion for the bounded Stone calculus, as a Bochner integral
on each column. The Stone parameter is 2π ξ with Mathlib's Fourier law. -/
theorem bounded_eq_stoneFourier (hU : Stone A U) (f : SchwartzMap ℝ ℂ) (v : H.E) :
    A.bounded f v = ∫ ξ : ℝ, (𝓕 f) ξ • U (2 * Real.pi * ξ) v := by
  have hop : A.bounded f = stoneFourierOp hU f := by
    apply operatorDiag
    intro u
    let := A.finite u
    have hF : Integrable (fun p : ℝ × ℝ =>
        (𝓕 f) p.1 * wave (2 * Real.pi * p.1) p.2) (volume.prod (A.law u)) := by
      refine ((𝓕 f).integrable.norm.mul_prod
        (integrable_const (μ := A.law u) (1 : ℝ))).mono'
        (Continuous.aestronglyMeasurable ?_) ?_
      · unfold wave
        fun_prop
      · exact ae_of_all _ fun p => by rw [norm_mul, waveNorm]
    change ⟪u, A.bounded f u⟫_ℂ = (innerSL ℂ u) (∫ ξ : ℝ, (𝓕 f) ξ • U (2 * Real.pi * ξ) u)
    rw [boundedDiag _ (schwartzBB f), ← (innerSL ℂ u).integral_comp_comm
      (stoneFourier_integrable hU f u)]
    have hdiag (ξ : ℝ) : ⟪u, U (2 * Real.pi * ξ) u⟫_ℂ =
        ∫ e, wave (2 * Real.pi * ξ) e ∂A.law u := by
      rw [hU.1]
      exact boundedDiag A (waveBB _) u
    calc
      _ = ∫ e, (∫ ξ : ℝ, (𝓕 f) ξ * wave (2 * Real.pi * ξ) e) ∂A.law u := by
        simp_rw [inverseFourier_wave]
      _ = ∫ ξ : ℝ, (∫ e, (𝓕 f) ξ * wave (2 * Real.pi * ξ) e ∂A.law u) :=
        (integral_integral_swap hF).symm
      _ = _ := by
        apply integral_congr_ae
        refine ae_of_all _ fun ξ => ?_
        change (∫ e, (𝓕 f) ξ * wave (2 * Real.pi * ξ) e ∂A.law u) =
          (innerSL ℂ u) ((𝓕 f) ξ • U (2 * Real.pi * ξ) u)
        rw [integral_const_mul, map_smul, smul_eq_mul]
        exact congrArg ((𝓕 f) ξ * ·) (hdiag ξ).symm
  rw [hop]
  rfl

end StoneFourier

section RootGraph

variable {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}

/-- An integrable Fourier-weighted majorant on the actual unitary orbit
propagates the square-root graph of a separate energy spectrum. -/
theorem bounded_root_of_stoneFourier (hU : Stone A U) (energy : Spectrum H)
    (f : SchwartzMap ℝ ℂ) (v : H.E) {bound : ℝ → ℝ}
    (hb : Integrable (fun ξ : ℝ => ‖(𝓕 f) ξ‖ * bound ξ))
    (hg : ∀ᵐ ξ ∂volume,
      ∃ z, Graph energy.root (U (2 * Real.pi * ξ) v) z ∧ ‖z‖ ≤ bound ξ) :
    ∃ z, Graph energy.root (A.bounded f v) z ∧
      ‖z‖ ≤ ∫ ξ : ℝ, ‖(𝓕 f) ξ‖ * bound ξ := by
  rw [bounded_eq_stoneFourier hU]
  apply rootIntegral_of_ae_graph_bound energy (stoneFourier_integrable hU f v) hb
  filter_upwards [hg] with ξ hξ
  obtain ⟨z, hz, hzN⟩ := hξ
  refine ⟨(𝓕 f) ξ • z, graphMem.mpr (energy.root.graph.smul_mem _ (graphMem.mp hz)), ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hzN (norm_nonneg _)

/-- The Fourier cost for affine growth in the Stone parameter. -/
def stoneFourierCost (f : SchwartzMap ℝ ℂ) : ℝ :=
  ∫ ξ : ℝ, ‖(𝓕 f) ξ‖ * (1 + |2 * Real.pi * ξ|)

private theorem stoneFourierCost_integrable (f : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => ‖(𝓕 f) ξ‖ * (1 + |2 * Real.pi * ξ|)) := by
  have h₁ := (𝓕 f).integrable_pow_mul volume 1
  convert ((𝓕 f).integrable.norm.add (h₁.const_mul |2 * Real.pi|)) using 1
  ext ξ
  simp only [Pi.add_apply, abs_mul, pow_one, Real.norm_eq_abs]
  ring

theorem stoneFourierCost_nonneg (f : SchwartzMap ℝ ℂ) : 0 ≤ stoneFourierCost f :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (by positivity)

theorem bounded_root_of_affine_stone (hU : Stone A U) (energy : Spectrum H)
    (f : SchwartzMap ℝ ℂ) (v : H.E) {B : ℝ}
    (hg : ∀ q : ℝ, ∃ z, Graph energy.root (U q v) z ∧ ‖z‖ ≤ (1 + |q|) * B) :
    ∃ z, Graph energy.root (A.bounded f v) z ∧ ‖z‖ ≤ stoneFourierCost f * B := by
  have hb : Integrable (fun ξ : ℝ => ‖(𝓕 f) ξ‖ * ((1 + |2 * Real.pi * ξ|) * B)) := by
    simpa only [mul_assoc] using (stoneFourierCost_integrable f).mul_const B
  obtain ⟨z, hz, hzN⟩ := bounded_root_of_stoneFourier hU energy f v hb
    (ae_of_all _ fun ξ => hg (2 * Real.pi * ξ))
  exact ⟨z, hz, by simpa only [← mul_assoc, integral_mul_const, stoneFourierCost] using hzN⟩

end RootGraph

section Rim

/-- The affine form estimate required from the canonical physical Weyl
line at this dilated axis. Its constant covers every signed parameter
and every column of the true-energy form domain. -/
def PilotWeylRootBound (w : Field x) (f : Amp) (M : ℝ) : Prop :=
  ∀ q : ℝ, ∀ {v p : x.H.E}, Graph x.D.energy.root v p →
    ∃ z, Graph x.D.energy.root (w.W (q • f) v) z ∧
      ‖z‖ ≤ (1 + |q|) * (M * (‖v‖ + ‖p‖))

/-- The rim generator is the literal registered Fourier integral on the
physical Weyl line of the dilated axis. -/
theorem rimGenerator_eq_weylIntegral (a : Arm w L) (design : PilotSettings.Design)
    (hL : 0 < L) (t : ℝ)
    (hgen : a.generator t = (w.Φ (dilate L (a.axis t))).bounded (rimClip design a))
    (v : x.H.E) :
    a.generator t v = ∫ ξ : ℝ, (𝓕 (rimClip design a)) ξ •
      w.W ((2 * Real.pi * ξ) • dilate L (a.axis t)) v := by
  rw [hgen]
  exact bounded_eq_stoneFourier
    (w.physical _ (QG.Boson.dilate_valid hL (a.valid.2.2 t))) (rimClip design a) v

theorem rimGenerator_root_bound (a : Arm w L) (design : PilotSettings.Design)
    (hL : 0 < L) (t : ℝ)
    (hgen : a.generator t = (w.Φ (dilate L (a.axis t))).bounded (rimClip design a))
    {M : ℝ} (hW : PilotWeylRootBound w (dilate L (a.axis t)) M)
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∃ z, Graph x.D.energy.root (a.generator t v) z ∧
      ‖z‖ ≤ stoneFourierCost (rimClip design a) * (M * (‖v‖ + ‖p‖)) := by
  rw [hgen]
  exact bounded_root_of_affine_stone
    (w.physical _ (QG.Boson.dilate_valid hL (a.valid.2.2 t))) x.D.energy
    (rimClip design a) v (fun q => hW q hp)

private theorem root_smul_real (b : ℝ) {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    Graph x.D.energy.root (b • v) (b • p) := by
  simpa only [Complex.coe_smul] using
    (graphMem.mpr (x.D.energy.root.graph.smul_mem (b : ℂ) (graphMem.mp hp)) :
      Graph x.D.energy.root ((b : ℂ) • v) ((b : ℂ) • p))

/-- The exact force graph bound with a supplier for the compressed
generator. For a nontrivial cut this is a bound on the entire product
with both copies of the installed cut. -/
theorem pilotForce_root_of_compressed (a : Arm w L) (j : Fin a.P) (s : ℝ)
    {v p q : x.H.E} (hp : Graph x.D.energy.root v p)
    (hq : Graph x.D.energy.root
      ((a.cut (s / L) * a.generator (s / L) * a.cut (s / L)) v) q) :
    ∃ z, Graph x.D.energy.root (a.H j s v) z ∧
      ‖z‖ ≤ |a.offset s| * ‖p‖ +
        |-c.hbar / L * Real.sqrt j.val * a.h (s / L)| * ‖q‖ := by
  let b := -c.hbar / L * Real.sqrt j.val * a.h (s / L)
  refine ⟨a.offset s • p + b • q, ?_, ?_⟩
  · rw [(a.force j s).1]
    change Graph x.D.energy.root
      (a.offset s • v + b • ((a.cut (s / L) * a.generator (s / L) * a.cut (s / L)) v)) _
    exact graphMem.mpr (x.D.energy.root.graph.add_mem
      (graphMem.mp (root_smul_real _ hp)) (graphMem.mp (root_smul_real _ hq)))
  · simpa only [norm_smul, Real.norm_eq_abs, b] using
      (norm_add_le (a.offset s • p) (b • q))

/-- The true-energy square-root form estimate for the literal rim
Hamiltonian at physical time s, including its offset and pulse. -/
theorem rimForce_root_bound (a : Arm w L) (design : PilotSettings.Design)
    (hL : 0 < L) (j : Fin a.P) (s : ℝ)
    (hcut : a.cut (s / L) = 1)
    (hgen : a.generator (s / L) =
      (w.Φ (dilate L (a.axis (s / L)))).bounded (rimClip design a))
    {M : ℝ} (hW : PilotWeylRootBound w (dilate L (a.axis (s / L))) M)
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∃ z, Graph x.D.energy.root (a.H j s v) z ∧
      ‖z‖ ≤ |a.offset s| * ‖p‖ +
        |-c.hbar / L * Real.sqrt j.val * a.h (s / L)| *
          (stoneFourierCost (rimClip design a) * (M * (‖v‖ + ‖p‖))) := by
  obtain ⟨q, hq, hqN⟩ := rimGenerator_root_bound a design hL (s / L) hgen hW hp
  have hq' : Graph x.D.energy.root
      ((a.cut (s / L) * a.generator (s / L) * a.cut (s / L)) v) q := by
    simpa only [hcut, one_mul, mul_one] using hq
  obtain ⟨z, hz, hzN⟩ := pilotForce_root_of_compressed a j s hp hq'
  exact ⟨z, hz, hzN.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hqN (abs_nonneg _)) _)⟩

end Rim

section RegisteredRim

open QG.ScalarModel.Null
open QG.ScalarModel.Stations (Record)
open QG.Canonical.Null QG.Witness QG.Canonical.StationSources

variable {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {C : ℝ}

/-- Both operator identities come from the selected plan's rim window. -/
theorem pilotPlan_rim_clip (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {f : TT} {y p : Space3} (hsite : T.sites i r = .rim f y p) :
    (∀ t, (T.arms i r).cut t = 1) ∧
      ∀ t, (T.arms i r).generator t =
        (w.Φ (dilate L ((T.arms i r).axis t))).bounded (rimClip T.design (T.arms i r)) := by
  have hwin := (T.limits.2.2 i r).2.2
  unfold Window at hwin
  rw [hsite] at hwin
  rcases hwin with ⟨_, _, _, _, _, _, hcut, _, _, _, _, hgen, _⟩
  exact ⟨hcut, hgen⟩

/-- A relative envelope on the square-root domain for the rim force. -/
def rimForceEnvelope (a : Arm w L) (design : PilotSettings.Design)
    (j : Fin a.P) (M s : ℝ) : ℝ :=
  |a.offset s| + |-c.hbar / L * Real.sqrt j.val * a.h (s / L)| *
    (stoneFourierCost (rimClip design a) * M)

/-- The selected plan's literal force on every true-energy form column. -/
theorem pilotPlan_rimForce_root_bound (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {f : TT} {y p : Space3} (hsite : T.sites i r = .rim f y p)
    (hL : 0 < L) (j : Fin (T.arms i r).P) (s : ℝ)
    {M : ℝ} (hW : PilotWeylRootBound w (dilate L ((T.arms i r).axis (s / L))) M)
    {v q : x.H.E} (hq : Graph x.D.energy.root v q) :
    ∃ z, Graph x.D.energy.root ((T.arms i r).H j s v) z ∧
      ‖z‖ ≤ rimForceEnvelope (T.arms i r) T.design j M s * (‖v‖ + ‖q‖) := by
  obtain ⟨hc, hg⟩ := pilotPlan_rim_clip T i r hsite
  obtain ⟨z, hz, hzN⟩ := rimForce_root_bound (T.arms i r) T.design hL j s
    (hc _) (hg _) hW hq
  refine ⟨z, hz, hzN.trans ?_⟩
  unfold rimForceEnvelope
  rw [add_mul]
  simp only [mul_assoc]
  gcongr
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- On the reached stock, the installed rim force supplies the source
criterion from a form-domain bound on the actual propagated columns.
The integrated envelope is in physical time on the interval to the stop. -/
theorem pilotPlan_rimSectorSource_of_reached (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {f : TT} {y p : Space3} (hsite : T.sites i r = .rim f y p)
    (hL : 0 < L) (j : Fin (T.arms i r).P) (stock : State x.H)
    (incoming : stock.mean x.D.energy ≠ ⊤) {t M : ℝ} {propagation : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hW : ∀ᵐ s ∂volume.restrict (Set.Ioc (L * (T.arms i r).start) t),
      PilotWeylRootBound w (dilate L ((T.arms i r).axis (s / L))) M)
    (hpropagation : ∀ n q, Graph x.D.energy.root (stock.vec n) q →
      ∀ᵐ s ∂volume.restrict (Set.Ioc (L * (T.arms i r).start) t),
        ∃ u, Graph x.D.energy.root ((T.arms i r).U j s (stock.vec n)) u ∧
          ‖stock.vec n‖ + ‖u‖ ≤ propagation s * (‖stock.vec n‖ + ‖q‖))
    (hIntegrable : IntegrableOn
      (fun s => rimForceEnvelope (T.arms i r) T.design j M s * propagation s)
      (Set.Ioc (L * (T.arms i r).start) t)) :
    PilotSectorSourceFormBound (T.arms i r) j stock t := by
  apply pilotSectorSourceFormBound_of_relative (T.arms i r) j stock incoming hIntegrable
  intro n q hq
  filter_upwards [hW, hpropagation n q hq] with s hw hU
  obtain ⟨u, hu, huN⟩ := hU
  obtain ⟨z, hz, hzN⟩ := pilotPlan_rimForce_root_bound T i r hsite hL j s hw hu
  have hEnvelope : 0 ≤ rimForceEnvelope (T.arms i r) T.design j M s := by
    unfold rimForceEnvelope
    have := stoneFourierCost_nonneg (rimClip T.design (T.arms i r))
    positivity
  refine ⟨z, hz, hzN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map, mul_assoc]
  exact mul_le_mul_of_nonneg_left huN hEnvelope

end RegisteredRim

end QG.Scalar.Laboratory.NativePilotAdmission
