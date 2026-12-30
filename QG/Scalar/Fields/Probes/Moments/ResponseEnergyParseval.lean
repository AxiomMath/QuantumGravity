import QG.Scalar.Fields.Probes.Moments.ResponseEnergyCoherent
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyRowExtension
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph

/-! Parseval identifies the physical energy form with the ordinary
    annihilation rows on the full first shifted-energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private config_total from QG.Boson.Removal.Extension
open private weightAmp_of_ae_ball from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

private theorem bounded_configuration_weight {h : ℝ} (hh : 0 < h) {z : Label}
    (hz : BoundedLabel h z) {u : realFrameSpace}
    (hu : configuration u =ᵐ[volume] amplitude h z) :
    Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration u)) ∧
      Amplitude (weightAmp (fun k => h * ‖k‖) (configuration u)) := by
  obtain ⟨_, R, hR⟩ := hz
  have hSupp := hu.mono fun k hk hp => hk.trans (hR k hp)
  refine ⟨weightAmp_of_ae_ball (config_valid u) hSupp (by fun_prop)
    (Real.sqrt_nonneg (h * |R|)) (fun k hk => ?_),
    weightAmp_of_ae_ball (config_valid u) hSupp (by fun_prop)
      (mul_nonneg hh.le (abs_nonneg R)) (fun k hk => ?_)⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hk.trans (le_abs_self _)) hh.le)
  · rw [abs_of_nonneg (mul_nonneg hh.le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hk.trans (le_abs_self _)) hh.le

private theorem graph_operator_of_shift {H : Hilbert} {E : Spectrum H} {v y : H.E}
    (h : Graph (E.power 1) v y) : Graph E.operator v (y - v) := by
  apply (shiftGraph E 1 v (y-v)).mp
  simpa only [Spectrum.power, powerSymbol, Real.rpow_one, add_comm (1 : ℝ), one_smul,
    sub_add_cancel] using h

private theorem ordinary_annihilation_on_coherent {H : Hilbert} (S : Sectors H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {X Y : Spectrum H}
    (hX : Stone X (fun p => S.displacement (p • f)))
    (hY : Stone Y (fun p => S.displacement (p • (Complex.I • f))))
    {a b : H.E} (ha : Graph X.operator (S.expVec g) a)
    (hb : Graph Y.operator (S.expVec g) b) :
    (1/2 : ℂ) • (b - Complex.I • a) = pairAmp f g • S.expVec g := by
  obtain ⟨a', ha', haCoeff⟩ := ordinary_graph S hf hg hX
  obtain ⟨b', hb', hbCoeff⟩ := ordinary_graph S (amplitude_smul Complex.I hf) hg hY
  rw [graphUnique ha ha', graphUnique hb hb']
  apply eqByTotal (config_total S)
  intro u
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    haCoeff (config_valid u), hbCoeff (config_valid u), S.coherent_pair (config_valid u) hg,
    pair_smul_left, pair_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem ordinary_energy_annihilation_rows {H : Hilbert} {h : ℝ} (hh : 0 < h) (S : Sectors H)
    (b : WhiteBasis) (X Y : ℕ → Spectrum H)
    (hModes : ∀ i, let f := weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i))
      Amplitude f ∧ Amplitude (weightAmp (labelWeight 1) f))
    (hX : ∀ i, Stone (X i) (fun t => S.displacement
      (t • weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i)))))
    (hY : ∀ i, Stone (Y i) (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i)))))) :
    let E := (S.fock h).energy
    let G := graphInverse E 1
    ∃ A B : ℕ → Op H,
      (∀ i v, Graph (X i).operator (G v) (A i v)) ∧
      (∀ i v, Graph (Y i).operator (G v) (B i v)) ∧
      ∀ v, HasSum (fun i => ‖(1/2 : ℂ) • (B i v - Complex.I • A i v)‖^2)
        (⟪G v, v - G v⟫_ℂ).re := by
  let E := (S.fock h).energy
  let G := graphInverse E 1
  let f (i : ℕ) := weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i))
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨C, _, hReal⟩ := ordinary_linear_energy_graph S hh 0
  have hWeighted (i : ℕ) : Amplitude (weightAmp (labelWeight 1) (Complex.I • f i)) := by
    have he : weightAmp (labelWeight 1) (Complex.I • f i) =
        Complex.I • weightAmp (labelWeight 1) (f i) := by
      funext k j
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact amplitude_smul _ (hModes i).2
  choose A A' QA _ _ _ hA _ _ using fun i =>
    hReal (hModes i).1 (hModes i).2 (hX i)
  choose B B' QB _ _ _ hB _ _ using fun i =>
    hReal (amplitude_smul Complex.I (hModes i).1) (hWeighted i) (hY i)
  refine ⟨A, B, hA, hB, ?_⟩
  let T (i : ℕ) : Op H := (1/2 : ℂ) • (B i - Complex.I • A i)
  let tests : Set H.E := {v | ∃ z : Label, BoundedLabel h z ∧ G v = S.expVec (amplitude h z)}
  let V := Submodule.span ℂ tests
  have hInv (v y : H.E) : Graph (E.power 1) v y ↔ v = G y := by
    simpa only [Nat.cast_one] using graphInverse_iff hE 1 v y
  have hCore := S.energy_power_core hh zero_le_one
  have hd : Dense (V : Set H.E) := by
    have hspan : S.annularSpan h ≤ V.map G.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      have hx : S.expVec (amplitude h z) ∈ (E.power 1).domain :=
        hCore.1 (Submodule.subset_span ⟨z, hz, rfl⟩)
      let x : (E.power 1).domain := ⟨_, hx⟩
      have hG : G (E.power 1 x) = S.expVec (amplitude h z) :=
        ((hInv _ _).mp ⟨hx, rfl⟩).symm
      exact ⟨_, Submodule.subset_span ⟨z, hz, hG⟩, hG⟩
    intro y
    have hy := (hInv (G y) y).mpr rfl
    let v : (E.power 1).domain := ⟨G y, hy.choose⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, he⟩ := hCore.2 v ε hε
    obtain ⟨w, hw, hGw⟩ := hspan hx
    have hxw : E.power 1 x = w := graphUnique ⟨x.property, rfl⟩ ((hInv _ _).mpr hGw.symm)
    rw [hy.choose_spec, hxw] at he
    refine ⟨w, hw, ?_⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt he)
  have hTest (x y : H.E) (hx : x ∈ tests) (hy : y ∈ tests) :
      HasSum (fun i => ⟪T i x, T i y⟫_ℂ) ⟪G x, y - G y⟫_ℂ := by
    obtain ⟨z, hz, hzG⟩ := hx
    obtain ⟨w, hw, hwG⟩ := hy
    have hzA := amplitude_valid hh z
    have hwA := amplitude_valid hh w
    obtain ⟨u, hu⟩ := (shift_config_iff hzA).mp (shift_zero_of_commuting hh hz.1)
    obtain ⟨v, hv⟩ := (shift_config_iff hwA).mp (shift_zero_of_commuting hh hw.1)
    have hGu : G x = S.expVec (configuration u) := hzG.trans (S.expVec_congr (config_valid _) hzA hu).symm
    have hGv : G y = S.expVec (configuration v) := hwG.trans (S.expVec_congr (config_valid _) hwA hv).symm
    have hu' := bounded_configuration_weight hh hz hu
    have hv' := bounded_configuration_weight hh hw hv
    have hT (i : ℕ) (r : H.E) (d : realFrameSpace) (hG : G r = S.expVec (configuration d)) :
        T i r = pairAmp (f i) (configuration d) • S.expVec (configuration d) := by
      apply ordinary_annihilation_on_coherent S (hModes i).1 (config_valid _) (hX i) (hY i)
      · rw [← hG]; exact hA i r
      · rw [← hG]; exact hB i r
    have hOperator := graph_operator_of_shift ((hInv (G y) y).mpr rfl)
    rw [hGv] at hOperator
    have hPair := coherent_energy_pair S h (config_valid u) (config_valid v) hv'.2 hOperator
    rw [hGu, hGv, hPair]
    refine ((weighted_white_parseval b hh.le u v hu'.1 hv'.1).mul_right _).congr_fun fun i => ?_
    rw [hT i x u hGu, hT i y v hGv, inner_smul_left, inner_smul_right, S.coherent_pair
      (config_valid _) (config_valid _)]
    ring
  have hLeft (y : H.E) (hy : y ∈ tests) :
      ∀ x ∈ V, HasSum (fun i => ⟪T i x, T i y⟫_ℂ) ⟪G x, y - G y⟫_ℂ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hTest x y hx hy
    | zero => simpa only [map_zero, inner_zero_left] using hasSum_zero
    | add x z _ _ hx hz => simpa only [map_add, inner_add_left] using hx.add hz
    | smul c x _ hx =>
      simpa only [map_smul, inner_smul_left] using hx.mul_left (conj c)
  have hBoth (x : H.E) (hx : x ∈ V) :
      ∀ y ∈ V, HasSum (fun i => ⟪T i x, T i y⟫_ℂ) ⟪G x, y - G y⟫_ℂ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hLeft y hy x hx
    | zero => simpa only [map_zero, sub_zero, inner_zero_right] using hasSum_zero
    | add y z _ _ hy hz => simpa only [map_add, add_sub_add_comm, inner_add_right] using hy.add hz
    | smul c y _ hy =>
      simpa only [map_smul, ← smul_sub, inner_smul_right] using hy.mul_left c
  have hDiag (v : H.E) (hv : v ∈ V) :
      HasSum (fun i => ‖T i v‖^2) (⟪G v, v - G v⟫_ℂ).re :=
    (Complex.hasSum_re (hBoth v hv v hv)).congr_fun fun _ => by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hContinuity : Continuous (fun v : H.E => (⟪G v, v - G v⟫_ℂ).re) :=
    Complex.continuous_re.comp (G.continuous.inner (continuous_id.sub G.continuous))
  have hBound (v : H.E) : (⟪G v, v-G v⟫_ℂ).re ≤ 2^2 * ‖v‖^2 := by
    obtain ⟨z, hz, hn⟩ := powerMono hE zero_le_one ((hInv (G v) v).mpr rfl)
    rw [powerZero] at hz
    rw [← hz] at hn
    calc
      _ ≤ ‖⟪G v, v-G v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖G v‖ * ‖v-G v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖v‖ + ‖v‖) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add le_rfl hn)
      _ ≤ _ := by nlinarith [sq_nonneg ‖v‖]
  exact hasSum_norm_sq_of_dense_rows T _ hContinuity (by norm_num) hBound hd hDiag

end QG.Scalar.Fields
