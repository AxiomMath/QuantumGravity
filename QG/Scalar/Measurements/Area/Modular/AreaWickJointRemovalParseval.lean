import QG.Scalar.Measurements.Area.Modular.AreaWickJointRemovalModes
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale
import QG.Scalar.Integration.Calibration.WeightedShellOccupation

/-! Parseval for the original joint number and momentum graph. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Integration
open QG.Boson.Removal
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private graph_operator_of_shift ordinary_annihilation_on_coherent
  from QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval
open private areaWick_joint_core_weights from QG.Scalar.Measurements.Area.Modular.AreaWickJointRemovalModes

/-- The normalized quadrature differences resolve the first joint graph
diagonal on the original Fock carrier. -/
theorem areaWick_joint_annihilation_rows {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (X Y : ℕ → Spectrum H)
    (hModes : ∀ i, Amplitude (areaWickJointMode b i) ∧
      Amplitude (weightAmp (labelWeight 1) (areaWickJointMode b i)))
    (hX : ∀ i, Stone (X i) (fun t => S.displacement (t • areaWickJointMode b i)))
    (hY : ∀ i, Stone (Y i) (fun t => S.displacement (t • (Complex.I • areaWickJointMode b i)))) :
    let E := S.jointEnergy 1 1
    let G := graphInverse E 1
    ∃ A B : ℕ → Op H,
      (∀ i v, Graph (X i).operator (G v) (A i v)) ∧
      (∀ i v, Graph (Y i).operator (G v) (B i v)) ∧
      ∀ v, HasSum (fun i => ‖(1/2 : ℂ) • (B i v - Complex.I • A i v)‖^2)
        (⟪G v, v - G v⟫_ℂ).re := by
  let E := S.jointEnergy 1 1
  let G := graphInverse E 1
  let f (i : ℕ) := areaWickJointMode b i
  have hScale := S.jointScale zero_lt_one zero_le_one
  have hE := hScale.nonnegative
  obtain ⟨_, _, hReal⟩ := ordinary_linear_graph_on_scale S zero_lt_one hScale 0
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
  let tests : Set H.E := {v | ∃ z : Label, BoundedLabel 1 z ∧ G v = S.expVec (amplitude 1 z)}
  let V := Submodule.span ℂ tests
  have hInv (v y : H.E) : Graph (E.power 1) v y ↔ v = G y := by
    simpa only [Nat.cast_one] using graphInverse_iff hE 1 v y
  have hCore := hScale.core (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hd : Dense (V : Set H.E) := by
    have hspan : S.annularSpan 1 ≤ V.map G.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      have hx : S.expVec (amplitude 1 z) ∈ (E.power 1).domain :=
        hCore.1 (Submodule.subset_span ⟨z, hz, rfl⟩)
      let x : (E.power 1).domain := ⟨_, hx⟩
      have hG : G (E.power 1 x) = S.expVec (amplitude 1 z) :=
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
    have hzA := amplitude_valid zero_lt_one z
    have hwA := amplitude_valid zero_lt_one w
    obtain ⟨u, hu⟩ := (shift_config_iff hzA).mp (shift_zero_of_commuting zero_lt_one hz.1)
    obtain ⟨v, hv⟩ := (shift_config_iff hwA).mp (shift_zero_of_commuting zero_lt_one hw.1)
    have hGu : G x = S.expVec (configuration u) := hzG.trans (S.expVec_congr (config_valid _) hzA hu).symm
    have hGv : G y = S.expVec (configuration v) := hwG.trans (S.expVec_congr (config_valid _) hwA hv).symm
    have hu' := areaWick_joint_core_weights hz hu
    have hv' := areaWick_joint_core_weights hw hv
    have hT (i : ℕ) (r : H.E) (d : realFrameSpace) (hG : G r = S.expVec (configuration d)) :
        T i r = pairAmp (f i) (configuration d) • S.expVec (configuration d) := by
      apply ordinary_annihilation_on_coherent S (hModes i).1 (config_valid _) (hX i) (hY i)
      · rw [← hG]; exact hA i r
      · rw [← hG]; exact hB i r
    have hOperator := graph_operator_of_shift ((hInv (G y) y).mpr rfl)
    rw [hGv] at hOperator
    have hMeas : Measurable areaWickJointLeg := by unfold areaWickJointLeg; fun_prop
    change Graph (Spectrum.operator ((weightedCountShell hMeas).spectral S)) _ _ at hOperator
    have hPair := weightedCount_coherent_pair S hMeas (config_valid u) (config_valid v) hv'.2 hOperator
    rw [hGu, hGv, hPair]
    refine ((areaWick_joint_modes_parseval b u v hu'.1 hv'.1).mul_right _).congr_fun fun i => ?_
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

end QG.Scalar.Laboratory
