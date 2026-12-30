import QG.Scalar.Integration.Calibration.GaussianCovarianceContraction
import QG.Scalar.Integration.Calibration.WeightedShellOccupation
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval

/-! Ordinary weighted annihilation rows on the physical free-energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Recognition Spectral Removal
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Fields
open private graph_operator_of_shift ordinary_annihilation_on_coherent
  from QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval

set_option autoImplicit false

private theorem weightAmp_of_bound {f : Amp} (hf : Amplitude f) {w : Space3 → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ k, |w k| ≤ M) :
    Amplitude (weightAmp w f) := by
  refine ⟨fun i => ((hf.1 i).const_mul (M : ℂ)).mono ?_ ?_, ?_⟩
  · exact hw.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
  · apply ae_of_all
    intro k
    change ‖(w k : ℂ) * f k i‖ ≤ ‖(M : ℂ) * f k i‖
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)
  · filter_upwards [hf.2] with k hk using screen_smul (w k : ℂ) hk

set_option maxHeartbeats 2200000 in
/-- Parseval for a bounded physical one-particle weight, on the full
ordinary free-energy graph. The shell output uses the original momentum
and count coordinates. -/
theorem ordinary_weighted_annihilation_rows {H : Hilbert} {h C M : ℝ}
    (hh : 0 < h) (S : Sectors H) (q : Prior) {w : Space3 → ℝ}
    (hw : Measurable w) (hC : 0 ≤ C)
    (hWeight : ∀ k, 0 ≤ w k ∧ w k ≤ C * (h * ‖k‖))
    (hBdd : ∀ k, w k ≤ M) (X Y : ℕ → Spectrum H)
    (hModes : ∀ i, let f := weightAmp (fun k => Real.sqrt (w k)) (q.e i)
      Amplitude f ∧ Amplitude (weightAmp (labelWeight 1) f))
    (hX : ∀ i, Stone (X i) (fun t => S.displacement
      (t • weightAmp (fun k => Real.sqrt (w k)) (q.e i))))
    (hY : ∀ i, Stone (Y i) (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => Real.sqrt (w k)) (q.e i))))) :
    let E := (S.fock h).energy
    let G := graphInverse E 1
    ∃ A B : ℕ → Op H, ∃ W : Op H,
      (∀ i v, Graph (X i).operator (G v) (A i v)) ∧
      (∀ i v, Graph (Y i).operator (G v) (B i v)) ∧
      (∀ v, Graph (Spectrum.operator ((weightedCountShell hw).spectral S)) (G v) (W v)) ∧
      ∀ v, HasSum (fun i => ‖(1/2 : ℂ) • (B i v - Complex.I • A i v)‖^2)
        (⟪G v, W v⟫_ℂ).re := by
  let E := (S.fock h).energy
  let G := graphInverse E 1
  let f (i : ℕ) := weightAmp (fun k => Real.sqrt (w k)) (q.e i)
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨_, _, hReal⟩ := ordinary_linear_energy_graph S hh 0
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
  let T (i : ℕ) : Op H := (1/2 : ℂ) • (B i - Complex.I • A i)
  let tests : Set H.E := {v | ∃ z : Label, BoundedLabel h z ∧ G v = S.expVec (amplitude h z)}
  let V := Submodule.span ℂ tests
  have hInv (v y : H.E) : Graph (E.power 1) v y ↔ v = G y := by
    simpa only [Nat.cast_one] using graphInverse_iff hE 1 v y
  have hGNorm (v : H.E) : ‖G v‖ ≤ ‖v‖ :=
    powerExpansive hE zero_le_one ((hInv _ _).mpr rfl)
  choose W₀ hW₀ hWNorm using fun v => weightedCount_graph_domination S hw hC hWeight
    (graph_operator_of_shift ((hInv (G v) v).mpr rfl))
  let Wₗ : H.E →ₗ[ℂ] H.E :=
    { toFun := W₀
      map_add' := by
        intro x y
        exact graphUnique (by simpa only [map_add] using hW₀ (x+y))
          (graphMem.mpr (_root_.Submodule.add_mem _ (graphMem.mp (hW₀ x)) (graphMem.mp (hW₀ y))))
      map_smul' := by
        intro a x
        exact graphUnique (by simpa only [map_smul] using hW₀ (a • x))
          (graphMem.mpr (_root_.Submodule.smul_mem _ a (graphMem.mp (hW₀ x)))) }
  have hWBdd (v : H.E) : ‖Wₗ v‖ ≤ (2 * C) * ‖v‖ := by
    change ‖W₀ v‖ ≤ _
    apply (hWNorm v).trans
    calc
      _ ≤ C * (‖v‖ + ‖G v‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC
      _ ≤ C * (‖v‖ + ‖v‖) := by gcongr; exact hGNorm v
      _ = _ := by ring
  let W := Wₗ.mkContinuous (2 * C) hWBdd
  have hW (v : H.E) : Graph (Spectrum.operator ((weightedCountShell hw).spectral S)) (G v) (W v) := hW₀ v
  refine ⟨A, B, W, hA, hB, hW, ?_⟩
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
      HasSum (fun i => ⟪T i x, T i y⟫_ℂ) ⟪G x, W y⟫_ℂ := by
    obtain ⟨z, _, hGu⟩ := hx
    obtain ⟨z', _, hGv⟩ := hy
    let u := amplitude h z
    let v := amplitude h z'
    have hu : Amplitude u := amplitude_valid hh z
    have hv : Amplitude v := amplitude_valid hh z'
    have hT (i : ℕ) (r : H.E) {d : Amp} (hd : Amplitude d) (hG : G r = S.expVec d) :
        T i r = pairAmp (f i) d • S.expVec d := by
      apply ordinary_annihilation_on_coherent S (hModes i).1 hd (hX i) (hY i)
      · rw [← hG]; exact hA i r
      · rw [← hG]; exact hB i r
    have hOperator := hW y
    rw [hGv] at hOperator
    have hNonneg (k : Space3) := (hWeight k).1
    have hM := (hNonneg 0).trans (hBdd 0)
    have hMass (g : Amp) (hg : Amplitude g) :
        Amplitude (weightAmp (fun k => Real.sqrt (w k)) g) :=
      weightAmp_of_bound hg (by fun_prop) (Real.sqrt_nonneg M) fun k => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hBdd k)
    have hwv : Amplitude (weightAmp w v) :=
      weightAmp_of_bound hv hw hM fun k => by
        rw [abs_of_nonneg (hNonneg k)]; exact hBdd k
    have hPair := weightedCount_coherent_pair S hw hu hv hwv hOperator
    rw [hGu, hPair]
    refine ((weightedPriorBasis_pair_hasSum q hNonneg (hMass u hu) (hMass v hv)).mul_right _).congr_fun fun i => ?_
    rw [hT i x hu hGu, hT i y hv hGv, inner_smul_left, inner_smul_right, S.coherent_pair hu hv]
    ring
  have hLeft (y : H.E) (hy : y ∈ tests) :
      ∀ x ∈ V, HasSum (fun i => ⟪T i x, T i y⟫_ℂ) ⟪G x, W y⟫_ℂ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hTest x y hx hy
    | zero => simpa only [map_zero, inner_zero_left] using hasSum_zero
    | add x z _ _ hx hz => simpa only [map_add, inner_add_left] using hx.add hz
    | smul c x _ hx =>
      simpa only [map_smul, inner_smul_left] using hx.mul_left (conj c)
  have hBoth (x : H.E) (hx : x ∈ V) :
      ∀ y ∈ V, HasSum (fun i => ⟪T i x, T i y⟫_ℂ) ⟪G x, W y⟫_ℂ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hLeft y hy x hx
    | zero => simpa only [map_zero, inner_zero_right] using hasSum_zero
    | add y z _ _ hy hz => simpa only [map_add, inner_add_right] using hy.add hz
    | smul c y _ hy =>
      simpa only [map_smul, inner_smul_right] using hy.mul_left c
  have hDiag (v : H.E) (hv : v ∈ V) :
      HasSum (fun i => ‖T i v‖^2) (⟪G v, W v⟫_ℂ).re :=
    (Complex.hasSum_re (hBoth v hv v hv)).congr_fun fun _ => by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hContinuity : Continuous (fun v : H.E => (⟪G v, W v⟫_ℂ).re) :=
    Complex.continuous_re.comp (G.continuous.inner W.continuous)
  have hBound (v : H.E) : (⟪G v, W v⟫_ℂ).re ≤ (1 + 2 * C)^2 * ‖v‖^2 := by
    calc
      _ ≤ ‖⟪G v, W v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖G v‖ * ‖W v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * ((2*C) * ‖v‖) := mul_le_mul (hGNorm v) (hWBdd v) (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm, ← pow_two]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (2*C)]) (sq_nonneg _)
  exact hasSum_norm_sq_of_dense_rows T _ hContinuity (by positivity) hBound hd hDiag

end QG.Scalar.Integration
