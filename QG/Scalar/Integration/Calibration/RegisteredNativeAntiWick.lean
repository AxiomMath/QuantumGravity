import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickBias
import QG.Scalar.Geometry.CalibrationNative.NativeFractionCutoffJets
import QG.Scalar.Integration.Calibration.RegisteredNativeCountTaper

/-! Compact anti-Wick middles on the registered native count windows. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Witness QG.Approximation
open QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open NativeAntiWickCoherent (MeshSpace label)
open NativeAntiWickOperator (operator)
open NativeGaussianComparison (average)
open NativeGaussianMoments (gaussian)
open NativeCountCutoff (native_read_uncut_le_active)
open NativeCountRates (count_exp_dominates scaled_count_margin)

private theorem nativeRadius_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem nativeLength_pos (c : Constants) (j : ℕ) : 0 < length c (r j) :=
  mul_pos (nativeRadius_pos j) (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))

/-- Unit normalization of the coherent contract on the same sectors. Its
ordinary displacement, vacuum, and number resolution are the original ones. -/
def registeredAntiWickFock {H : Hilbert} {h : ℝ} (F : Fock H h) : Fock H 1 :=
  let S : Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  { S.fock 1 with
    expVec := F.expVec
    exponential := F.exponential
    total := F.total
    D := F.D
    ordinary := F.ordinary
    number := F.number
    count := F.count
    boost := F.boost
    helicity := F.helicity
    scaling := F.scaling
    scalingLaw := F.scalingLaw }

/-- Dilate the mesh to physical frequencies by the same unitary
dilation used in the native coherent column. -/
def registeredAntiWickModes (c : Constants) (j : ℕ) (P : DS.Modes) : DS.Modes :=
  ⟨P.d, fun i => dilate (length c (r j)) (P.b i),
    fun i => dilate_valid (nativeLength_pos c j) (P.valid i),
    fun i k => (dilate_pair (nativeLength_pos c j) _ _).trans (P.ortho i k)⟩

private def nativeAntiWickScale (P : DS.Modes) (j : ℕ) : MeshSpace P ≃ₜ MeshSpace P :=
  Homeomorph.smulOfNeZero (r j)⁻¹ (inv_ne_zero (nativeRadius_pos j).ne')

/-- The middle uses the supplied compact symbol in its original normalized
mesh coordinates. The inverse radius rescales only the coherent labels. -/
def registeredNativeAntiWickMiddle {c : Constants} (x : Realized c) (j : ℕ) (P : DS.Modes)
    (b : MeshSpace P → ℝ) (hb : Continuous b) (hc : HasCompactSupport b) : Op x.H :=
  operator (registeredAntiWickFock x.F) (registeredAntiWickModes c j P)
    (b ∘ nativeAntiWickScale P j) (hb.comp (nativeAntiWickScale P j).continuous)
    (hc.comp_homeomorph (nativeAntiWickScale P j))

theorem registeredNativeAntiWickMiddle_entries {c : Constants} (x : Realized c) (j : ℕ)
    (P : DS.Modes) (b : MeshSpace P → ℝ) (hb : Continuous b) (hc : HasCompactSupport b) :
    DS.antiWick (registeredAntiWickFock x.F) (registeredAntiWickModes c j P)
      (fun w => b ((r j)⁻¹ • label (registeredAntiWickModes c j P) w))
      (registeredNativeAntiWickMiddle x j P b hb hc) := by
  unfold registeredNativeAntiWickMiddle
  apply NativeAntiWickOperator.exact_entries
  intro z
  rw [NativeAntiWickCoherent.label_vector]
  rfl

theorem registeredNativeAntiWickMiddle_norm {c : Constants} (x : Realized c) (j : ℕ)
    (P : DS.Modes) (b : MeshSpace P → ℝ) (hb : Continuous b) (hc : HasCompactSupport b)
    {C : ℝ} (hC : 0 ≤ C) (hSup : ∀ z, |b z| ≤ C) :
    ‖registeredNativeAntiWickMiddle x j P b hb hc‖ ≤ C :=
  NativeAntiWickOperator.operator_norm_le_sup _ _ _ _ hC (fun z => hSup (nativeAntiWickScale P j z))

private theorem registeredAntiWickModes_label {c : Constants} (j : ℕ) (P : DS.Modes) (z : Amp) :
    (r j)⁻¹ • label (registeredAntiWickModes c j P) (r j • dilate (length c (r j)) z) =
      label P z := by
  have hLabel : label (registeredAntiWickModes c j P) (r j • dilate (length c (r j)) z) =
      r j • label P z := by
    ext i
    change pairAmp (dilate (length c (r j)) (P.b i))
      (r j • dilate (length c (r j)) z) = (r j : ℂ) * pairAmp (P.b i) z
    rw [DifferenceProof.pairRealRight, dilate_pair (nativeLength_pos c j)]
  calc
    _ = (r j)⁻¹ • (r j • label P z) :=
      congrArg (fun q : MeshSpace P => (r j)⁻¹ • q) hLabel
    _ = _ := by rw [smul_smul, inv_mul_cancel₀ (nativeRadius_pos j).ne', one_smul]

/-- The exact coherent diagonal on the physical column is the Gaussian
average at the original native mesh coefficients with width one over the radius. -/
theorem registeredNativeAntiWickMiddle_diagonal {c : Constants} (x : Realized c) (j : ℕ)
    (P : DS.Modes) (b : MeshSpace P → ℝ) (hb : Continuous b) (hc : HasCompactSupport b)
    {z : Amp} (hz : Amplitude (r j • dilate (length c (r j)) z)) :
    (ev (nativeVector (x := x) j z) (registeredNativeAntiWickMiddle x j P b hb hc)).re =
      average (gaussian P) (r j)⁻¹ b (label P z) := by
  have hDiag := NativeAntiWickBias.antiWick_coherent_average (registeredAntiWickFock x.F)
    (registeredAntiWickModes c j P) (registeredNativeAntiWickMiddle_entries x j P b hb hc) hz
  rw [registeredAntiWickModes_label j P z] at hDiag
  exact hDiag

/-- The operator identification left by the two translated physical legs.
It uses the original Z, number resolution, and window on every tested stage. -/
def RegisteredNativeAntiWickSandwich {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    (d : Canonical.BH.HighClock x f J) (S : ∀ j, Stage d.s j) (b : ∀ j, MeshSpace (S j).modes → ℝ)
    (hb : ∀ j, Continuous (b j)) (hc : ∀ j, HasCompactSupport (b j)) : Prop :=
  ∀ j ≥ d.s.floor,
    let T := d.data.windows.counts.window x.F.number j ((r j) ^ 2)
    d.data.windows.Z j = T * registeredNativeAntiWickMiddle x j (S j).modes (b j) (hb j) (hc j) * T

/-- The common operator family is fixed before the dates and covers both
reference labels. The supremum cost of its original symbol is the only
operator cost in removing both count tapers. -/
theorem registeredNativeRead_antiWick_rapid {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    (d : Canonical.BH.HighClock x f J) (S : ∀ j, Stage d.s j) (b : ∀ j, MeshSpace (S j).modes → ℝ)
    (hb : ∀ j, Continuous (b j)) (hc : ∀ j, HasCompactSupport (b j))
    (hInstalled : RegisteredNativeAntiWickSandwich d S b hb hc)
    {C a : ℝ} (hC : 0 ≤ C)
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j →
      ∀ q, |b j q| ≤ C * R ^ a)
    (dates : Bool → Set ℝ) (z : Bool → ℝ → ℝ → ℕ → Amp) (η : ℕ → ℝ)
    (hCount : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j →
      (r j) ^ (-1 / 3 : ℝ) ≤ η j ∧
      d.data.windows.counts.edge j ≤ (r j) ^ (1 / 3 : ℝ) ∧
      ∀ i t, t ∈ dates i →
        Amplitude (r j • dilate (length c (r j)) (z i t R j)) ∧
        rawMean x.F.number (nativeVector (x := x) j (z i t R j)) ≤
          (r j) ^ 2 * (d.data.windows.counts.edge j - η j)) :
    ∀ p : ℝ, ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ∀ i t, t ∈ dates i →
      |nativeRead d j true (z i t R j) -
        average (gaussian (S j).modes) (r j)⁻¹ (b j) (label (S j).modes (z i t R j))| ≤ R ^ (-p) := by
  intro p
  filter_upwards [hPrice, hCount, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * C),
    count_exp_dominates (a + 1) p] with R hPriceR hCountR hR hSize hRapid j hFloor hActive i t ht
  obtain ⟨hη, hEdge, hzAll⟩ := hCountR j hFloor hActive
  obtain ⟨hz, hMean⟩ := hzAll i t ht
  have hηPos := (Real.rpow_pos_of_pos (nativeRadius_pos j) (-1 / 3 : ℝ)).trans_le hη
  have hMargin := scaled_count_margin (nativeRadius_pos j) hEdge hη
  let M := registeredNativeAntiWickMiddle x j (S j).modes (b j) (hb j) (hc j)
  have hM : ‖M‖ ≤ C * R ^ a :=
    registeredNativeAntiWickMiddle_norm x j (S j).modes (b j) (hb j) (hc j)
      (mul_nonneg hC (Real.rpow_nonneg hR.le _)) (hPriceR j hFloor hActive)
  have hMiddle : 2 * ‖M‖ ≤ R ^ (a + 1) := by
    rw [Real.rpow_add hR, Real.rpow_one]
    calc
      _ ≤ 2 * (C * R ^ a) := mul_le_mul_of_nonneg_left hM (by norm_num)
      _ = R ^ a * (2 * C) := by ring
      _ ≤ R ^ a * R := mul_le_mul_of_nonneg_left hSize (Real.rpow_nonneg hR.le _)
  rw [← registeredNativeAntiWickMiddle_diagonal x j (S j).modes (b j) (hb j) (hc j) hz]
  exact (native_read_uncut_le_active d j hActive hηPos hz hMean hMargin
    (hInstalled j hFloor)).trans ((mul_le_mul_of_nonneg_right hMiddle (Real.exp_nonneg _)).trans hRapid)


/-- The derivative leakage bound, applied to the same compact symbol, original count
sandwich, and original finite annular perturbation plane. -/
theorem registeredNativeRead_antiWick_jets_rapid {c : Constants} {x : Realized c} {f : Factors x}
    {J : ℝ} (d : Canonical.BH.HighClock x f J) (S : ∀ j, Stage d.s j) (b : ∀ j, MeshSpace (S j).modes → ℝ)
    (hb : ∀ j, Continuous (b j)) (hc : ∀ j, HasCompactSupport (b j))
    (hInstalled : RegisteredNativeAntiWickSandwich d S b hb hc)
    {C a : ℝ} (hC : 0 ≤ C)
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ∀ q, |b j q| ≤ C * R ^ a)
    {n : ℕ} (v : Fin n → Amp) (hv : ∀ i, Annular (v i)) (centres : ℝ → Set Amp)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧
        d.data.windows.counts.edge j ≤ r j * η^2)
    (k : ℕ) (p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      let z := NativeFractionFit.nativePlane R j y v
      let g := fun q => average (gaussian (S j).modes) (r j)⁻¹ (b j) (label (S j).modes (z q))
      ‖iteratedFDeriv ℝ k (fun q => nativeRead d j true (z q) - g q) 0‖ ≤ R ^ (-p) := by
  let M (j : ℕ) := registeredNativeAntiWickMiddle x j (S j).modes (b j) (hb j) (hc j)
  have hM : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ‖M j‖ ≤ C * R ^ a := by
    filter_upwards [hPrice, eventually_gt_atTop (0 : ℝ)] with R hP hR j hj ha
    exact registeredNativeAntiWickMiddle_norm x j (S j).modes (b j) (hb j) (hc j)
      (mul_nonneg hC (Real.rpow_nonneg hR.le _)) (hP j hj ha)
  have hJets := NativeStageLeakage.native_count_sandwich_jets_rapid d v hv centres M
    hInstalled hC a hM hCentres k p
  filter_upwards [hJets, hCentres, eventually_gt_atTop (0 : ℝ)] with R hJ hY hR y hy j hj ha
  intro z g
  have hEq (q : Fin n → ℝ) : (ev (nativeVector (x := x) j (z q)) (M j)).re = g q := by
    apply registeredNativeAntiWickMiddle_diagonal
    rw [DifferenceProof.real_smul_amp]
    exact amplitude_smul _ (dilate_valid (nativeLength_pos c j)
      (NativePlaneLocality.nativePlane_amplitude hR j (hY y hy j hj ha).1 (fun i => (hv i).1) q))
  simpa only [← hEq] using hJ y hy j hj ha

/-- Use the same installed middle and the same fitted fraction on both
selected references. The physical translated bias is supplied on the
actual reference columns and enters with coefficient one. -/
theorem registeredPair_nativeRead_fraction_of_antiWick {c : Constants} {P : WeightedAxes}
    {m : ℕ → ℕ} {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {o : OperatingData completedHilbert} {J : ℝ}
    {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (S : ∀ j, Stage B.clock.s j) (b : ∀ j, MeshSpace (S j).modes → ℝ)
    (hb : ∀ j, Continuous (b j)) (hc : ∀ j, HasCompactSupport (b j))
    (hInstalled : RegisteredNativeAntiWickSandwich B.clock S b hb hc)
    {C a : ℝ} (hC : 0 ≤ C)
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j →
      ∀ q, |b j q| ≤ C * R ^ a)
    (dates : Bool → Set ℝ) (η : ℕ → ℝ)
    (hCount : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j →
      (r j) ^ (-1 / 3 : ℝ) ≤ η j ∧
      B.clock.data.windows.counts.edge j ≤ (r j) ^ (1 / 3 : ℝ) ∧
      ∀ i t, t ∈ dates i →
        let z := native R j ((B.pair.ref i).evolution.y t)
        rawMean (finalCut F p o).F.number (nativeVector (x := finalCut F p o) j z) ≤
          (r j) ^ 2 * (B.clock.data.windows.counts.edge j - η j))
    (bias : ℝ → ℕ → ℝ)
    (hBias : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j →
      ∀ i t, t ∈ dates i →
        let z := native R j ((B.pair.ref i).evolution.y t)
        |average (gaussian (S j).modes) (r j)⁻¹ (b j) (label (S j).modes z) -
          B.Y.path.symbols.fraction j z| ≤ bias R j)
    (q : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ dates i →
      let z := native R j ((B.pair.ref i).evolution.y t)
      |nativeRead B.clock j true z - B.Y.path.symbols.fraction j z| ≤ R ^ (-q) + bias R j := by
  let z (i : Bool) (t R : ℝ) (j : ℕ) := native R j ((B.pair.ref i).evolution.y t)
  have hAmp : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j →
      (r j) ^ (-1 / 3 : ℝ) ≤ η j ∧
      B.clock.data.windows.counts.edge j ≤ (r j) ^ (1 / 3 : ℝ) ∧
      ∀ i t, t ∈ dates i →
        Amplitude (r j • dilate (length c (r j)) (z i t R j)) ∧
        rawMean (finalCut F p o).F.number (nativeVector (x := finalCut F p o) j (z i t R j)) ≤
          (r j) ^ 2 * (B.clock.data.windows.counts.edge j - η j) := by
    filter_upwards [hCount, eventually_gt_atTop (0 : ℝ)] with R hCountR hR j hj ha
    obtain ⟨hη, hEdge, hMean⟩ := hCountR j hj ha
    refine ⟨hη, hEdge, fun i t ht => ⟨?_, hMean i t ht⟩⟩
    rw [DifferenceProof.real_smul_amp]
    exact amplitude_smul _ (dilate_valid (nativeLength_pos c j)
      (NativePlaneLocality.amplitude_native hR j (((B.pair.ref i).evolution.lift t).2.2.1)))
  have hRead := registeredNativeRead_antiWick_rapid B.clock S b hb hc hInstalled hC hPrice
    dates z η hAmp q
  filter_upwards [hRead, hBias] with R hReadR hBiasR j hj ha i t ht
  exact (abs_sub_le _ (average (gaussian (S j).modes) (r j)⁻¹ (b j) (label (S j).modes (z i t R j))) _).trans
    (add_le_add (hReadR j hj ha i t ht) (hBiasR j hj ha i t ht))

end QG.Scalar.Integration
