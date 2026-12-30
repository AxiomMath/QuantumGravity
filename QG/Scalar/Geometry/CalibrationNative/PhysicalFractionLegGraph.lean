import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

/-! Exact transfer of a number weight through one full two-probe spatial analysis. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry.PhysicalFractionLegGraph
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Removal
open NativeCountPair NativeTranslatedPairFit
open QG.Scalar.Fields
open private number_transport number_nonnegative number_bounded_wave
  from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract

variable {H : Hilbert} {hbar : ℝ}

private theorem graph_wave (F : Fock H hbar) {g : ℝ → ℂ} (hg : Measurable g)
    (v w : H.E) :
    Graph (F.number.mult g) v w ↔
      ∀ n : ℕ, F.wave n w =ᵐ[volume] fun q => g n • F.wave n v q := by
  let S := NativeAntiWickOperator.sectors F
  exact (transportGraph (number_transport F) hg v w).symm.trans (S.number_graph hg v w)

private theorem spatialTranslation_graph (F : Fock H hbar) {g : ℝ → ℂ} (hg : Measurable g)
    {v w : H.E} (h : Graph (F.number.mult g) v w) (y : Space3) :
    let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar y
    Graph (F.number.mult g) (U v) (U w) := by
  dsimp only
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar y
  apply (graph_wave F hg _ _).mpr
  intro n
  have hV := S.charge_bounded (hbar := hbar) (charBB hbar (0,y)) n v
  have hW := S.charge_bounded (hbar := hbar) (charBB hbar (0,y)) n w
  change F.wave n (U v) =ᵐ[volume] _ at hV
  change F.wave n (U w) =ᵐ[volume] _ at hW
  filter_upwards [hV, hW, (graph_wave F hg v w).mp h n] with q hv hw hG
  change S.wave n w q = g n • S.wave n v q at hG
  rw [hw, hv, hG, smul_comm]

private theorem count_multiplier_mult (F : Fock H hbar) {g b : ℝ → ℂ}
    (hg : Measurable g) (hb : IsBoundedBorel b) {v w : H.E}
    (h : Graph (F.number.mult g) v w) :
    Graph (F.number.mult g) (F.number.bounded b v) (F.number.bounded b w) := by
  apply (graph_wave F hg _ _).mpr
  intro n
  filter_upwards [number_bounded_wave F hb n v, number_bounded_wave F hb n w,
    (graph_wave F hg v w).mp h n] with q hv hw hG
  rw [hw, hv, hG, smul_comm]

/-- The incoming count multiplier is evaluated two occupations lower.
The exact identity holds on almost every translated spatial fibre. -/
theorem translated_leg_mult (F : Fock H hbar) (T : Op H)
    {r₀ : ℝ} {ι : Type*} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) T r₀ probe A)
    {g : ℝ → ℂ} (hg : Measurable g) (i k : ι) {v w : H.E}
    (h : Graph (F.number.mult fun e => g (max (e - 2) 0)) (T v) (T w)) :
    let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar
    ∀ᵐ y : Space3 ∂volume, Graph (F.number.mult g) (U y (A i k v y)) (U y (A i k w y)) := by
  dsimp only
  let S := NativeAntiWickOperator.sectors F
  have hg₂ : Measurable (fun e : ℝ => g (max (e - 2) 0)) :=
    hg.comp ((measurable_id.sub measurable_const).max measurable_const)
  have hIn := (graph_wave F hg₂ (T v) (T w)).mp h
  filter_upwards [hA i k v, hA i k w] with y hV hW
  apply spatialTranslation_graph F hg _ y
  apply (graph_wave F hg _ _).mpr
  intro n
  have hInput : S.wave (2 + n) (T w) =ᵐ[volume] fun q => g n • S.wave (2 + n) (T v) q := by
    change F.wave (2 + n) (T w) =ᵐ[volume] fun q => g n • F.wave (2 + n) (T v) q
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_left, max_eq_left (Nat.cast_nonneg n)]
      using hIn (2 + n)
  have hRows := countContract_ae (d := 2) (n := n) (P := fun a z =>
    S.wave (2 + n) (T w) (join a z).1 (join a z).2 =
      (g n • S.wave (2 + n) (T v) (join a z).1) (join a z).2)
    (ae_join (d := 2) (n := n) hInput)
  filter_upwards [hV n, hW n, hRows] with q hv hw hR
  change S.wave n (A i k w y) q = g n • S.wave n (A i k v y) q
  rw [hw, hv]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hR p] with a ha
  simp only [Removal.raw, Pi.smul_apply, smul_eq_mul] at ha ⊢
  rw [ha]
  ring

/-- The translated weighted spatial column costs only the original unweighted
analysis norm. This holds for any installed bounded number multiplier on the
two incoming legs, in particular the sharp cap or the smooth occupation plateau. -/
theorem translated_leg_graph_price (F : Fock H hbar) {b : ℝ → ℂ} (hb : IsBoundedBorel b)
    {r₀ : ℝ} {ι : Type*} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.bounded b) r₀ probe A)
    {p G : ℝ} (hp : 0 ≤ p) (i k : ι) {v : H.E} (hv : F.number.graphBound p v G) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let B := transportSpatial U (spatialTranslation_cont S hbar)
    ∃ w : SpatialL2 H, ‖w‖ ≤ ‖A i k‖ * G ∧
      ∀ᵐ y : Space3 ∂volume, Graph (F.number.power p) (B (A i k v) y) (w y) := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let B := transportSpatial U (spatialTranslation_cont S hbar)
  obtain ⟨z, hz, hZ⟩ := hv
  let g := powerSymbol p
  let g₂ (e : ℝ) := g (max (e - 2) 0)
  have hg : Measurable g := powerMeas p
  have hg₂ : Measurable g₂ := hg.comp ((measurable_id.sub measurable_const).max measurable_const)
  have hLe : ∀ᵐ e ∂F.number.law v, ‖g₂ e‖ ≤ 1 * ‖g e‖ := by
    filter_upwards [positiveAE (number_nonnegative F) v] with e he
    have he' : max (e - 2) 0 ≤ e := max_le (by linarith) he
    have h₀ : 0 ≤ 1 + max (e - 2) 0 := by positivity
    have h₁ : 0 ≤ 1 + e := by linarith
    simp only [g₂, g, powerSymbol, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h₀ _), Real.norm_of_nonneg (Real.rpow_nonneg h₁ _)]
    exact Real.rpow_le_rpow h₀ (by linarith only [he']) hp
  obtain ⟨w, hw, hW⟩ := graphOfDomination hg₂ hg hz zero_le_one hLe
  refine ⟨B (A i k w), ?_, ?_⟩
  · rw [B.norm_map]
    exact ((A i k).le_opNorm w).trans (mul_le_mul_of_nonneg_left
      ((by simpa only [one_mul] using hW : ‖w‖ ≤ ‖z‖).trans hZ) (norm_nonneg _))
  have hw' := count_multiplier_mult F hg₂ hb hw
  filter_upwards [transportSpatial_ae U (spatialTranslation_cont S hbar) (A i k v),
    transportSpatial_ae U (spatialTranslation_cont S hbar) (A i k w),
    translated_leg_mult F _ hA hg i k hw'] with y hV hW hGraph
  change Graph (F.number.power p) (B (A i k v) y) (B (A i k w) y)
  rwa [hV, hW]

end QG.Scalar.Geometry.PhysicalFractionLegGraph
