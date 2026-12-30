import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingTensorRead
import Mathlib.Analysis.Normed.Operator.Extend

/-! Closed working-band sectors for the simultaneous physical position read. -/

noncomputable section

set_option maxHeartbeats 350000

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open scoped Classical FourierTransform InnerProductSpace ComplexOrder

namespace QG.Scalar.Binding.PressureFillingClosedTensorRead

open PressureFillingOccupationLocalization (PositionSector exterior)
open PressureFillingTensorRead (positionHilbert productWave productWave_inner
  interiorRead interior_exterior_mass positionInterior coherentTensor coherentTensor_norm
  interior_coherent_norm tensorPower_coherentTensor)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureHardExterior (TensorModel tensorPower tensorPower_project tensorPower_finite_range
  tensorOperator tensorOperator_pair)
open PressureSymmetricCounts (orderedProduct orderedProduct_inner tensorPower_orderedProduct)

abbrev Band := Set (ComponentSpace Component)
abbrev BandWord (B : Band) (n : ℕ) := Fin n → B

private abbrev legs {B : Band} {n : ℕ} (v : BandWord B n) : Fin n → ComponentSpace Component :=
  fun i => v i

/-- The ordered position wave synthesized from finite products of working-band vectors. -/
def positionSynthesis (B : Band) (n : ℕ) : (BandWord B n →₀ ℂ) →ₗ[ℂ] PositionSector n :=
  Finsupp.linearCombination ℂ fun v => productWave (legs v)

/-- The tensor synthesis uses the same product coefficients and a unit vacuum
in the supplied successive tensor splits. -/
def tensorSynthesis (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) : (BandWord B n →₀ ℂ) →ₗ[ℂ] (T.carrier n).E :=
  Finsupp.linearCombination ℂ fun v => orderedProduct T n (legs v) z

theorem synthesis_norm (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (q : BandWord B n →₀ ℂ) :
    ‖tensorSynthesis B T n z q‖ = ‖positionSynthesis B n q‖ := by
  unfold tensorSynthesis positionSynthesis
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact (coherentTensor_norm T z hz q.support q legs).symm

/-- The closed span in the actual ordered position space, with all component
labels and the physical product Lebesgue measure. -/
def positionClosure (B : Band) (n : ℕ) : Submodule ℂ (PositionSector n) :=
  (LinearMap.range (positionSynthesis B n)).topologicalClosure

instance (B : Band) (n : ℕ) : CompleteSpace (positionClosure B n) :=
  (LinearMap.range (positionSynthesis B n)).isClosed_topologicalClosure.completeSpace_coe

/-- Finite product columns as a dense linear map into the supported position sector. -/
def denseSynthesis (B : Band) (n : ℕ) : (BandWord B n →₀ ℂ) →ₗ[ℂ] positionClosure B n :=
  (positionSynthesis B n).codRestrict _
    fun q => (LinearMap.range (positionSynthesis B n)).le_topologicalClosure
      (LinearMap.mem_range_self _ q)

theorem denseSynthesis_dense (B : Band) (n : ℕ) : DenseRange (denseSynthesis B n) := by
  intro w
  rw [closure_subtype]
  change (w : PositionSector n) ∈ closure (Subtype.val '' Set.range (denseSynthesis B n))
  rw [← Set.range_comp]
  exact w.property

/-- The product Gram matrix extends to the full closed position sector. -/
def positionIsometry (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) : positionClosure B n →ₗᵢ[ℂ] (T.carrier n).E :=
  (tensorSynthesis B T n z).extendOfIsometry (denseSynthesis_dense B n)
    (fun q => synthesis_norm B T n z hz q)

@[simp] theorem positionIsometry_synthesis (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (q : BandWord B n →₀ ℂ) :
    positionIsometry B T n z hz (denseSynthesis B n q) = tensorSynthesis B T n z q :=
  LinearMap.extendOfIsometry_eq _ (denseSynthesis_dense B n) (synthesis_norm B T n z hz) q

/-- The exact norm of the sharp position mask remains the norm of the
successive one-particle projections, on every vector of the closure. -/
theorem closed_interior_norm (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (v : positionClosure B n) :
    ‖interiorRead r n (v : PositionSector n)‖ =
      ‖tensorPower T (positionInterior r) n (positionIsometry B T n z hz v)‖ := by
  refine isClosed_property (denseSynthesis_dense B n) (p := fun (w : positionClosure B n) =>
    ‖interiorRead r n (w : PositionSector n)‖ =
      ‖tensorPower T (positionInterior r) n (positionIsometry B T n z hz w)‖) ?_ ?_ v
  · apply isClosed_eq <;> fun_prop
  · intro q
    rw [positionIsometry_synthesis]
    change ‖interiorRead r n (positionSynthesis B n q)‖ =
      ‖tensorPower T (positionInterior r) n (tensorSynthesis B T n z q)‖
    unfold positionSynthesis tensorSynthesis
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact interior_coherent_norm T z hz r q.support q legs

/-- The exterior is the exact squared norm defect of the sharp read on norm
limits of finite working-band columns. -/
theorem closed_exterior_mass (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (v : positionClosure B n) :
    ‖positionIsometry B T n z hz v‖ ^ 2 -
       ‖tensorPower T (positionInterior r) n (positionIsometry B T n z hz v)‖ ^ 2 =
      ‖exterior r n (v : PositionSector n)‖ ^ 2 := by
  rw [(positionIsometry B T n z hz).norm_map, ← closed_interior_norm B T n z hz r v]
  change ‖(v : PositionSector n)‖ ^ 2 - ‖interiorRead r n v‖ ^ 2 = ‖exterior r n v‖ ^ 2
  linarith only [interior_exterior_mass r n (v : PositionSector n)]

private theorem finite_read_defect {J : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (A : Op positionHilbert)
    (s : Finset J) (w : J → ℂ) (u : J → Fin n → ComponentSpace Component)
    (hKeep : ∀ i j, positionInterior r (A (u i j)) = positionInterior r (u i j)) :
    ‖coherentTensor T z s w u‖ ^ 2 - ‖tensorPower T A n (coherentTensor T z s w u)‖ ^ 2 ≤
      ‖exterior r n (∑ j ∈ s, w j • productWave (u j))‖ ^ 2 := by
  let f := ∑ j ∈ s, w j • productWave (u j)
  let g := ∑ j ∈ s, w j • productWave (A ∘ u j)
  have hSharp : interiorRead r n g = interiorRead r n f := by
    simp only [f, g, map_sum, map_smul, PressureFillingTensorRead.interior_productWave]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (w j • ·) (congrArg productWave (funext fun l => hKeep j l))
  have hFg := interior_exterior_mass r n g
  rw [hSharp] at hFg
  rw [tensorPower_coherentTensor T z A, ← coherentTensor_norm T z hz s w u,
    ← coherentTensor_norm T z hz s w (fun i => A ∘ u i)]
  change ‖f‖ ^ 2 - ‖g‖ ^ 2 ≤ ‖exterior r n f‖ ^ 2
  linarith only [interior_exterior_mass r n f, hFg, sq_nonneg ‖exterior r n g‖]

/-- Any read coinciding with the sharp interior on the working band loses
at most the mass of configurations with an exterior leg. -/
theorem closed_read_defect (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (A : Op positionHilbert)
    (hKeep : ∀ v ∈ B, positionInterior r (A v) = positionInterior r v)
    (v : positionClosure B n) :
    ‖positionIsometry B T n z hz v‖ ^ 2 -
        ‖tensorPower T A n (positionIsometry B T n z hz v)‖ ^ 2 ≤
      ‖exterior r n (v : PositionSector n)‖ ^ 2 := by
  refine isClosed_property (denseSynthesis_dense B n) (p := fun (w : positionClosure B n) =>
    ‖positionIsometry B T n z hz w‖ ^ 2 -
      ‖tensorPower T A n (positionIsometry B T n z hz w)‖ ^ 2 ≤
    ‖exterior r n (w : PositionSector n)‖ ^ 2) ?_ ?_ v
  · apply isClosed_le <;> fun_prop
  · intro q
    rw [positionIsometry_synthesis]
    change ‖tensorSynthesis B T n z q‖ ^ 2 -
        ‖tensorPower T A n (tensorSynthesis B T n z q)‖ ^ 2 ≤
      ‖exterior r n (positionSynthesis B n q)‖ ^ 2
    unfold positionSynthesis tensorSynthesis
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact finite_read_defect T z hz r A q.support q legs fun i j => hKeep (i j) (i j).property


open private orderedProduct_total from QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts
open PressureFillingLocalRank (tensorHalfThreshold_of_read halfThreshold_of_hilbertSchmidt)
open PressureFillingRetainedRange (retained)

private theorem tensorPower_gram (T : TensorModel positionHilbert) (n : ℕ)
    (A : Op positionHilbert) :
    tensorPower T (A.adjoint.comp A) n =
      (tensorPower T A n).adjoint.comp (tensorPower T A n) := by
  apply onTotal (orderedProduct_total T n)
  rintro ⟨g, w⟩
  apply eqByTotal (orderedProduct_total T n)
  rintro ⟨f, z⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    tensorPower_orderedProduct, orderedProduct_inner, Function.comp_apply]

private theorem projection_mass {H : Hilbert} {P : Op H} (hP : IsStarProjection P) (v : H.E) :
    ‖P v‖ ^ 2 = RCLike.re ⟪v, P v⟫_ℂ := by
  have h := P.adjoint_inner_right v (P v)
  rw [hP.isSelfAdjoint.adjoint_eq, ← mul_apply_eq_comp, hP.isIdempotentElem.eq] at h
  rw [h]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

/-- Half-threshold rejection above the whole-vector exterior norm, uniformly
at every fixed occupation count. -/
theorem closed_rejection_of_halfThreshold (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (A P : Op positionHilbert)
    (hP : IsStarProjection P)
    (hCut : ∀ v, ‖v - P v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2))
    (hKeep : ∀ v ∈ B, positionInterior r (A v) = positionInterior r v)
    (v : positionClosure B n) :
    let u := positionIsometry B T n z hz v
    ‖u - tensorPower T P n u‖ ^ 2 ≤ 2 * ‖exterior r n (v : PositionSector n)‖ ^ 2 := by
  let u := positionIsometry B T n z hz v
  let G := tensorPower T (A.adjoint.comp A) n
  let R := tensorPower T P n
  have hR : IsStarProjection R := tensorPower_project T hP n
  have hG : RCLike.re ⟪u, G u⟫_ℂ = ‖tensorPower T A n u‖ ^ 2 := by
    dsimp only [G]
    rw [tensorPower_gram T n A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr (tensorHalfThreshold_of_read T A P hP hCut n))
  have hIneq := hPos.re_inner_nonneg_right u
  change 0 ≤ RCLike.re ⟪u, (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • R u - G u⟫_ℂ at hIneq
  have hU := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hProj : ‖u - R u‖ ^ 2 = ‖u‖ ^ 2 - RCLike.re ⟪u, R u⟫_ℂ := by
    have h := projection_mass hR.one_sub u
    change ‖u - R u‖ ^ 2 = RCLike.re ⟪u, u - R u⟫_ℂ at h
    simpa only [inner_sub_right, map_sub, ← hU] using h
  simp only [inner_sub_right, inner_add_right, map_sub, map_add,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    RCLike.re_ofReal_mul, ← hU, hG] at hIneq
  change ‖u - R u‖ ^ 2 ≤ _
  rw [hProj]
  linarith only [hIneq, closed_read_defect B T n z hz r A hKeep v]

/-- A Hilbert-Schmidt local read yields one finite one-particle list valid
for the entire closed sector, with the exact exterior norm as the error source. -/
theorem finite_closed_halfThreshold (B : Band) (T : TensorModel positionHilbert) (n : ℕ)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (A : Op positionHilbert) (hA : ‖A‖ ≤ 1)
    (hKeep : ∀ v ∈ B, positionInterior r (A v) = positionInterior r v)
    {ι : Type} (basis : HilbertBasis ι ℂ positionHilbert.E) {V : ℝ}
    (hSum : Summable (fun i => ‖A (basis i)‖ ^ 2)) (hTrace : (∑' i, ‖A (basis i)‖ ^ 2) ≤ V) :
    ∃ (κ : Type) (e : HilbertBasis κ ℂ positionHilbert.E) (w : κ → ℝ) (keep : Finset κ),
      (∀ i, (A.adjoint.comp A) (e i) = (w i : ℂ) • e i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained e keep) : ℝ) ≤ 2 * V ∧
      (let R := tensorPower T (retained e keep).starProjection n
       FiniteDimensional ℂ R.toLinearMap.range ∧
       Module.finrank ℂ R.toLinearMap.range ≤ Module.finrank ℂ (retained e keep) ^ n ∧
       ∀ v : positionClosure B n,
         let u := positionIsometry B T n z hz v
         ‖u - R u‖ ^ 2 ≤ 2 * ‖exterior r n (v : PositionSector n)‖ ^ 2) := by
  obtain ⟨κ, e, w, keep, hEig, hThresh, hRank, hCut, _⟩ :=
    halfThreshold_of_hilbertSchmidt A hA basis hSum hTrace
  let U := retained e keep
  let : FiniteDimensional ℂ U.starProjection.toLinearMap.range := by
    rw [Submodule.range_starProjection]
    exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  obtain ⟨hFin, hBound⟩ := tensorPower_finite_range T U.starProjection n
  rw [Submodule.range_starProjection] at hBound
  exact ⟨κ, e, w, keep, hEig, hThresh, hRank, hFin, hBound,
    closed_rejection_of_halfThreshold B T n z hz r A U.starProjection
      isStarProjection_starProjection hCut hKeep⟩


open PressureFillingOneParticle (screened momentumAmp physicalAmp_valid)
open PressureFillingWeylHilbert (FillingOperators componentOperator)
open PressureFillingSemiclassical (radialGate)
open PressureFillingTensorRead (smoothPositionRead interior_smoothPositionRead fillingGate_fixes_workingBand)
open PressureFillingOccupationLocalization (chart read)
open private orderedWave physicalSource chart_word momentumSector
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open QG.Scalar.Microscopic (visitSectors)

/-- The working band in the physical chart includes the original scalar-plus-TT
screen and support in the dilated cycle-frequency annulus. -/
def workingBand (K l u : ℝ) : Band :=
  {v | v ∈ screened ∧ ∀ᵐ p ∂volume,
    ‖(K / (2 * Real.pi))⁻¹ • p‖ ∉ Set.Icc l u → momentumAmp v p = 0}

theorem workingBand_screened (K l u : ℝ) : ∀ v ∈ workingBand K l u, v ∈ screened :=
  fun _ hv => hv.1

/-- The literal gate and smooth position taper leave the exact interior test
unchanged on the selected closed working annulus. -/
theorem workingBand_read_interior {b α β δ ε αGate βGate d K l u : ℝ} (hK : 0 < K) (hl : 0 < l)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (hPlateau : ∀ q ∈ Set.Icc l u, radialGate αGate βGate d q = 1)
    {r : ℝ} {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hOne : ∀ᵐ x ∂volume, ‖x‖ < r → m x = 1) :
    ∀ v ∈ workingBand K l u,
      positionInterior r (((smoothPositionRead hm hb).comp (componentOperator W.gate)) v) =
        positionInterior r v := by
  intro v hv
  let w : screened := ⟨v, hv.1⟩
  change positionInterior r (smoothPositionRead hm hb (componentOperator W.gate (w : ComponentSpace Component))) =
    positionInterior r w
  rw [fillingGate_fixes_workingBand hK hl W w hv.2 hPlateau]
  exact interior_smoothPositionRead hm hb hOne v

/-- The exact angular gate and position read lose at most the exterior mass
on every closed working-band vector. -/
theorem screened_closed_read_defect {b α β δ ε αGate βGate d K l u : ℝ} (hK : 0 < K) (hl : 0 < l)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (hPlateau : ∀ q ∈ Set.Icc l u, radialGate αGate βGate d q = 1)
    (T : TensorModel positionHilbert) (n : ℕ) (z : (T.carrier 0).E) (hz : ‖z‖ = 1)
    {r : ℝ} {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hOne : ∀ᵐ x ∂volume, ‖x‖ < r → m x = 1)
    (v : positionClosure (workingBand K l u) n) :
    let w := positionIsometry (workingBand K l u) T n z hz v
    let A := (smoothPositionRead hm hb).comp (componentOperator W.gate)
    ‖w‖ ^ 2 - ‖tensorPower T A n w‖ ^ 2 ≤ ‖exterior r n (v : PositionSector n)‖ ^ 2 :=
  closed_read_defect (workingBand K l u) T n z hz r _
    (workingBand_read_interior hK hl W hPlateau hm hb hOne) v

private abbrev screenedLegs {B : Band} {n : ℕ} (hB : ∀ v ∈ B, v ∈ screened)
    (v : BandWord B n) : Fin n → screened := fun i => ⟨v i, hB (v i) (v i).property⟩

/-- A product momentum wave in the original angular physical convention,
with the same normalization used in the occupation chart. -/
def momentumProduct {B : Band} {n : ℕ} (hB : ∀ v ∈ B, v ∈ screened)
    {a : ℝ} (ha : 0 < a) (v : BandWord B n) : PositionSector n :=
  orderedWave (fun i => physicalSource a (screenedLegs hB v i))
    (fun i => (physicalAmp_valid ha (screenedLegs hB v i)).1)

private def momentumSynthesis {B : Band} (hB : ∀ v ∈ B, v ∈ screened)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : (BandWord B n →₀ ℂ) →ₗ[ℂ] PositionSector n :=
  Finsupp.linearCombination ℂ (momentumProduct hB ha)

theorem chart_momentumProduct {B : Band} (hB : ∀ v ∈ B, v ∈ screened)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (v : BandWord B n) :
    chart ha n (momentumProduct hB ha v) = productWave (legs v) :=
  chart_word ha (screenedLegs hB v)

/-- Closed momentum-sector membership is the predicate needed on the actual
ordered shell wave before the common position chart is applied. -/
def momentumClosure {B : Band} (hB : ∀ v ∈ B, v ∈ screened)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : Submodule ℂ (PositionSector n) :=
  (LinearMap.range (momentumSynthesis hB ha n)).topologicalClosure

theorem chart_mem_positionClosure {B : Band} (hB : ∀ v ∈ B, v ∈ screened)
    {a : ℝ} (ha : 0 < a) {n : ℕ} {v : PositionSector n}
    (hv : v ∈ momentumClosure hB ha n) :
    chart ha n v ∈ positionClosure B n := by
  apply closure_minimal (t := {w | chart ha n w ∈ positionClosure B n}) _
    ((LinearMap.range (positionSynthesis B n)).isClosed_topologicalClosure.preimage
      (chart ha n).continuous) hv
  rintro _ ⟨q, rfl⟩
  have hImage : chart ha n (momentumSynthesis hB ha n q) = positionSynthesis B n q := by
    simp only [momentumSynthesis, positionSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, chart_momentumProduct hB ha]
  change chart ha n (momentumSynthesis hB ha n q) ∈ positionClosure B n
  rw [hImage]
  exact (LinearMap.range (positionSynthesis B n)).le_topologicalClosure
    (LinearMap.mem_range_self _ q)

/-- The physical Fock predicate for a fixed degree. This tests the packed
actual momentum wave, and includes no assertion about other degrees. -/
def physicalMemMomentumClosure {c : Constants} (x : Realized c) {B : Band}
    (hB : ∀ v ∈ B, v ∈ screened) {a : ℝ} (ha : 0 < a) (n : ℕ) (v : x.H.E) : Prop :=
  momentumSector (visitSectors x) n v ∈ momentumClosure hB ha n

theorem read_mem_positionClosure {c : Constants} (x : Realized c) {B : Band}
    (hB : ∀ v ∈ B, v ∈ screened) {a : ℝ} (ha : 0 < a) (n : ℕ) (v : x.H.E)
    (hv : physicalMemMomentumClosure x hB ha n v) :
    read x ha n v ∈ positionClosure B n :=
  chart_mem_positionClosure hB ha hv

/-- The physical band predicate is a closed linear condition on the
original Fock carrier, so limits of certified inputs remain certified. -/
theorem isClosed_physicalMemMomentumClosure {c : Constants} (x : Realized c) {B : Band}
    (hB : ∀ v ∈ B, v ∈ screened) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsClosed {v : x.H.E | physicalMemMomentumClosure x hB ha n v} :=
  (LinearMap.range (momentumSynthesis hB ha n)).isClosed_topologicalClosure.preimage
    (momentumSector (visitSectors x) n).continuous

/-- A bounded operator transporting product momentum generators into the
target sector transports the entire closure. In particular, a sector filter
can be verified on product vectors before taking the shell limit. -/
theorem momentumClosure_map {B C : Band} (hB : ∀ v ∈ B, v ∈ screened)
    (hC : ∀ v ∈ C, v ∈ screened) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (F : PositionSector n →L[ℂ] PositionSector n)
    (hF : ∀ q : BandWord B n, F (momentumProduct hB ha q) ∈ momentumClosure hC hb n)
    {v : PositionSector n} (hv : v ∈ momentumClosure hB ha n) :
    F v ∈ momentumClosure hC hb n := by
  apply closure_minimal (t := {w | F w ∈ momentumClosure hC hb n}) _
    ((LinearMap.range (momentumSynthesis hC hb n)).isClosed_topologicalClosure.preimage F.continuous) hv
  rintro _ ⟨q, rfl⟩
  change F (momentumSynthesis hB ha n q) ∈ momentumClosure hC hb n
  simp only [momentumSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hF j)


open QG.Scalar.Microscopic (visitOccupationVector)
open private coherent_wave wordSum weightedWave word occupationScale
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private ambientWave ambientWave_rep ambient_eq sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private sectorRep from QG.Boson.Completion

/-- Finite coherent sums made from physical working-band modes satisfy the
same predicate as the limiting Fourier-filtered shell. -/
theorem physicalMemMomentumClosure_coherent {c : Constants} (x : Realized c) {B : Band}
    (hB : ∀ v ∈ B, v ∈ screened) {a : ℝ} (ha : 0 < a)
    {ι κ : Type} [DecidableEq κ] {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n)
    (u : κ → screened) (hu : ∀ i, (u i : ComponentSpace Component) ∈ B)
    (ho : ∀ j k, pairAmp (physicalSource a (u j)) (physicalSource a (u k)) = if j = k then 1 else 0) :
    physicalMemMomentumClosure x hB ha n (∑ j ∈ s, w j •
      visitOccupationVector (visitSectors x) (physicalSource a ∘ u)
        (fun i => physicalAmp_valid ha (u i)) ho (occ j)) := by
  let S := visitSectors x
  let e := physicalSource a ∘ u
  let he (i : κ) := physicalAmp_valid ha (u i)
  let v := ∑ j ∈ s, w j • visitOccupationVector S e he ho (occ j)
  have hw : momentumSector S n v = wordSum s w occ h e (fun i => (he i).1) :=
    ambient_eq ((ambientWave_rep (S.wave n v) (S.valid n v).1).trans
      (coherent_wave S s w occ h e he ho))
  change momentumSector S n v ∈ momentumClosure hB ha n
  rw [hw]
  unfold wordSum weightedWave
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  let f : BandWord B n := fun l =>
    ⟨u (word (occ j.1) (h j.1) j.2 l), hu (word (occ j.1) (h j.1) j.2 l)⟩
  have hh : momentumProduct hB ha f ∈ momentumClosure hB ha n := by
    apply (LinearMap.range (momentumSynthesis hB ha n)).le_topologicalClosure
    exact ⟨Finsupp.single f 1, by simp [momentumSynthesis]⟩
  exact hh

open PressureFillingSemiclassical (Spatial)
open PressureFillingOneParticle (physicalAmp)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open QG.Boson (screen_zero productSector)

private abbrev Fourier := Lp.fourierTransformₗᵢ Space3 ℂ

/-- The chart-frequency support set, before the half-density conversion to
canonical physical angular momentum. -/
def workingFrequency (K l u : ℝ) : Set Space3 :=
  {p | ‖(K / (2 * Real.pi))⁻¹ • p‖ ∈ Set.Icc l u}

theorem measurableSet_workingFrequency (K l u : ℝ) : MeasurableSet (workingFrequency K l u) :=
  measurableSet_Icc.preimage (continuous_const_smul _).norm.measurable

private def chartFrequencyCut {s : Set Space3} (hs : MeasurableSet s)
    (v : ComponentSpace Component) : ComponentSpace Component :=
  WithLp.toLp 2 fun i => Fourier.symm (mask hs (Fourier (v i)))

private theorem chartFrequencyCut_read {s : Set Space3} (hs : MeasurableSet s)
    (v : ComponentSpace Component) :
    momentumAmp (chartFrequencyCut hs v) =ᵐ[volume] s.indicator (momentumAmp v) := by
  filter_upwards [ae_all_iff.mpr fun i : Component => mask_ae hs (Fourier (v i))] with p hp
  have h (i : Component) : Fourier (chartFrequencyCut hs v i) = mask hs (Fourier (v i)) :=
    Fourier.apply_symm_apply _
  funext i
  change (Fourier (chartFrequencyCut hs v i) : Spatial) p = (s.indicator (momentumAmp v) p) i
  rw [h, hp i]
  by_cases hs : p ∈ s <;> simp [hs, momentumAmp]

private theorem chartFrequencyCut_mem_workingBand {K l u : ℝ} (v : screened) :
    chartFrequencyCut (measurableSet_workingFrequency K l u) (v : ComponentSpace Component) ∈
      workingBand K l u := by
  let s := workingFrequency K l u
  let hs := measurableSet_workingFrequency K l u
  have hScreen : ∀ᵐ p ∂volume, Screen p (momentumAmp v p) := v.property
  refine ⟨?_, ?_⟩
  · change ∀ᵐ p ∂volume, Screen p (momentumAmp (chartFrequencyCut hs v) p)
    filter_upwards [chartFrequencyCut_read hs v, hScreen] with p hp hP
    rw [hp]
    by_cases h : p ∈ s
    · rw [indicator_of_mem h]
      exact hP
    · rw [indicator_of_notMem h]
      exact screen_zero p
  · change ∀ᵐ p ∂volume, p ∉ s → momentumAmp (chartFrequencyCut hs v) p = 0
    filter_upwards [chartFrequencyCut_read hs v] with p hp h
    rw [hp, indicator_of_notMem h]

private def angularPreimage (a : ℝ) (s : Set Space3) : Set Space3 :=
  (fun k : Space3 => (a / (2 * Real.pi)) • k) ⁻¹' s

private theorem physicalAmp_cut {s : Set Space3} (hs : MeasurableSet s)
    {a : ℝ} (ha : 0 < a) (v : ComponentSpace Component) :
    physicalAmp a (chartFrequencyCut hs v) =ᵐ[volume]
      (angularPreimage a s).indicator (physicalAmp a v) := by
  have hL : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL).ae
    (chartFrequencyCut_read hs v)] with k hk
  by_cases h : k ∈ angularPreimage a s
  · rw [indicator_of_mem h]
    have h' : (a / (2 * Real.pi)) • k ∈ s := h
    funext i
    simp only [physicalAmp, dilate, congrFun (hk.trans (indicator_of_mem h' (momentumAmp v))) i]
  · rw [indicator_of_notMem h]
    have h' : (a / (2 * Real.pi)) • k ∉ s := h
    funext i
    simp only [physicalAmp, dilate, congrFun (hk.trans (indicator_of_notMem h' (momentumAmp v))) i,
      Pi.zero_apply, mul_zero]

private def everySlot (s : Set Space3) (n : ℕ) : Set (Shell n) := {k | ∀ i, k i ∈ s}

private theorem measurableSet_everySlot {s : Set Space3} (hs : MeasurableSet s) (n : ℕ) :
    MeasurableSet (everySlot s n) := by
  rw [show everySlot s n = ⋂ i : Fin n, (fun k : Shell n => k i) ⁻¹' s from by
    ext k
    simp [everySlot]]
  exact MeasurableSet.iInter fun _ => hs.preimage (measurable_pi_apply _)

private theorem orderedWave_rep {n : ℕ} (f : Fin n → Amp)
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume) :
    sectorRep (orderedWave f hf) =ᵐ[volume] productSector f := by
  unfold orderedWave
  exact ambientWave_rep _ _

private theorem orderedWave_mask {n : ℕ} {s : Set Space3} (hs : MeasurableSet s)
    {f g : Fin n → Amp}
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume)
    (hg : ∀ j i, MemLp (fun k => g j k i) 2 volume)
    (h : ∀ j, f j =ᵐ[volume] s.indicator (g j)) :
    mask (measurableSet_everySlot hs n) (orderedWave g hg) = orderedWave f hf := by
  let v := orderedWave g hg
  have hLeg (j : Fin n) : (fun k : Shell n => f j (k j)) =ᵐ[volume]
      fun k => s.indicator (g j) (k j) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae (h j)
  have hv : sectorRep v =ᵐ[volume] productSector g := orderedWave_rep g hg
  apply ambient_eq
  change sectorRep (mask (measurableSet_everySlot hs n) v) =ᵐ[volume] sectorRep (orderedWave f hf)
  filter_upwards [mask_ae (measurableSet_everySlot hs n) v, hv,
    orderedWave_rep f hf, ae_all_iff.mpr hLeg] with k hMask hV hF hJ
  rw [hF]
  funext σ
  have hMask' := congrArg (fun a : EuclideanSpace ℂ (Spins n) => a σ) hMask
  change (mask (measurableSet_everySlot hs n) v k) σ = _ at hMask'
  change (mask (measurableSet_everySlot hs n) v k) σ = _
  rw [hMask']
  by_cases hk : k ∈ everySlot s n
  · rw [indicator_of_mem hk]
    change sectorRep v k σ = _
    rw [hV]
    refine Finset.prod_congr rfl fun j _ => ?_
    symm
    rw [congrFun (hJ j) (σ j), indicator_of_mem (hk j)]
  · rw [indicator_of_notMem hk]
    change 0 = _
    simp only [everySlot, mem_ofPred_eq, not_forall] at hk
    obtain ⟨j, hj⟩ := hk
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [congrFun (hJ j) (σ j), indicator_of_notMem hj, Pi.zero_apply]

/-- The original ordered momentum mask checks each physical momentum against
the same annulus, with the correct chart-scale conversion. -/
def physicalBandFilter (a K l u : ℝ) (n : ℕ) : PositionSector n →L[ℂ] PositionSector n :=
  let hs : MeasurableSet (angularPreimage a (workingFrequency K l u)) :=
    (measurableSet_workingFrequency K l u).preimage (continuous_const_smul (a / (2 * Real.pi))).measurable
  mask (measurableSet_everySlot hs n)

/-- Exact formula for the physical angular annulus used by the filter. -/
theorem physicalBandFilter_is_angular {a K l u : ℝ} (hK : 0 < K) (n : ℕ) (v : PositionSector n) :
    physicalBandFilter a K l u n v =ᵐ[volume]
      {k : Shell n | ∀ j, ‖(a / K) • k j‖ ∈ Set.Icc l u}.indicator v := by
  have hScale (p : Space3) :
      (K / (2 * Real.pi))⁻¹ • ((a / (2 * Real.pi)) • p) = (a / K) • p := by
    rw [smul_smul]
    congr 1
    field_simp [hK.ne', Real.pi_ne_zero]
  have he : everySlot (angularPreimage a (workingFrequency K l u)) n =
      {k : Shell n | ∀ j, ‖(a / K) • k j‖ ∈ Set.Icc l u} := by
    ext k
    simp only [everySlot, angularPreimage, workingFrequency, mem_ofPred_eq, mem_preimage, hScale]
  let hs : MeasurableSet (angularPreimage a (workingFrequency K l u)) :=
    (measurableSet_workingFrequency K l u).preimage (continuous_const_smul (a / (2 * Real.pi))).measurable
  rw [← he]
  exact mask_ae (measurableSet_everySlot hs n) v

/-- The literal sharp frequency filter transports any screened momentum closure
into the closed working-band sector, without a finiteness hypothesis. -/
theorem physicalBandFilter_mem_momentumClosure {B : Band} (hB : ∀ v ∈ B, v ∈ screened)
    {a K l u : ℝ} (ha : 0 < a) {n : ℕ} {v : PositionSector n}
    (hv : v ∈ momentumClosure hB ha n) :
    physicalBandFilter a K l u n v ∈ momentumClosure (workingBand_screened K l u) ha n := by
  refine momentumClosure_map hB (workingBand_screened K l u) ha ha
    (physicalBandFilter a K l u n) ?_ hv
  intro v
  let hs := measurableSet_workingFrequency K l u
  let q : BandWord (workingBand K l u) n := fun i =>
    ⟨chartFrequencyCut hs (screenedLegs hB v i), chartFrequencyCut_mem_workingBand (screenedLegs hB v i)⟩
  have hEq : physicalBandFilter a K l u n (momentumProduct hB ha v) =
      momentumProduct (workingBand_screened K l u) ha q := by
    unfold physicalBandFilter momentumProduct
    exact orderedWave_mask
      (s := angularPreimage a (workingFrequency K l u))
      (hs.preimage (continuous_const_smul (a / (2 * Real.pi))).measurable) _ _
      (fun j => physicalAmp_cut hs ha (screenedLegs hB v j))
  rw [hEq]
  apply (LinearMap.range (momentumSynthesis (workingBand_screened K l u) ha n)).le_topologicalClosure
  exact ⟨Finsupp.single q 1, by simp [momentumSynthesis]⟩


/-- Exact per-leg support of an already-screened physical wave certifies
the band-conditioned closure. The normalization in the support test is (a/K). -/
theorem momentumClosure_of_angularSupport {B : Band} (hB : ∀ v ∈ B, v ∈ screened)
    {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) {n : ℕ} {v : PositionSector n}
    (hv : v ∈ momentumClosure hB ha n)
    (hSupport : ∀ᵐ k ∂volume, v k ≠ 0 → ∀ j, ‖(a / K) • k j‖ ∈ Set.Icc l u) :
    v ∈ momentumClosure (workingBand_screened K l u) ha n := by
  have hFix : physicalBandFilter a K l u n v = v := by
    apply Lp.ext
    filter_upwards [physicalBandFilter_is_angular hK n v, hSupport] with k hMask hk
    rw [hMask]
    by_cases hz : v k = 0
    · simp [hz]
    · have hMem : k ∈ {k : Shell n | ∀ j, ‖(a / K) • k j‖ ∈ Set.Icc l u} := hk hz
      exact indicator_of_mem hMem _
  exact hFix ▸ physicalBandFilter_mem_momentumClosure hB ha hv


open QG.Boson (dilate_valid dilate_inverse exponential_factor)

/-- Every admissible amplitude is the physical Fourier synthesis of a
screened spatial vector at any specified positive chart length. -/
theorem physicalAmp_surjective_ae {a : ℝ} (ha : 0 < a) {f : Amp} (hf : Amplitude f) :
    ∃ u : screened, physicalAmp a u =ᵐ[volume] f := by
  let L := a / (2 * Real.pi)
  have hL : 0 < L := by dsimp [L]; positivity
  let g := dilate L⁻¹ f
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL) hf
  let U : ComponentSpace Component :=
    WithLp.toLp 2 fun j => Fourier.symm ((hg.1 j).toLp (fun p => g p j))
  have hF (j : Component) : Fourier (U j) = (hg.1 j).toLp (fun p => g p j) :=
    Fourier.apply_symm_apply _
  have hAmp : momentumAmp U =ᵐ[volume] g := by
    filter_upwards [ae_all_iff.mpr fun j => (hg.1 j).coeFn_toLp] with p hp
    funext j
    change (Fourier (U j) : Spatial) p = g p j
    rw [hF]
    exact hp j
  have hScreen : U ∈ screened := by
    change ∀ᵐ p ∂volume, Screen p (momentumAmp U p)
    filter_upwards [hAmp, hg.2] with p hp hg
    rwa [hp]
  refine ⟨⟨U, hScreen⟩, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hAmp]
    with p hp
  have he : physicalAmp a U p = dilate L g p := by
    funext j
    change ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * momentumAmp U (L • p) j =
      ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * g (L • p) j
    rw [hp]
  exact he.trans (congrFun (dilate_inverse hL f) p)

private abbrev allScreened : Band := (screened : Set (ComponentSpace Component))

/-- The actual fixed-count Fock wave belongs to the closure generated by
physical screened products. Exponential columns give the generators and
their span is dense in the original Fock Hilbert space. -/
theorem physicalMemMomentumClosure_allScreened {c : Constants} (x : Realized c)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (v : x.H.E) :
    physicalMemMomentumClosure (B := allScreened) x (fun _ h => h) ha n v := by
  let S := visitSectors x
  let hB : ∀ w ∈ allScreened, w ∈ screened := fun _ h => h
  let M := (momentumClosure hB ha n).comap (momentumSector S n).toLinearMap
  have hM : IsClosed (M : Set x.H.E) := isClosed_physicalMemMomentumClosure x hB ha n
  have hGen : S.expVec '' {f | Amplitude f} ⊆ (M : Set x.H.E) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu⟩ := physicalAmp_surjective_ae ha hf
    let q : BandWord allScreened n := fun _ => ⟨u, u.property⟩
    let weightN : ℂ := (Real.sqrt n.factorial : ℂ)⁻¹
    let g := momentumProduct hB ha q
    have hLeg (j : Fin n) : (fun k : Shell n => physicalAmp a u (k j)) =ᵐ[volume]
        fun k => f (k j) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae hu
    have hProd :
        sectorRep g =ᵐ[volume] productSector (fun _ : Fin n => physicalAmp a u) :=
      orderedWave_rep (fun _ => physicalAmp a u) (fun _ i => (physicalAmp_valid ha u).1 i)
    have hPacked : momentumSector S n (S.expVec f) = weightN • g := by
      apply ambient_eq
      have hRep : sectorRep (momentumSector S n (S.expVec f)) =ᵐ[volume] S.wave n (S.expVec f) :=
        ambientWave_rep (S.wave n (S.expVec f)) (S.valid n (S.expVec f)).1
      filter_upwards [hRep.trans (S.exponential hf n), sectorRep_smul weightN g, hProd,
        ae_all_iff.mpr hLeg] with k h1 h2 h3 h4
      rw [h1, exponential_factor, h2]
      change weightN • productSector (fun _ : Fin n => f) k = weightN • sectorRep g k
      rw [h3]
      apply congrArg (weightN • ·)
      funext j
      exact Finset.prod_congr rfl fun i _ => (congrFun (h4 i) (j i)).symm
    change momentumSector S n (S.expVec f) ∈ momentumClosure hB ha n
    rw [hPacked]
    apply Submodule.smul_mem
    apply (LinearMap.range (momentumSynthesis hB ha n)).le_topologicalClosure
    exact ⟨Finsupp.single q 1, by simp [g, momentumSynthesis]⟩
  have hDense : Dense (M : Set x.H.E) :=
    S.expVec_total.mono (Submodule.span_le.mpr hGen)
  change v ∈ (M : Set x.H.E)
  rw [← hM.closure_eq, hDense.closure_eq]
  exact mem_univ _

/-- Exact annular support of the original Fock wave, at the chart scale
chosen after all filters and dilations, supplies the closed working-band
condition. No assumption that the final state is a finite sum is needed. -/
theorem physicalMemMomentumClosure_workingBand {c : Constants} (x : Realized c)
    {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) (n : ℕ) (v : x.H.E)
    (hSupport : ∀ᵐ k : Shell n ∂volume,
      ∀ σ : Spins n, x.F.wave n v k σ ≠ 0 → ∀ j, ‖(a / K) • k j‖ ∈ Set.Icc l u) :
    physicalMemMomentumClosure x (workingBand_screened K l u) ha n v := by
  apply momentumClosure_of_angularSupport (B := allScreened) (fun _ h => h) ha hK
    (physicalMemMomentumClosure_allScreened x ha n v)
  have hRep : sectorRep (momentumSector (visitSectors x) n v) =ᵐ[volume] x.F.wave n v :=
    ambientWave_rep (x.F.wave n v) (x.F.valid n v).1
  filter_upwards [hRep, hSupport] with k hR hS hNZ
  have hNZ' : sectorRep (momentumSector (visitSectors x) n v) k ≠ 0 :=
    fun h => hNZ (WithLp.ofLp_injective 2 h)
  obtain ⟨σ, hσ⟩ : ∃ σ, sectorRep (momentumSector (visitSectors x) n v) k σ ≠ 0 := by
    by_contra! h
    exact hNZ' (funext h)
  rw [hR] at hσ
  exact hS σ hσ


/-- Direct interface from an exactly annular physical shell to the closed
position sector on which the half-threshold theorem acts. -/
theorem read_mem_workingBand {c : Constants} (x : Realized c)
    {a K l u : ℝ} (ha : 0 < a) (hK : 0 < K) (n : ℕ) (v : x.H.E)
    (hSupport : ∀ᵐ k : Shell n ∂volume,
      ∀ σ : Spins n, x.F.wave n v k σ ≠ 0 → ∀ j, ‖(a / K) • k j‖ ∈ Set.Icc l u) :
    read x ha n v ∈ positionClosure (workingBand K l u) n :=
  read_mem_positionClosure x (workingBand_screened K l u) ha n v
    (physicalMemMomentumClosure_workingBand x ha hK n v hSupport)

end QG.Scalar.Binding.PressureFillingClosedTensorRead
