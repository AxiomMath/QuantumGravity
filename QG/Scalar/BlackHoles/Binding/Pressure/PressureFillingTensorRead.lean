import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingLocalRank
import QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts

/-! The sharp ordered occupation read in the physical position chart. -/

noncomputable section

set_option maxHeartbeats 300000

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped Classical FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingTensorRead

open PressureFillingOccupationLocalization (PositionSector exterior exterior_ae_eq positionWave read read_coherent)
open PressureFillingOneParticle (physicalAmp physicalAmp_valid screened)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureFillingLocalRank (componentHilbert)
open PressureHardExterior (TensorModel tensorPower)
open PressureSymmetricCounts (orderedProduct orderedProduct_inner tensorPower_orderedProduct)
open QG.Scalar.Microscopic (visitSectors visitOccupationVector)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open private interior interior_measurable exterior_eq_sub oneInterior
  positionAmp positionAmp_pair orderedWave orderedWave_inner orderedWave_interior
  weightedWave word occupationScale wordSum physicalSource
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization

/-- Keep exactly the configurations whose every position lies in the chart ball. -/
def interiorRead (r : ℝ) (n : ℕ) : PositionSector n →L[ℂ] PositionSector n :=
  mask (interior_measurable r n)

/-- The sharp physical interior and exterior tests sum to the original position wave. -/
theorem interior_add_exterior (r : ℝ) (n : ℕ) (u : PositionSector n) :
    interiorRead r n u + exterior r n u = u := by
  rw [exterior_eq_sub]
  change interiorRead r n u + (u - interiorRead r n u) = u
  abel

/-- The two masked waves are orthogonal on the actual ordered spin and Lebesgue space. -/
theorem interior_inner_exterior (r : ℝ) (n : ℕ) (u v : PositionSector n) :
    ⟪interiorRead r n u, exterior r n v⟫_ℂ = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ _ : Shell n, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [mask_ae (interior_measurable r n) u,
        mask_ae (interior_measurable r n).compl v] with k hu hv
      change ⟪mask (interior_measurable r n) u k, mask (interior_measurable r n).compl v k⟫_ℂ = 0
      rw [hu, hv]
      by_cases hk : k ∈ interior r n <;> simp [hk]
    _ = 0 := integral_zero _ _

theorem interior_exterior_mass (r : ℝ) (n : ℕ) (u : PositionSector n) :
    ‖interiorRead r n u‖ ^ 2 + ‖exterior r n u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [pow_two]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (interiorRead r n u) (exterior r n u) (interior_inner_exterior r n u u),
    interior_add_exterior]

/-- The original Cartesian components, each with Lebesgue \(L^2\) norm. -/
abbrev positionHilbert : Hilbert := componentHilbert Component

/-- The one-particle position mask on all Cartesian spin slots. -/
def positionInterior (r : ℝ) : Op positionHilbert := oneInterior r

/-- Synthesize an ordered wave with the same component indices as the physical chart. -/
def productWave {n : ℕ} (v : Fin n → ComponentSpace Component) : PositionSector n :=
  orderedWave (positionAmp ∘ v) (fun j i => Lp.memLp (v j i))

theorem productWave_inner {n : ℕ} (v w : Fin n → ComponentSpace Component) :
    ⟪productWave v, productWave w⟫_ℂ = ∏ i, ⟪v i, w i⟫_ℂ := by
  rw [productWave, productWave, orderedWave_inner]
  exact Finset.prod_congr rfl fun i _ => positionAmp_pair (v i) (w i)

/-- On a product wave the configuration mask keeps precisely the product of the
individual reads, including the count-zero case. -/
theorem interior_productWave {n : ℕ} (r : ℝ) (v : Fin n → ComponentSpace Component) :
    interiorRead r n (productWave v) = productWave (positionInterior r ∘ v) :=
  orderedWave_interior r v

/-- Finite coherent superposition of the ordered products in the successive tensor splits. -/
def coherentTensor {J : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (s : Finset J) (w : J → ℂ) (v : J → Fin n → ComponentSpace Component) :
    (T.carrier n).E :=
  ∑ j ∈ s, w j • orderedProduct T n (v j) z

/-- Finite coherent superpositions use the full Gram matrix, retaining all cross terms. -/
theorem coherentTensor_inner {J : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (s : Finset J) (w : J → ℂ)
    (u v : J → Fin n → ComponentSpace Component) :
    ⟪∑ j ∈ s, w j • productWave (u j), ∑ j ∈ s, w j • productWave (v j)⟫_ℂ =
      ⟪coherentTensor T z s w u, coherentTensor T z s w v⟫_ℂ := by
  have hz' : ⟪z, z⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hz]; norm_num
  simp only [coherentTensor, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    productWave_inner, orderedProduct_inner, hz', mul_one]

theorem coherentTensor_norm {J : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (s : Finset J) (w : J → ℂ)
    (v : J → Fin n → ComponentSpace Component) :
    ‖∑ j ∈ s, w j • productWave (v j)‖ = ‖coherentTensor T z s w v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), coherentTensor_inner T z hz s w v v]

/-- An ordered tensor read acts on every leg of a coherent sum. -/
theorem tensorPower_coherentTensor {J : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (A : Op positionHilbert) (s : Finset J) (w : J → ℂ)
    (v : J → Fin n → ComponentSpace Component) :
    tensorPower T A n (coherentTensor T z s w v) = coherentTensor T z s w (fun j => A ∘ v j) := by
  simp only [coherentTensor, map_sum, map_smul, tensorPower_orderedProduct]

/-- The actual interior norm equals the norm of the successive one-leg reads. -/
theorem interior_coherent_norm {J : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (s : Finset J) (w : J → ℂ)
    (v : J → Fin n → ComponentSpace Component) :
    ‖interiorRead r n (∑ j ∈ s, w j • productWave (v j))‖ =
      ‖tensorPower T (positionInterior r) n (coherentTensor T z s w v)‖ := by
  simp only [map_sum, map_smul, interior_productWave, tensorPower_coherentTensor]
  exact coherentTensor_norm T z hz s w _

private def occupationWeights {ι κ : Type} {n : ℕ} (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (j : ι × Equiv.Perm (Fin n)) : ℂ :=
  w j.1 * occupationScale (occ j.1) n

private def occupationLegs {ι κ : Type} {n : ℕ} (occ : ι → κ →₀ ℕ)
    (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component)
    (j : ι × Equiv.Perm (Fin n)) (l : Fin n) : ComponentSpace Component :=
  u (word (occ j.1) (h j.1) j.2 l)

/-- Ordered tensor representation of the concrete normalized occupation wave. -/
def occupationTensor {ι κ : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (s : Finset ι) (w : ι → ℂ) (occ : ι → κ →₀ ℕ)
    (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component) :
    (T.carrier n).E :=
  coherentTensor T z (s ×ˢ Finset.univ) (occupationWeights w occ) (occupationLegs occ h u)

private theorem positionWave_products {ι κ : Type} {n : ℕ} (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component) :
    positionWave s w occ h u = ∑ j ∈ s ×ˢ Finset.univ, occupationWeights w occ j •
      productWave (occupationLegs occ h u j) := rfl

/-- The physical position wave has exactly the norm of its ordered tensor representative. -/
theorem positionWave_norm {ι κ : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component) :
    ‖positionWave s w occ h u‖ = ‖occupationTensor T z s w occ h u‖ := by
  rw [positionWave_products s w occ h u]
  exact coherentTensor_norm T z hz (s ×ˢ Finset.univ) (occupationWeights w occ) (occupationLegs occ h u)

/-- On the original normalized occupation chart, successive local reads compute
the exact interior norm. No assumption of orthogonality of the cut legs is needed. -/
theorem positionWave_interior_norm {ι κ : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component) :
    ‖interiorRead r n (positionWave s w occ h u)‖ =
      ‖tensorPower T (positionInterior r) n (occupationTensor T z s w occ h u)‖ := by
  rw [positionWave_products s w occ h u]
  exact interior_coherent_norm T z hz r (s ×ˢ Finset.univ) (occupationWeights w occ)
    (occupationLegs occ h u)

/-- The defect of the ordered tensor read is precisely the exterior mass of the
original position wave. -/
theorem positionWave_exterior_mass {ι κ : Type} {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component) :
    ‖occupationTensor T z s w occ h u‖ ^ 2 -
      ‖tensorPower T (positionInterior r) n (occupationTensor T z s w occ h u)‖ ^ 2 =
        ‖exterior r n (positionWave s w occ h u)‖ ^ 2 := by
  rw [← positionWave_norm T z hz s w occ h u, ← positionWave_interior_norm T z hz r s w occ h u]
  linarith only [interior_exterior_mass r n (positionWave s w occ h u)]

/-- The same interior identity applies directly to the physical Fock occupation column
at the specified chart length. -/
theorem read_coherent_interior_norm {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {ι κ : Type} [DecidableEq κ] {n : ℕ} (T : TensorModel positionHilbert)
    (z : (T.carrier 0).E) (hz : ‖z‖ = 1) (r : ℝ) (s : Finset ι) (w : ι → ℂ)
    (occ : ι → κ →₀ ℕ) (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → screened)
    (ho : ∀ j k, pairAmp (physicalAmp a (u j)) (physicalAmp a (u k)) = if j = k then 1 else 0) :
    ‖interiorRead r n (read x ha n (∑ j ∈ s, w j • visitOccupationVector (visitSectors x)
      (physicalSource a ∘ u) (fun i => physicalAmp_valid ha (u i)) ho (occ j)))‖ =
      ‖tensorPower T (positionInterior r) n (occupationTensor T z s w occ h (fun j => u j))‖ := by
  rw [read_coherent x ha s w occ h u ho]
  exact positionWave_interior_norm T z hz r s w occ h (fun j => u j)


open PressureFillingOneParticle (momentumAmp screen_scaled_iff)
open PressureFillingSemiclassical (Spatial radialGate realMultiplier realMultiplier_ae)
open private interior_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private oneInterior_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open PressureFillingWeylHilbert (FillingOperators componentOperator)
open PressureFillingWeylPhaseVolume (scalarTTProjection scalarTTProjection_fixes_screen)
open PressureFillingWeylTraceRemainder (fillingTT_gate)
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private Fourier_component_gate_read from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-- The gates must be one on the whole occupied scaled band. Membership of the
larger support alone permits attenuation from the transition collars. -/
theorem radialGate_one_of_margins {α β d s : ℝ} (hd : 0 < d)
    (hl : d ≤ s ^ 2 - α ^ 2) (hu : d ≤ β ^ 2 - s ^ 2) :
    radialGate α β d s = 1 := by
  have h₁ : 1 ≤ (s ^ 2 - α ^ 2) / d := (le_div_iff₀ hd).2 (by simpa using hl)
  have h₂ : 1 ≤ (β ^ 2 - s ^ 2) / d := (le_div_iff₀ hd).2 (by simpa using hu)
  rw [radialGate, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, one_mul]

/-- The realized wider scalar-plus-TT gate fixes a screened chart vector with
exact dilated Fourier support in its plateau. The scale here is the original
cycle-frequency representation, so the multiplier sees `(K / (2π))⁻¹ • p`. -/
theorem fillingGate_fixes_workingBand {b α β δ ε αGate βGate d K l u : ℝ}
    (hK : 0 < K) (hl : 0 < l)
    (W : FillingOperators b α β δ ε αGate βGate d K) (v : screened)
    (hSupport : ∀ᵐ p ∂volume,
      ‖(K / (2 * Real.pi))⁻¹ • p‖ ∉ Set.Icc l u → momentumAmp v p = 0)
    (hPlateau : ∀ s ∈ Set.Icc l u, radialGate αGate βGate d s = 1) :
    componentOperator W.gate (v : ComponentSpace Component) = v := by
  apply PiLp.ext
  intro i
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
  apply Lp.ext
  have hScreen : ∀ᵐ p ∂volume, Screen p (momentumAmp v p) := v.property
  filter_upwards [Fourier_component_gate_read W.gate_read (v : ComponentSpace Component) i,
    hSupport, hScreen] with p hRead hp hP
  let k : Space3 := (K / (2 * Real.pi))⁻¹ • p
  have hAvg : average K p 0 = k := by
    change (K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3)) =
      (K / (2 * Real.pi))⁻¹ • p
    rw [smul_zero, add_zero]
  change (𝓕 (componentOperator W.gate (v : ComponentSpace Component) i) : Spatial) p =
    momentumAmp v p i
  rw [hRead, hAvg]
  change (∑ j, fillingTT_gate αGate βGate d k i j * momentumAmp v p j) = momentumAmp v p i
  by_cases hBand : ‖k‖ ∈ Set.Icc l u
  · have hscale : (K / (2 * Real.pi))⁻¹ ≠ 0 := by positivity
    have hk : k ≠ 0 := fun hz => by
      have hpos := hl.trans_le hBand.1
      rw [hz, norm_zero] at hpos
      exact (lt_irrefl 0) hpos
    have hPP : Screen k (momentumAmp v p) := (screen_scaled_iff hscale p _).2 hP
    have hFix := congrFun (scalarTTProjection_fixes_screen hk hPP) i
    change (∑ j, scalarTTProjection k i j * momentumAmp v p j) = momentumAmp v p i at hFix
    simpa only [fillingTT_gate, hPlateau _ hBand, Complex.ofReal_one, one_smul] using hFix
  · rw [hp hBand]
    simp


/-- The smooth spatial read, applied to the full Cartesian component sum. -/
def smoothPositionRead {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1) :
    Op positionHilbert :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Component => Spatial)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (realMultiplier hm hb).comp (PiLp.proj 2 (fun _ : Component => Spatial) i))

/-- The sharp test is unchanged by the smooth read if the taper is one on the ball. -/
theorem interior_smoothPositionRead {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    {r : ℝ} (hOne : ∀ᵐ x ∂volume, ‖x‖ < r → m x = 1) (v : ComponentSpace Component) :
    positionInterior r (smoothPositionRead hm hb v) = positionInterior r v := by
  apply PiLp.ext
  intro i
  change oneInterior r (smoothPositionRead hm hb v) i = oneInterior r v i
  rw [oneInterior_apply, oneInterior_apply]
  change ((ContinuousLinearMap.id ℂ Spatial - PressureFillingSemiclassical.exteriorProjection r)
    (realMultiplier hm hb (v i))) = _
  apply Lp.ext
  filter_upwards [interior_ae r (realMultiplier hm hb (v i)), interior_ae r (v i),
    realMultiplier_ae hm hb (v i), hOne] with x hCut hRaw hMul hx
  rw [hCut, hRaw]
  by_cases h : ‖x‖ < r
  · have hMem : x ∈ {y : Space3 | ‖y‖ < r} := h
    rw [indicator_of_mem hMem, indicator_of_mem hMem, hMul, hx h, Complex.ofReal_one, one_mul]
  · have hMem : x ∉ {y : Space3 | ‖y‖ < r} := h
    rw [indicator_of_notMem hMem, indicator_of_notMem hMem]

/-- A legwise read agreeing with the sharp interior test on the occupied vectors
has success norm at least the sharp success norm on the whole coherent column. -/
theorem positionWave_read_defect_le {ι κ : Type} {n : ℕ}
    (T : TensorModel positionHilbert) (z : (T.carrier 0).E) (hz : ‖z‖ = 1)
    (r : ℝ) (s : Finset ι) (w : ι → ℂ) (occ : ι → κ →₀ ℕ)
    (h : ∀ j, (occ j).sum (fun _ m => m) = n) (u : κ → ComponentSpace Component)
    (A : Op positionHilbert)
    (hKeep : ∀ i, positionInterior r (A (u i)) = positionInterior r (u i)) :
    ‖occupationTensor T z s w occ h u‖ ^ 2 -
      ‖tensorPower T A n (occupationTensor T z s w occ h u)‖ ^ 2 ≤
      ‖exterior r n (positionWave s w occ h u)‖ ^ 2 := by
  have hA : tensorPower T A n (occupationTensor T z s w occ h u) =
      occupationTensor T z s w occ h (A ∘ u) := by
    exact tensorPower_coherentTensor T z A (s ×ˢ Finset.univ) (occupationWeights w occ)
      (occupationLegs occ h u)
  have hSharp : interiorRead r n (positionWave s w occ h (A ∘ u)) =
      interiorRead r n (positionWave s w occ h u) := by
    rw [positionWave_products s w occ h (A ∘ u), positionWave_products s w occ h u]
    simp only [map_sum, map_smul, interior_productWave]
    exact Finset.sum_congr rfl fun j _ => congrArg (occupationWeights w occ j • ·)
      (congrArg productWave (funext fun l => hKeep _))
  have hMass := interior_exterior_mass r n (positionWave s w occ h (A ∘ u))
  rw [hSharp] at hMass
  rw [hA, ← positionWave_norm T z hz s w occ h u, ← positionWave_norm T z hz s w occ h (A ∘ u)]
  have hOriginal := interior_exterior_mass r n (positionWave s w occ h u)
  linarith only [hOriginal, hMass, sq_nonneg ‖exterior r n (positionWave s w occ h (A ∘ u))‖]


/-- The realized gate followed by a smooth taper loses at most the position mass
of the original coherent occupation having at least one exterior leg. -/
theorem screened_positionWave_read_defect_le {ι κ : Type} {n : ℕ}
    {b α β δ ε αGate βGate d K l u : ℝ} (hK : 0 < K) (hl : 0 < l)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (T : TensorModel positionHilbert) (z : (T.carrier 0).E) (hz : ‖z‖ = 1)
    (r : ℝ) (s : Finset ι) (w : ι → ℂ) (occ : ι → κ →₀ ℕ)
    (h : ∀ j, (occ j).sum (fun _ m => m) = n) (v : κ → screened)
    (hSupport : ∀ i, ∀ᵐ p ∂volume,
      ‖(K / (2 * Real.pi))⁻¹ • p‖ ∉ Set.Icc l u → momentumAmp (v i) p = 0)
    (hPlateau : ∀ q ∈ Set.Icc l u, radialGate αGate βGate d q = 1)
    {m : Space3 → ℝ} (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1)
    (hOne : ∀ᵐ x ∂volume, ‖x‖ < r → m x = 1) :
    let wave := occupationTensor T z s w occ h (fun j => v j)
    let A := (smoothPositionRead hm hb).comp (componentOperator W.gate)
    ‖wave‖ ^ 2 - ‖tensorPower T A n wave‖ ^ 2 ≤
      ‖exterior r n (positionWave s w occ h (fun j => v j))‖ ^ 2 := by
  dsimp only
  apply positionWave_read_defect_le T z hz r s w occ h (fun j => v j)
    ((smoothPositionRead hm hb).comp (componentOperator W.gate))
  intro i
  rw [ContinuousLinearMap.comp_apply, fillingGate_fixes_workingBand hK hl W (v i) (hSupport i) hPlateau]
  exact interior_smoothPositionRead hm hb hOne (v i)

end QG.Scalar.Binding.PressureFillingTensorRead
