import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalValue
import QG.Scalar.Measurements.Area.Resolvent.AreaExteriorDualColumns
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift

/-! Transfer of the two ordinary resolvent trials by the joint label Gram. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open QG.Recognition QG.Scalar.Barriers.ApertureCoherentLift
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private areaWeyl_inverse areaOrdinaryWeyl_carried_mul areaOrdinaryWeyl_mul areaWeyl_zero
  from QG.Scalar.Measurements.Area.Resolvent.AreaWeylTrialColumns
open private ordinary_vacuum_exp from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockColumns
open private fockWeyl_eq from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private primalKernel primalKernel_integrable ordinaryWeightedPrimal ordinary_weyl_continuous
  ordinary_inverse_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
open private complement_weyl_continuous complement_amp_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private areaWeightedOrbit_integrable from QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

/-- The joint family includes the displacement and both signed ordinary orbits.
False selects the interior. True selects the negative-reflected exterior. -/
def orbitLabels (g : Amp) (f h : ℝ → Amp) : Option (Bool × ℝ) → Amp
  | none => g
  | some (false, r) => f r
  | some (true, r) => h r

/-- The scalar reference family on the original ordinary Fock carrier. -/
def scalarOrbitLabels (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) : Option (Bool × ℝ) → Amp :=
  orbitLabels (frameRep (u : AreaMonopoleOneBody B t))
    (fun r => frameRep (areaMonopoleFockRealOrbit B t u r : AreaMonopoleOneBody B t))
    (fun r => frameRep (areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u r)))

private theorem scalar_amplitude (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (i : Option (Bool × ℝ)) :
    Amplitude (scalarOrbitLabels B t u i) := by
  cases i with
  | none => exact areaMonopoleFockAmp_valid B t u
  | some j =>
    rcases j with ⟨b, r⟩
    cases b
    · exact areaMonopoleFockAmp_valid B t (areaMonopoleFockRealOrbit B t u r)
    · exact areaMonopoleFockAmp_valid B t
        (areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u r))

private theorem actual_weyl_continuous (U : Unitary x.H x.H) (f : ℝ → Amp)
    (hf : ∀ r, Amplitude (f r)) (hc : Continuous fun r => ampLp (f r)) (v : x.H.E) :
    Continuous fun r => areaOrdinaryWeyl (x := x) U (f r) v := by
  change Continuous (fun r => U (x.F.D (f r) (U.symm v)))
  apply U.continuous.comp
  simp_rw [fockWeyl_eq (hf _)]
  rw [continuous_iff_continuousAt]
  intro r
  exact (faceFockSectors x.F).displacement_tendsto hf (hf r) (hc.tendsto r) _

private theorem actual_inverse_continuous (U : Unitary x.H x.H) (f : ℝ → Amp)
    (hf : ∀ r, Amplitude (f r)) (hc : Continuous fun r => ampLp (f r)) (v : x.H.E) :
    Continuous fun r => (areaOrdinaryWeyl (x := x) U (f r)).symm v := by
  simp_rw [areaWeyl_inverse (areaOrdinaryWeyl (x := x) U)
    (fun hf hg => areaOrdinaryWeyl_carried_mul U hf hg) (hf _)]
  exact actual_weyl_continuous U _ (fun r => amplitude_neg (hf r))
    (by simpa only [ampLp_neg (hf _)] using (show Continuous (fun r => -ampLp (f r)) from hc.neg)) v

/-- The lower Weyl integral on an arbitrary ordinary interior orbit. -/
def ordinaryPrimalOrbitZ (U : Unitary x.H x.H) (g : Amp) (f : ℝ → Amp)
    (hf : ∀ r, Amplitude (f r)) (hc : Continuous fun r => ampLp (f r))
    (s τ : ℝ) (hτ : 0 < τ) : Op x.H :=
  (1/2 : ℂ) • unitaryOp (areaOrdinaryWeyl (x := x) U g) +
    areaWeightedOrbit (fun r => areaOrdinaryWeyl (x := x) U (f r))
      (fun v => (actual_weyl_continuous U f hf hc v).aestronglyMeasurable)
      (primalKernel s τ) (primalKernel_integrable s hτ)

/-- The upper Weyl integral on the signed exterior orbit. -/
def ordinaryDualOrbitTrial (U : Unitary x.H x.H) (h : ℝ → Amp)
    (hh : ∀ r, Amplitude (h r)) (hc : Continuous fun r => ampLp (h r))
    (s : ℝ) : Op x.H :=
  areaWeightedOrbit (fun r => areaOrdinaryWeyl (x := x) U (h r))
    (fun v => (actual_weyl_continuous U h hh hc v).aestronglyMeasurable)
    (areaScalarDualKernel s) (areaScalarDualKernel_integrable s)

private theorem integral_norm_eq_of_gram {ι : Type*} (a b : ι → x.H.E)
    (h : ∀ i j, ⟪a i, a j⟫_ℂ = ⟪b i, b j⟫_ℂ) (i₀ : ι) (i : ℝ → ι)
    (z : ℂ) (k : ℝ → ℂ)
    (ha : Integrable (fun r => k r • a (i r))) (_hb : Integrable (fun r => k r • b (i r))) :
    ‖z • a i₀ + ∫ r, k r • a (i r)‖ = ‖z • b i₀ + ∫ r, k r • b (i r)‖ := by
  have hG : Matrix.gram ℂ a = Matrix.gram ℂ b := by ext i j; exact h i j
  let L := closedSpan a
  let P := L.orthogonalProjectionOnto
  let T := (closedSpanIsometry hG).toContinuousLinearMap
  have hP (j : ι) : P (a j) = column a j := L.orthogonalProjectionOnto_mem_subspace_eq_self (column a j)
  have hT (j : ι) : T (column a j) = b j := closedSpanIsometry_column hG j
  let y := z • column a i₀ + ∫ r, k r • column a (i r)
  have hi : Integrable (fun r => k r • column a (i r)) := by
    simpa only [Function.comp_apply, map_smul, hP] using P.integrable_comp ha
  have hy : (y : x.H.E) = z • a i₀ + ∫ r, k r • a (i r) := by
    change L.subtypeL y = _
    rw [show y = _ from rfl, map_add, map_smul, ← L.subtypeL.integral_comp_comm hi]
    simp only [map_smul]
    rfl
  have hz : T y = z • b i₀ + ∫ r, k r • b (i r) := by
    rw [show y = _ from rfl, map_add, map_smul, ← T.integral_comp_comm hi]
    simp only [map_smul, hT]
  rw [← hy, ← hz]
  exact ((closedSpanIsometry hG).norm_map y).symm

private theorem displacement_gram
    {f f' g g' : Amp} (hf : Amplitude f) (hf' : Amplitude f')
    (hg : Amplitude g) (hg' : Amplitude g')
    (hff : pairAmp f f = pairAmp f' f') (hgg : pairAmp g g = pairAmp g' g')
    (hfg : pairAmp f g = pairAmp f' g') :
    ⟪x.F.D f x.F.o, x.F.D g x.F.o⟫_ℂ = ⟪x.F.D f' x.F.o, x.F.D g' x.F.o⟫_ℂ := by
  simp only [ordinary_vacuum_exp hf, ordinary_vacuum_exp hf', ordinary_vacuum_exp hg,
    ordinary_vacuum_exp hg', inner_smul_left, inner_smul_right,
    faceFock_exp_pair x.F hf hg, faceFock_exp_pair x.F hf' hg', hff, hgg, hfg]

private theorem carried_apply (U : Unitary x.H x.H) (f : Amp) (v : x.H.E) :
    areaOrdinaryWeyl (x := x) U f (U v) = U (x.F.D f v) := by
  simp [areaOrdinaryWeyl, conjugate_apply]

private theorem ordinary_columns_gram {ι : Type*}
    (U : Unitary x.H x.H) (a b : ι → Amp)
    (ha : ∀ i, Amplitude (a i)) (hb : ∀ i, Amplitude (b i))
    (hG : ∀ i j, ⟪ampLp (a i), ampLp (a j)⟫_ℂ = ⟪ampLp (b i), ampLp (b j)⟫_ℂ) :
    ∀ i j, ⟪areaOrdinaryWeyl (x := x) U (a i) (U x.F.o),
      areaOrdinaryWeyl (x := x) U (a j) (U x.F.o)⟫_ℂ =
      ⟪x.F.D (b i) x.F.o, x.F.D (b j) x.F.o⟫_ℂ := by
  intro i j
  have h (i j : ι) : pairAmp (a i) (a j) = pairAmp (b i) (b j) := by
    rw [← ampLp_inner (ha i) (ha j), ← ampLp_inner (hb i) (hb j)]
    exact hG i j
  rw [carried_apply, carried_apply, LinearIsometryEquiv.inner_map_map]
  exact displacement_gram (ha i) (hb i) (ha j) (hb j) (h i i) (h j j) (h i j)

private theorem inverse_columns_gram {ι : Type*}
    (U : Unitary x.H x.H) (a b : ι → Amp)
    (ha : ∀ i, Amplitude (a i)) (hb : ∀ i, Amplitude (b i))
    (hG : ∀ i j, ⟪ampLp (a i), ampLp (a j)⟫_ℂ = ⟪ampLp (b i), ampLp (b j)⟫_ℂ) :
    ∀ i j, ⟪(areaOrdinaryWeyl (x := x) U (a i)).symm (U x.F.o),
      (areaOrdinaryWeyl (x := x) U (a j)).symm (U x.F.o)⟫_ℂ =
      ⟪(x.F.D (b i)).symm x.F.o, (x.F.D (b j)).symm x.F.o⟫_ℂ := by
  simp_rw [areaWeyl_inverse (areaOrdinaryWeyl (x := x) U)
    (fun hf hg => areaOrdinaryWeyl_carried_mul U hf hg) (ha _),
    areaWeyl_inverse x.F.D (fun hf hg => areaOrdinaryWeyl_mul x.F hf hg) (hb _)]
  apply ordinary_columns_gram U _ _ (fun i => amplitude_neg (ha i)) (fun i => amplitude_neg (hb i))
  intro i j
  simpa only [ampLp_neg (ha _), ampLp_neg (hb _), inner_neg_neg] using hG i j

private theorem adjoint_product_columns_gram {ι : Type*}
    (U : Unitary x.H x.H) (a b : ι → Amp)
    (ha : ∀ i, Amplitude (a i)) (hb : ∀ i, Amplitude (b i))
    (hG : ∀ i j, ⟪ampLp (a i), ampLp (a j)⟫_ℂ = ⟪ampLp (b i), ampLp (b j)⟫_ℂ) (k : ι) :
    ∀ i j, ⟪(areaOrdinaryWeyl (x := x) U (a i)).symm
        (areaOrdinaryWeyl (x := x) U (a k) (U x.F.o)),
      (areaOrdinaryWeyl (x := x) U (a j)).symm
        (areaOrdinaryWeyl (x := x) U (a k) (U x.F.o))⟫_ℂ =
      ⟪(x.F.D (b i)).symm (x.F.D (b k) x.F.o),
        (x.F.D (b j)).symm (x.F.D (b k) x.F.o)⟫_ℂ := by
  have hPa (i : ι) : Amplitude (-a i + a k) := amplitude_add (amplitude_neg (ha i)) (ha k)
  have hPb (i : ι) : Amplitude (-b i + b k) := amplitude_add (amplitude_neg (hb i)) (hb k)
  have hPhase (i : ι) : ordinaryPhase (-a i) (a k) = ordinaryPhase (-b i) (b k) := by
    simp only [ordinaryPhase, ← ampLp_inner (amplitude_neg (ha i)) (ha k),
      ← ampLp_inner (amplitude_neg (hb i)) (hb k), ampLp_neg (ha i), ampLp_neg (hb i),
      inner_neg_left, hG]
  have hprod : ∀ i j, ⟪ampLp (-a i + a k), ampLp (-a j + a k)⟫_ℂ =
      ⟪ampLp (-b i + b k), ampLp (-b j + b k)⟫_ℂ := by
    intro i j
    simp only [ampLp_add (amplitude_neg (ha _)) (ha k), ampLp_add (amplitude_neg (hb _)) (hb k),
      ampLp_neg (ha _), ampLp_neg (hb _), inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, hG]
  intro i j
  simp_rw [areaWeyl_inverse (areaOrdinaryWeyl (x := x) U)
    (fun hf hg => areaOrdinaryWeyl_carried_mul U hf hg) (ha _),
    areaWeyl_inverse x.F.D (fun hf hg => areaOrdinaryWeyl_mul x.F hf hg) (hb _),
    areaOrdinaryWeyl_carried_mul U (amplitude_neg (ha _)) (ha k),
    areaOrdinaryWeyl_mul x.F (amplitude_neg (hb _)) (hb k)]
  simp only [inner_smul_left, inner_smul_right, hPhase,
    ordinary_columns_gram U _ _ hPa hPb hprod i j]

private theorem weighted_adjoint_with_half (U : Unitary x.H x.H)
    (V : ℝ → Unitary x.H x.H) (hV : ∀ v, AEStronglyMeasurable (fun r => V r v) volume)
    (k : ℝ → ℂ) (hk : Integrable k) (v : x.H.E)
    (hi : AEStronglyMeasurable (fun r => (V r).symm v) volume) :
    ((1/2 : ℂ) • unitaryOp U + areaWeightedOrbit V hV k hk).adjoint v =
      (1/2 : ℂ) • U.symm v + ∫ r, conj (k r) • (V r).symm v := by
  change star ((1/2 : ℂ) • unitaryOp U + areaWeightedOrbit V hV k hk) v = _
  simp only [star_add, star_smul, Complex.star_def, map_div₀, map_one, map_ofNat,
    ContinuousLinearMap.star_eq_adjoint, add_apply, smul_apply]
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm,
    areaWeightedOrbit_adjoint_apply V hV k hk v hi]
  rfl

private theorem normalized_primal_columns (D : Unitary x.H x.H) (Z : Op x.H)
    (o : x.H.E) (s : ℝ) :
    let X := Z * (unitaryOp D).adjoint
    let v := D o
    ‖v - X v‖ = ‖v - Z o‖ ∧ ‖X.adjoint o‖ = ‖Z.adjoint o‖ ∧
      areaColumnTrial s v v o X = ‖v‖^2 - ‖v - Z o‖^2 - s * ‖Z.adjoint o‖^2 := by
  intro X v
  have hX : X v = Z o := by
    change Z ((unitaryOp D).adjoint (D o)) = _
    rw [show (unitaryOp D).adjoint = unitaryOp D.symm from D.adjoint_eq_symm]
    exact congrArg Z (D.symm_apply_apply o)
  have hX' : ‖X.adjoint o‖ = ‖Z.adjoint o‖ := by
    change ‖star (Z * star (unitaryOp D)) o‖ = _
    rw [star_mul, star_star]
    exact D.norm_map _
  rw [hX, hX', areaColumnTrial, hX, hX', norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  exact ⟨rfl, rfl, by ring⟩

set_option maxHeartbeats 2000000 in
/-- Equal full complex Gram kernels on the displacement and the two ordinary
orbits preserve the primal value and both primal and dual column norms.
The exterior argument is the signed label used in the dual integral. -/
theorem ordinaryOrbit_trial_transfer (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (U : Unitary x.H x.H)
    (g : Amp) (f h : ℝ → Amp) (hg : Amplitude g)
    (hf : ∀ r, Amplitude (f r)) (hh : ∀ r, Amplitude (h r))
    (hc : Continuous fun r => ampLp (f r)) (hc' : Continuous fun r => ampLp (h r))
    (hGram : ∀ i j, ⟪ampLp (orbitLabels g f h i), ampLp (orbitLabels g f h j)⟫_ℂ =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u j)⟫_ℂ)
    (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let o := U x.F.o
    let d := areaOrdinaryWeyl (x := x) U g
    let v := d o
    let v₀ := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    let X := ordinaryPrimalOrbitZ U g f hf hc s τ hτ * (unitaryOp d).adjoint
    let X₀ := areaMonopoleFockPrimalTrial B t u s τ
    let Y := ordinaryDualOrbitTrial U h hh hc' s
    let Y₀ := areaMonopoleFockDualTrial B t u s
    ‖v - X v‖ = ‖v₀ - X₀ v₀‖ ∧ ‖X.adjoint o‖ = ‖X₀.adjoint x.F.o‖ ∧
    areaColumnTrial s v v o X = areaColumnTrial s v₀ v₀ x.F.o X₀ ∧
    ‖v - Y o‖ = ‖v₀ - Y₀ x.F.o‖ ∧ ‖Y.adjoint v‖ = ‖Y₀.adjoint v₀‖ := by
  intro o d v v₀ X X₀ Y Y₀
  let a := orbitLabels g f h
  let b := scalarOrbitLabels B t u
  let k := primalKernel s τ
  let l := areaScalarDualKernel s
  let A (i : Option (Bool × ℝ)) := areaOrdinaryWeyl (x := x) U (a i)
  let W (i : Option (Bool × ℝ)) := x.F.D (b i)
  let i (r : ℝ) : Option (Bool × ℝ) := some (false, r)
  let j (r : ℝ) : Option (Bool × ℝ) := some (true, r)
  let C (z : Option (Bool × ℝ)) := A z o
  let C₀ (z : Option (Bool × ℝ)) := W z x.F.o
  let D (z : Option (Bool × ℝ)) := (A z).symm o
  let D₀ (z : Option (Bool × ℝ)) := (W z).symm x.F.o
  let E (z : Option (Bool × ℝ)) := (A z).symm v
  let E₀ (z : Option (Bool × ℝ)) := (W z).symm v₀
  have ha (z : Option (Bool × ℝ)) : Amplitude (a z) := by
    cases z with
    | none => exact hg
    | some z =>
      rcases z with ⟨b,r⟩
      cases b
      · exact hf r
      · exact hh r
  have hb := scalar_amplitude B t u
  have hC := ordinary_columns_gram U a b ha hb hGram
  have hD := inverse_columns_gram U a b ha hb hGram
  have hE := adjoint_product_columns_gram U a b ha hb hGram none
  have hAk (w : x.H.E) : AEStronglyMeasurable (fun r => A (i r) w) volume :=
    (actual_weyl_continuous U f hf hc w).aestronglyMeasurable
  have hWk (w : x.H.E) : AEStronglyMeasurable (fun r => W (i r) w) volume :=
    (ordinary_weyl_continuous B t u w).aestronglyMeasurable
  have hAk' : AEStronglyMeasurable (fun r => (A (i r)).symm o) volume :=
    (actual_inverse_continuous U f hf hc o).aestronglyMeasurable
  have hWk' : AEStronglyMeasurable (fun r => (W (i r)).symm x.F.o) volume :=
    (ordinary_inverse_continuous B t u x.F.o).aestronglyMeasurable
  have hAl (w : x.H.E) : AEStronglyMeasurable (fun r => A (j r) w) volume :=
    (actual_weyl_continuous U h hh hc' w).aestronglyMeasurable
  have hWl (w : x.H.E) : AEStronglyMeasurable (fun r => W (j r) w) volume :=
    (complement_weyl_continuous B t u w).aestronglyMeasurable
  have hAl' : AEStronglyMeasurable (fun r => (A (j r)).symm v) volume :=
    (actual_inverse_continuous U h hh hc' v).aestronglyMeasurable
  have hWl' : AEStronglyMeasurable (fun r => (W (j r)).symm v₀) volume := by
    have hInv (r : ℝ) : (W (j r)).symm v₀ = x.F.D (-(b (j r))) v₀ := by
      change (x.F.D (b (j r))).symm v₀ = _
      rw [areaWeyl_inverse x.F.D (fun hf hg => areaOrdinaryWeyl_mul x.F hf hg) (hb (j r))]
    simp_rw [hInv]
    have hLp := complement_amp_continuous B t u
    have hc₀ : Continuous (fun r => ampLp (-(b (j r)))) := by
      have he : (fun r => ampLp (-(b (j r)))) = fun r => -ampLp (b (j r)) :=
        funext fun r => ampLp_neg (hb (j r))
      rw [he]
      exact hLp.neg
    have hcont : Continuous fun r => x.F.D (-(b (j r))) v₀ := by
      have he (r : ℝ) : x.F.D (-(b (j r))) v₀ =
          (faceFockSectors x.F).displacement (-(b (j r))) v₀ :=
        congrArg (fun W : Unitary x.H x.H => W v₀) (fockWeyl_eq (amplitude_neg (hb (j r))))
      simp_rw [he]
      rw [continuous_iff_continuousAt]
      intro r
      exact (faceFockSectors x.F).displacement_tendsto (fun r => amplitude_neg (hb (j r)))
        (amplitude_neg (hb (j r))) (hc₀.tendsto r) v₀
    exact hcont.aestronglyMeasurable
  have hk : Integrable k := primalKernel_integrable s hτ
  have hl : Integrable l := areaScalarDualKernel_integrable s
  have hconj {K : ℝ → ℂ} (hK : Integrable K) : Integrable (fun r => conj (K r)) :=
    hK.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hK.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp)
  let Z := ordinaryPrimalOrbitZ U g f hf hc s τ hτ
  let Z₀ := areaMonopoleFockPrimalZ B t u s τ
  have hZ (w : x.H.E) : Z w = (1/2 : ℂ) • A none w + ∫ r, k r • A (i r) w := rfl
  have hZ₀ (w : x.H.E) : Z₀ w = (1/2 : ℂ) • W none w + ∫ r, k r • W (i r) w := by
    unfold Z₀ areaMonopoleFockPrimalZ
    rw [dite_eq_left hτ]
    rfl
  have hZa : Z.adjoint o = (1/2 : ℂ) • D none + ∫ r, conj (k r) • D (i r) :=
    weighted_adjoint_with_half (A none) (fun r => A (i r)) hAk k hk o hAk'
  have hZ₀a : Z₀.adjoint x.F.o = (1/2 : ℂ) • D₀ none + ∫ r, conj (k r) • D₀ (i r) := by
    unfold Z₀ areaMonopoleFockPrimalZ
    rw [dite_eq_left hτ]
    exact weighted_adjoint_with_half (W none) (fun r => W (i r)) hWk k hk x.F.o hWk'
  have hLower₁ : ‖v - Z o‖ = ‖v₀ - Z₀ x.F.o‖ := by
    rw [hZ, hZ₀]
    change ‖C none - ((1/2 : ℂ) • C none + ∫ r, k r • C (i r))‖ =
      ‖C₀ none - ((1/2 : ℂ) • C₀ none + ∫ r, k r • C₀ (i r))‖
    have he (v z : x.H.E) : v - ((1/2 : ℂ) • v + z) = (1/2 : ℂ) • v - z := by module
    rw [he, he, sub_eq_add_neg, sub_eq_add_neg, ← integral_neg, ← integral_neg]
    simp only [← neg_smul]
    exact integral_norm_eq_of_gram C C₀ hC none i (1/2) (fun r => -k r)
      (areaWeightedOrbit_integrable _ hk.neg o (hAk o))
      (areaWeightedOrbit_integrable _ hk.neg x.F.o (hWk x.F.o))
  have hLower₂ : ‖Z.adjoint o‖ = ‖Z₀.adjoint x.F.o‖ := by
    rw [hZa, hZ₀a]
    exact integral_norm_eq_of_gram D D₀ hD none i (1/2) (fun r => conj (k r))
      (areaWeightedOrbit_integrable _ (hconj hk) o hAk')
      (areaWeightedOrbit_integrable _ (hconj hk) x.F.o hWk')
  have hUpper₁ : ‖v - Y o‖ = ‖v₀ - Y₀ x.F.o‖ := by
    change ‖C none - ∫ r, l r • C (j r)‖ = ‖C₀ none - ∫ r, l r • C₀ (j r)‖
    rw [sub_eq_add_neg, sub_eq_add_neg, ← integral_neg, ← integral_neg]
    simp only [← neg_smul]
    simpa only [one_smul] using
      integral_norm_eq_of_gram C C₀ hC none j 1 (fun r => -l r)
        (areaWeightedOrbit_integrable _ hl.neg o (hAl o))
        (areaWeightedOrbit_integrable _ hl.neg x.F.o (hWl x.F.o))
  have hUpper₂ : ‖Y.adjoint v‖ = ‖Y₀.adjoint v₀‖ := by
    have hY : Y.adjoint v = ∫ r, conj (l r) • E (j r) :=
      areaWeightedOrbit_adjoint_apply _ hAl l hl v hAl'
    have hY₀ : Y₀.adjoint v₀ = ∫ r, conj (l r) • E₀ (j r) :=
      areaWeightedOrbit_adjoint_apply _ hWl l hl v₀ hWl'
    rw [hY, hY₀]
    simpa only [zero_smul, zero_add] using
      integral_norm_eq_of_gram E E₀ hE none j 0 (fun r => conj (l r))
        (areaWeightedOrbit_integrable _ (hconj hl) v hAl')
        (areaWeightedOrbit_integrable _ (hconj hl) v₀ hWl')
  obtain ⟨hX₁, hX₂, hX₃⟩ := normalized_primal_columns d Z o s
  obtain ⟨hX₁', hX₂', hX₃'⟩ := normalized_primal_columns (W none) Z₀ x.F.o s
  change ‖v - X v‖ = _ at hX₁
  change ‖X.adjoint o‖ = _ at hX₂
  change areaColumnTrial s v v o X = _ at hX₃
  change ‖v₀ - X₀ v₀‖ = _ at hX₁'
  change ‖X₀.adjoint x.F.o‖ = _ at hX₂'
  change areaColumnTrial s v₀ v₀ x.F.o X₀ = _ at hX₃'
  have hVac : ‖v‖ = ‖v₀‖ := by
    change ‖d (U x.F.o)‖ = ‖W none x.F.o‖
    rw [d.norm_map, U.norm_map, (W none).norm_map]
  refine ⟨hX₁.trans (hLower₁.trans hX₁'.symm), hX₂.trans (hLower₂.trans hX₂'.symm), ?_,
    hUpper₁, hUpper₂⟩
  change areaColumnTrial s v v o X = ‖v‖^2 - ‖v - Z o‖^2 - s*‖Z.adjoint o‖^2 at hX₃
  change areaColumnTrial s v₀ v₀ x.F.o X₀ =
    ‖v₀‖^2 - ‖v₀ - Z₀ x.F.o‖^2 - s*‖Z₀.adjoint x.F.o‖^2 at hX₃'
  rw [hX₃, hX₃', hVac, hLower₁, hLower₂]

end QG.Scalar.Measurements.Area.Resolvent
