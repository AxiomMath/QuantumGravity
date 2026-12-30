import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFockTransfer
import QG.Approximation.GramKernels.KetCoordinates

/-! Normalized Hermite columns in the chosen terminal oscillator chart. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Evaporation.TerminalQuadraticHermiteMatch

open ScalarModel Boson Oscillator Recognition Approximation Witness
open QG.Canonical.CompactModes (numberGraph)
open QG.Scalar.Microscopic QG.Scalar.Geometry.PriorGaussian
open TerminalQuadraticGraph TerminalQuadraticFockTransfer SortedSlotAlgebra

open private half_pos oscId hermite modeGram from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFockTransfer
open private rawVacuum from QG.Scalar.Geometry.Normalization.PriorGaussianVacuum
open private oscillatorVacuum_gram oscillatorWeyl_mul physicalVacuum_gram physicalSectors
  physicalExpVec_eq physicalWeyl_eq physicalWeyl_mul physicalWeyl_vacuum
  phaseOfCoords_inner_im phaseOfCoords_norm_sq labelSkew
  from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private exists_oscillatorSlot coefficients_surj coefficients_sub finiteLabel_valid finiteLabel_pair
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
open private slotCoherent slotCoherent_total slotCoherent_zero from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private occupationProduct occupationCoefficient from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {n : ℕ} {c : Constants}
  (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private abbrev phys := physicalSectors x.F
private abbrev slot := slotFock (phys x) e
private abbrev vac := slotCoherent (phys x) e 0

private abbrev oscVac (n : ℕ) : (oscillatorSpace n).E := oscillatorVacuum

/-- The normalized zero Hermite vector is the Gaussian vacuum in the
same Lebesgue carrier and phase convention. -/
theorem normalizedHermite_vacuum : hermite (0 : Occupation n) = oscVac n := by
  change hermiteLp half_pos (unitPoly half_pos (oscId n) 0) = oscillatorVacuum
  rw [unitPoly, packet_zero, map_smul]
  change (‖hermiteLp half_pos (1 : CorePoly n)‖ : ℂ)⁻¹ • hermiteLp half_pos 1 = _
  rw [oscillatorVacuum, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_inv]
  rfl

include he ho in
private theorem finiteLabel_norm_sq (z : Coord n × Coord n) :
    normAmp (finiteLabel e z) ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [← ampLp_norm (finiteLabel_valid e he z), norm_sq_eq_re_inner (𝕜 := ℂ),
    ampLp_inner (finiteLabel_valid e he z) (finiteLabel_valid e he z), finiteLabel_pair e he ho,
    ← norm_sq_eq_re_inner (𝕜 := ℂ), phaseOfCoords_norm_sq]

private theorem finiteLabel_add (z t : Coord n × Coord n) :
    finiteLabel e (z + t) = finiteLabel e z + finiteLabel e t := by
  have h : coefficients (z + t) = coefficients z + coefficients t := by
    ext i
    simp only [coefficients_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Finsupp.add_apply]
    rfl
  change portSum e (coefficients (z + t)) = _
  rw [h, map_add]
  rfl

private abbrev coordWeyl (z : Coord n × Coord n) : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
  oscillatorWeyl z

private abbrev oscOrbit (z : Coord n × Coord n) : (oscillatorSpace n).E :=
  coordWeyl z (oscVac n)

private abbrev slotOrbit (z : Coord n × Coord n) : (slot x e).E :=
  slotWeyl (phys x) e he (coefficients z) (vac x e)

private theorem vac_coe : (vac x e : x.H.E) = x.F.o := by
  rw [slotCoherent_zero, Fock.o, physicalExpVec_eq x.F zero_amplitude]

private theorem slotOrbit_coe (z : Coord n × Coord n) :
    (slotOrbit x e he z : x.H.E) = x.F.D (finiteLabel e z) x.F.o := by
  change (phys x).displacement (finiteLabel e z) (vac x e : x.H.E) = _
  rw [vac_coe, physicalWeyl_eq x.F (finiteLabel_valid e he z)]

private theorem slotOrbit_normalized (z : Coord n × Coord n) :
    slotOrbit x e he z =
      Complex.exp (-pairAmp (finiteLabel e z) (finiteLabel e z) / 2) •
        slotCoherent (phys x) e (coefficients z) := by
  apply Subtype.ext
  rw [slotOrbit_coe, physicalWeyl_vacuum x.F (finiteLabel_valid e he z),
    physicalExpVec_eq x.F (finiteLabel_valid e he z)]
  rfl

private theorem slotOrbit_total : Total (slotOrbit x e he) := by
  apply (totalSpan _).mpr
  apply ((totalSpan _).mp (slotCoherent_total (phys x) e)).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  obtain ⟨z, rfl⟩ := coefficients_surj b
  let g := Complex.exp (-pairAmp (finiteLabel e z) (finiteLabel e z) / 2)
  have h := (Submodule.span ℂ (Set.range (slotOrbit x e he))).smul_mem g⁻¹
    (Submodule.subset_span (Set.mem_range_self z))
  rwa [slotOrbit_normalized, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul] at h

include ho in
private theorem orbit_gram : Matrix.gram ℂ (oscOrbit (n := n)) = Matrix.gram ℂ (slotOrbit x e he) := by
  ext z t
  change ⟪oscillatorWeyl z oscillatorVacuum, oscillatorWeyl t oscillatorVacuum⟫_ℂ =
    ⟪(slotOrbit x e he z : x.H.E), (slotOrbit x e he t : x.H.E)⟫_ℂ
  have hdiff : normAmp (finiteLabel e t - finiteLabel e z) ^ 2 =
      ‖(t - z).1‖ ^ 2 + ‖(t - z).2‖ ^ 2 := by
    rw [← ampLp_norm (amplitude_sub (finiteLabel_valid e he t) (finiteLabel_valid e he z)),
      ampLp_sub (finiteLabel_valid e he t) (finiteLabel_valid e he z)]
    have h : finiteLabel e (t - z) = finiteLabel e t - finiteLabel e z := by
      change portSum e (coefficients (t - z)) = _
      rw [coefficients_sub, map_sub]
      rfl
    rw [← ampLp_sub (finiteLabel_valid e he t) (finiteLabel_valid e he z), ← h,
      ampLp_norm (finiteLabel_valid e he (t - z)), finiteLabel_norm_sq e he ho]
  rw [oscillatorVacuum_gram, slotOrbit_coe, slotOrbit_coe,
    physicalVacuum_gram x.F (finiteLabel_valid e he z) (finiteLabel_valid e he t),
    finiteLabel_pair e he ho, phaseOfCoords_inner_im, hdiff]

include ho in
private theorem slotOrbit_weyl (z t : Coord n × Coord n) :
    slotWeyl (phys x) e he (coefficients z) (slotOrbit x e he t) =
      Complex.exp (-Complex.I * (labelSkew z t : ℂ)) • slotOrbit x e he (z + t) := by
  apply Subtype.ext
  change (phys x).displacement (finiteLabel e z) (slotOrbit x e he t : x.H.E) =
    Complex.exp (-Complex.I * (labelSkew z t : ℂ)) • (slotOrbit x e he (z + t) : x.H.E)
  rw [← physicalWeyl_eq x.F (finiteLabel_valid e he z), slotOrbit_coe, slotOrbit_coe,
    physicalWeyl_mul x.F (finiteLabel_valid e he z) (finiteLabel_valid e he t),
    ← finiteLabel_add e z t, ordinaryPhase, finiteLabel_pair e he ho, phaseOfCoords_inner_im]

private theorem chosen_intertwines (z : Coord n × Coord n) (u : (oscillatorSpace n).E) :
    slotWeyl (phys x) e he (coefficients z) (oscillatorSlot x e he ho u) =
      oscillatorSlot x e he ho (coordWeyl z u) :=
  (exists_oscillatorSlot x e he ho).choose_spec z u

private theorem oscOrbit_zero : oscOrbit (0 : Coord n × Coord n) = oscVac n :=
  weylCoord_zero _ _

private theorem slotOrbit_zero : slotOrbit x e he (0 : Coord n × Coord n) = vac x e := by
  have h : coefficients (0 : Coord n × Coord n) = 0 := by
    ext i
    simp [coefficients_apply, Complex.ext_iff]
  have hLabel : finiteLabel e (0 : Coord n × Coord n) = 0 := by
    rw [finiteLabel, h, map_zero]
  rw [slotOrbit_normalized, h, hLabel]
  simp [pairAmp]

/-- The chosen chart sends the normalized vacuum to the physical vacuum
with a unit scalar. The same scalar is used on its whole Weyl orbit. -/
theorem chosen_vacuum :
    ∃ η : ℂ, ‖η‖ = 1 ∧ oscillatorSlot x e he ho (hermite (0 : Occupation n)) = η • vac x e := by
  have hTotal : Total (oscOrbit (n := n)) := oscillatorVacuum_total
  obtain ⟨U, hU⟩ := totalEquiv hTotal (slotOrbit_total x e he) (orbit_gram x e he ho)
  have hInter (z : Coord n × Coord n) (v : (oscillatorSpace n).E) :
      slotWeyl (phys x) e he (coefficients z) (U v) = U (coordWeyl z v) := by
    let R := U.toContinuousLinearEquiv.toContinuousLinearMap
    let W := (coordWeyl z).toContinuousLinearEquiv.toContinuousLinearMap
    let A := slotWeyl (phys x) e he (coefficients z)
    suffices A.comp R = R.comp W from DFunLike.congr_fun this v
    apply onTotal hTotal
    intro t
    change A (U (oscOrbit t)) = U (coordWeyl z (oscOrbit t))
    have hmul : coordWeyl z (oscOrbit t) =
        Complex.exp (-Complex.I * (labelSkew z t : ℂ)) • oscOrbit (z + t) :=
      oscillatorWeyl_mul z t oscillatorVacuum
    rw [hU t, hmul, map_smul, hU, slotOrbit_weyl x e he ho z t]
  let T := oscillatorSlot x e he ho
  let V := U.symm.trans T
  let R := V.toContinuousLinearEquiv.toContinuousLinearMap
  have hComm (i : Fin n) (a : ℂ) :
      Commute R (slotWeyl (phys x) e he (Finsupp.single i a)) := by
    obtain ⟨z, hz⟩ := coefficients_surj (Finsupp.single i a)
    rw [← hz]
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨v, rfl⟩ := U.surjective u
    change T (U.symm (slotWeyl (phys x) e he (coefficients z) (U v))) =
      slotWeyl (phys x) e he (coefficients z) (T (U.symm (U v)))
    rw [hInter, U.symm_apply_apply, U.symm_apply_apply]
    exact (chosen_intertwines x e he ho z v).symm
  obtain ⟨η, hη⟩ := slotWeyl_scalar_commutant (phys x) e he R hComm
  have h0 := hU (0 : Coord n × Coord n)
  rw [oscOrbit_zero, slotOrbit_zero] at h0
  have hv := hη (U (oscVac n))
  change T (U.symm (U (oscVac n))) =
    η • U (oscVac n) at hv
  rw [U.symm_apply_apply, h0] at hv
  have hvn : ‖vac x e‖ = 1 := by
    rw [← h0, U.norm_map]
    exact oscillatorVacuum_norm
  have hn := congrArg norm hv
  rw [T.norm_map, norm_smul, hvn, mul_one] at hn
  exact ⟨η, hn.symm.trans oscillatorVacuum_norm, by rw [normalizedHermite_vacuum]; exact hv⟩


private abbrev digit (a : Occupation n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

private theorem occupationProduct_univ (v : Fin n →₀ ℂ) (a : Occupation n) :
    occupationProduct v (digit a) = ∏ i, occupationCoefficient (v i) (a i) := by
  rw [occupationProduct, Finsupp.prod_fintype _ _ (fun _ => by simp [occupationCoefficient])]
  rfl

private theorem occupationCoefficient_succ (z : ℂ) (j : ℕ) :
    (Real.sqrt (j + 1 : ℝ) : ℂ) * occupationCoefficient z (j + 1) =
      z * occupationCoefficient z j := by
  have hfac :
      Real.sqrt ((j + 1).factorial : ℝ) = Real.sqrt (j + 1 : ℝ) * Real.sqrt (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)]
  have hx : (Real.sqrt (j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hy : (Real.sqrt (j.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos j)).ne'
  rw [occupationCoefficient, occupationCoefficient, hfac, Complex.ofReal_mul, pow_succ]
  field_simp

private theorem occupationProduct_step (v : Fin n →₀ ℂ) (a : Occupation n) (i : Fin n) :
    (Real.sqrt (a i + 1 : ℝ) : ℂ) * occupationProduct v (digit (a + step i)) =
      v i * occupationProduct v (digit a) := by
  rw [occupationProduct_univ, occupationProduct_univ]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => occupationCoefficient (v j) (a j)) (Finset.mem_univ i)]
  have h : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      occupationCoefficient (v j) ((a + step i) j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, occupationCoefficient (v j) (a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [step, Pi.single_eq_of_ne ((Finset.mem_erase.mp hj).1)]
  rw [h, ← mul_assoc, ← mul_assoc]
  congr 1
  simpa [step] using occupationCoefficient_succ (v i) (a i)

private theorem normalization_half (a : Occupation n) (i : Fin n) :
    normalization (1 / 2) a i = (Real.sqrt (a i + 1 : ℝ) : ℂ) := by
  have hs : scale (1 / 2) = 1 / 2 := by
    rw [scale, show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [normalization, hs]
  norm_num

private abbrev oscCoeff (z : Coord n × Coord n) (a : Occupation n) : ℂ :=
  ⟪hermite a, oscOrbit z⟫_ℂ

private theorem oscCoeff_step (z : Coord n × Coord n) (a : Occupation n) (i : Fin n) :
    normalization (1 / 2) a i * oscCoeff z (a + step i) =
      coefficients z i * oscCoeff z a := by
  obtain ⟨d, hd⟩ := dense_axes
  let B := splitResolution d hd n 0
  let y : Label := (writeSlice B z.1, writeSlice B z.2)
  have hq : B.project y.1 = z.1 := project_written B _
  have hp : B.project y.2 = z.2 := project_written B _
  have hk : ket half_pos B (oscId n) y = oscOrbit z := by
    have h0 : occupationBasis half_pos (oscId n) 0 = hermite (0 : Occupation n) :=
      occupationBasis_apply half_pos (oscId n) 0
    unfold QG.Approximation.ket QG.Oscillator.disp
    rw [h0, hq, hp, normalizedHermite_vacuum]
    rfl
  have hw : waveSlot B y i = coefficients z i := by
    rw [waveSlot, hq, hp, coefficients_apply]
    apply Complex.ext <;> simp
  have hBasis (b : Occupation n) : occupationBasis half_pos (oscId n) b = hermite b :=
    occupationBasis_apply half_pos (oscId n) b
  have h := projection_step half_pos B (oscId n) y a i
  simpa only [projectionCoeff, HilbertBasis.repr_apply_apply, hk, hw, hBasis, oscCoeff] using h

private abbrev gauss (z : Coord n × Coord n) : ℂ :=
  Complex.exp (-pairAmp (finiteLabel e z) (finiteLabel e z) / 2)

include he ho in
private theorem oscCoeff_formula (z : Coord n × Coord n) (a : Occupation n) :
    oscCoeff z a = gauss e z * occupationProduct (coefficients z) (digit a) := by
  induction a using occupation_induction with
  | zero =>
    have hz : digit (0 : Occupation n) = 0 := Finsupp.equivFunOnFinite.symm_apply_eq.mpr rfl
    change ⟪hermite (0 : Occupation n), oscOrbit z⟫_ℂ = _
    rw [hz, occupationProduct, Finsupp.prod_zero_index, mul_one, normalizedHermite_vacuum]
    change ⟪oscillatorVacuum, weylCoord (1 / 2) z.1 z.2 oscillatorVacuum⟫_ℂ = _
    have hn := congrArg (fun r : ℝ => (r : ℂ)) (finiteLabel_norm_sq e he ho z)
    push_cast at hn
    rw [oscillatorVacuum_characteristic, gauss, pair_norm_sq (finiteLabel_valid e he z), hn]
  | succ a i ih =>
    apply mul_left_cancel₀ (normalization_ne half_pos a i)
    rw [oscCoeff_step, ih, normalization_half, mul_left_comm (coefficients z i)]
    calc
      _ = gauss e z * ((Real.sqrt (a i + 1 : ℝ) : ℂ) *
            occupationProduct (coefficients z) (digit (a + step i))) :=
        congrArg (gauss e z * ·) (occupationProduct_step (coefficients z) a i).symm
      _ = _ := mul_left_comm _ _ _

private abbrev numberColumn (a : Occupation n) : (slot x e).E :=
  slotNumber (phys x) e he (modeGram e ho) (digit a)

/-- One common unit scalar relates the original chosen map to every
normalized occupation column, including the vacuum. -/
theorem chosen_hermite_phase :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ a : Occupation n,
      oscillatorSlot x e he ho (hermite a) = η • numberColumn x e he ho a := by
  obtain ⟨η, hη, hvac⟩ := chosen_vacuum x e he ho
  have hn : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  let T := oscillatorSlot x e he ho
  have hOrbit (z : Coord n × Coord n) : T (oscOrbit z) = η • slotOrbit x e he z := by
    change oscillatorSlot x e he ho (coordWeyl z (oscVac n)) = _
    rw [← normalizedHermite_vacuum, ← chosen_intertwines, hvac, map_smul]
  refine ⟨η, hη, fun a => ?_⟩
  apply eqByTotal (slotOrbit_total x e he)
  intro z
  apply star_injective
  change conj ⟪slotOrbit x e he z, T (hermite a)⟫_ℂ =
    conj ⟪slotOrbit x e he z, η • numberColumn x e he ho a⟫_ℂ
  rw [inner_conj_symm, inner_conj_symm]
  have hInner := T.inner_map_map (hermite a) (oscOrbit z)
  rw [hOrbit, inner_smul_right] at hInner
  change η * ⟪T (hermite a), slotOrbit x e he z⟫_ℂ = oscCoeff z a at hInner
  rw [oscCoeff_formula e he ho] at hInner
  apply mul_left_cancel₀ hn
  rw [hInner, inner_smul_left, slotOrbit_normalized, inner_smul_right, slotNumber_coherent,
    ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη, one_pow, Complex.ofReal_one, one_mul]

/-- The exact matching premise of the original-number graph transfer. -/
theorem hermiteSlotMatching : HermiteSlotMatching x e he ho := by
  obtain ⟨η, hη, h⟩ := chosen_hermite_phase x e he ho
  exact fun a => ⟨η, hη, h a⟩


/-- The terminal quadratic comparison on the original total-number
graph, with the exact chosen chart and physical slots. -/
theorem graphComparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {J : (TerminalQuadraticGraph.Phase n →L[ℝ]
      TerminalQuadraticGraph.Phase n)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
    {L V : ℝ → E →L[ℝ] TerminalQuadraticGraph.Phase n} {b : ℝ≥0}
    (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (D : BlockDerivativeData P hNear δ)
    (v : x.H.E) (G : ℝ) (hv : numberGraph x v G) :
    ‖pathLift x e he ho P hNear 1 v - v‖ ≤ δ * G ∧
      ‖(pathLift x e he ho P hNear 1).symm v - v‖ ≤ δ * G :=
  graphComparison_of_hermiteSlotMatching x e he ho P hNear hδ
    (hermiteSlotMatching x e he ho) D v G hv

end QG.Scalar.Evaporation.TerminalQuadraticHermiteMatch
