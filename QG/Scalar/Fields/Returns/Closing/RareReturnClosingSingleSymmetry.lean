import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate ContDiff InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Binding QG.Geometry QG.Spectral Matrix
open QG.Scalar.Records (axisRotation entrance_TTproject_rotation)
open BindingSourceRotation (spinEntry spinWeight spinMix wave_boost_rest)
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private physicalOpeningShell_kernel from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
open private tensorScalarSector tensorScalarValue pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private cutDyad cutDyad_pos gapStageWidth rareGapFactor rareTripleRadius from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private axisRotation_rankOne from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private openingEnergy_wave_zero from QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator

variable {H : Hilbert}

private def scalarRead (S : Sectors H) (v : H.E) : Amp :=
  fun k a => S.wave 1 v (fun _ => k) (fun _ => a)

private theorem scalarRead_wave (S : Sectors H) (v : H.E) :
    S.wave 1 v = rareSingleSector (scalarRead S v) := by
  funext k b
  have hk : (fun _ : Fin 1 => k 0) = k := funext fun j => congrArg k (Subsingleton.elim 0 j)
  have hb : (fun _ : Fin 1 => b 0) = b := funext fun j => congrArg b (Subsingleton.elim 0 j)
  simp only [rareSingleSector, scalarRead, hk, hb]

private def openingRadial (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : Space3 × Space3) : ℝ :=
  let l := z.1 + z.2
  let d := 2^(3/2 : ℝ) * (2*Real.pi)^(3/2 : ℝ) * Real.sqrt (‖z.1‖*‖z.2‖*‖l‖)
  (-c.kappa * Real.sqrt c.hbar / d) *
    (rareReturn_gapShell cut D n z * (1 / rareSplitGap z - 1 / (‖z.1‖+‖z.2‖+‖l‖)))

private theorem openingKernel_radial (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (g : Amp) (z : Space3 × Space3) (i j : Axis) :
    rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) g z i j =
      ((openingRadial c cut D n z * TTproject z.1
        (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i j : ℝ) : ℂ) *
      g (z.1+z.2) sc := by
  simp only [rareReturn_openingPairKernel, rarePairPrefactor, openingRadial, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, zero_add, rareSplitGap, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem openingPair_wave (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (v : H.E) :
    S.wave 2 (rareReturn_ordered_physicalOpeningShell S c cut D n v) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareReturn_gapShell cut D n) (scalarRead S v) :=
  physicalOpeningShell_kernel S c cut D n (ae_of_all _ (congrFun (scalarRead_wave S v)))

private theorem gapShell_rotate (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3 × Space3) :
    rareReturn_gapShell cut D n (R z.1, R z.2) = rareReturn_gapShell cut D n z := by
  have h (i : Fin 3) : planeTriple (R z.1, R z.2) i = R (planeTriple z i) := by
    fin_cases i <;> simp [planeTriple, map_sub]
  simp only [rareReturn_gapShell, rareGapFactor, rareTripleRadius, rareSplitGap,
    h, R.norm_map, ← map_add]

private theorem openingRadial_rotate (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3 × Space3) :
    openingRadial c cut D n (R z.1, R z.2) = openingRadial c cut D n z := by
  simp only [openingRadial, gapShell_rotate, rareSplitGap, ← map_add, R.norm_map]

private theorem openingKernel_rotate (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (g : Amp) (z : Space3 × Space3) (i j : Axis) :
    rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n)
        (fun k a => g (R.symm k) a) (R z.1, R z.2) i j =
      ∑ r, ∑ b, ((R (axis r) i : ℂ) * (R (axis b) j : ℂ)) *
        rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) g z r b := by
  have hT := entrance_TTproject_rotation R z.1
    (vecMulVec (fun a => (z.1+z.2) a) (fun a => (z.1+z.2) a))
  rw [axisRotation_rankOne] at hT
  have hR (a b : Axis) : (axisRotation R).R a b = R (axis b) a := rfl
  have hMatrix : openingRadial c cut D n z *
      TTproject (R z.1) (vecMulVec (fun a => (R (z.1+z.2)) a)
        (fun a => (R (z.1+z.2)) a)) i j =
      ∑ r, ∑ b, (((axisRotation R).R i r * (axisRotation R).R j b) *
        (openingRadial c cut D n z *
          TTproject z.1 (vecMulVec (fun a => (z.1+z.2) a) (fun a => (z.1+z.2) a)) r b)) := by
    rw [hT]
    simp only [SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
  rw [openingKernel_radial, openingRadial_rotate]
  simp only [← map_add, R.symm_apply_apply, ← hR]
  simp only [openingKernel_radial]
  have h' := congrArg (fun t : ℝ => (t : ℂ) * g (z.1+z.2) sc) hMatrix
  simpa only [vecMulVec, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc] using h'

private theorem openingPair_energyFixed (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) {B : ℝ} (hB : 2*c.hbar/(cutDyad D.first n) ≤ B) (v : H.E) :
    let y := rareReturn_ordered_physicalOpeningShell S c cut D n v
    (S.fock c.hbar).energy.P (Iic B) y = y := by
  intro y
  let A := ShellObservable.charge c.hbar
  change (A.spectral S).P (Prod.fst ⁻¹' Iic B) y = y
  apply S.ext
  intro m
  have hE := A.spectral_event S (Prod.fst ⁻¹' Iic B) (measurable_fst measurableSet_Iic) m y
  by_cases hm : m = 2
  · subst m
    filter_upwards [hE, openingPair_wave S c cut D n v] with k hk hw
    change S.wave 2 ((A.spectral S).P (Prod.fst ⁻¹' Iic B) y) k =
      if (freeTotal c.hbar k).1 ≤ B then S.wave 2 y k else 0 at hk
    rw [hk]
    by_cases he : (freeTotal c.hbar k).1 ≤ B
    · rw [ite_eq_left he]
    · rw [ite_eq_right he, hw]
      have hzero (z : Space3 × Space3) (hz : ‖z.1‖ + ‖z.2‖ = ‖k 0‖ + ‖k 1‖) :
          rareReturn_gapShell cut D n z = 0 := by
        by_contra h
        have hL := (rareReturn_gapShell_support cut D n z h).2.2.1
        have h₀ : ‖z.1‖ < (cutDyad D.first n)⁻¹ := (hL 0).2
        have h₁ : ‖z.2‖ < (cutDyad D.first n)⁻¹ := (hL 1).2
        apply he
        rw [freeTotal_time, Fin.sum_univ_two, ← mul_add, ← hz]
        apply le_trans _ hB
        rw [div_eq_mul_inv]
        nlinarith [mul_lt_mul_of_pos_left (add_lt_add h₀ h₁) c.quantum]
      have h₀ := hzero (k 0,k 1) rfl
      have h₁ := hzero (k 1,k 0) (add_comm _ _)
      funext t
      rcases ht : t 0 with ⟨i,j⟩ | d <;> rcases ht' : t 1 with ⟨a,b⟩ | e <;>
        simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, ht, ht',
          rareReturn_openingPairKernel, h₀, h₁]
  · filter_upwards [hE, (rareReturn_ordered_physicalOpeningShell_wave S c cut D n v).2 m hm]
      with k hk hzero
    change S.wave m y k = 0 at hzero
    rw [hk, hzero, ite_self]

private def singleShell : Space3 ≃ᵐ Shell 1 :=
  (MeasurableEquiv.funUnique (Fin 1) Space3).symm

private theorem singleShell_preserving : MeasurePreserving singleShell volume volume :=
  (volume_preserving_funUnique (Fin 1) Space3).symm (MeasurableEquiv.funUnique (Fin 1) Space3)

private theorem pairTotal_pullback :
    QuasiMeasurePreserving (fun k : Shell 2 => k 0 + k 1) volume (volume : Measure Space3) := by
  have h := measurePreserving_prod_add (volume : Measure Space3) volume
  have hm : MeasurePreserving (fun z : Space3 × Space3 => (z.1,z.1+z.2)) volume (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using h
  exact quasiMeasurePreserving_snd.comp (hm.quasiMeasurePreserving.comp
    pairMomenta_preserving.quasiMeasurePreserving)

private theorem openingSector_congr (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) {g g' : Amp} (h : ∀ᵐ k ∂volume, g k sc = g' k sc) :
    rareReturn_openingPairSector c 0 (rareReturn_gapShell cut D n) g =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareReturn_gapShell cut D n) g' := by
  filter_upwards [pairTotal_pullback.ae h] with k hk
  funext s
  rcases hs : s 0 with ⟨i,j⟩ | a <;> rcases hs' : s 1 with ⟨l,m⟩ | b <;>
    simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, hs, hs',
      openingKernel_radial, hk, show g (k 1 + k 0) sc = g' (k 1 + k 0) sc by
        rw [add_comm]; exact hk]

private theorem spinMix_sc_one (R : Space3 ≃ₗᵢ[ℝ] Space3) (w : Spins 1 → ℂ) :
    spinMix R w (fun _ => sc) = w (fun _ => sc) := by
  rw [spinMix, Finset.sum_eq_single (fun _ => sc)]
  · simp [spinWeight, spinEntry, sc]
  · intro b _ hb
    have h : b 0 ≠ sc := by
      contrapose! hb
      funext j
      exact (congrArg b (Subsingleton.elim j 0)).trans hb
    rcases hd : b 0 with ⟨i,j⟩ | d
    · simp [spinWeight, spinEntry, sc, hd]
    · exact False.elim (h (by cases d; exact hd))
  · simp

private theorem spinMix_scalar_preserved (R : Space3 ≃ₗᵢ[ℝ] Space3) (w : Spins 1 → ℂ)
    (hw : ∀ d : Spins 1, d 0 ≠ sc → w d = 0) (s : Spins 1) (hs : s 0 ≠ sc) :
    spinMix R w s = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : d 0 = sc
  · have hEntry : spinEntry R (s 0) (d 0) = 0 := by
      rw [hd]
      rcases hk : s 0 with ⟨i,j⟩ | b
      · rfl
      · exact False.elim (hs (by cases b; exact hk))
    simp [spinWeight, hEntry]
  · simp [hw d hd]

private theorem openingSpin_rotate
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (K L : Space3 × Space3 → Axis → Axis → ℂ)
    (h : ∀ (k p : Space3) (i j : Axis), L (k,p) i j =
        ∑ r, ∑ b, ((R (axis r) i : ℂ) * (R (axis b) j : ℂ)) * K (R.symm k,R.symm p) r b)
    (k : Shell 2) (s : Spins 2) :
    tensorScalarSector L k s =
      spinMix R (tensorScalarSector K (vacancyShellIsometry R.symm 2 k)) s := by
  let W (a b : Component) := (spinEntry R (s 0) a * spinEntry R (s 1) b) *
    tensorScalarValue K (R.symm (k 0), R.symm (k 1)) a b
  have hSum : spinMix R (tensorScalarSector K (vacancyShellIsometry R.symm 2 k)) s =
      ∑ a : Component × Component, W a.1 a.2 := by
    apply Fintype.sum_equiv (MeasurableEquiv.piFinTwo (fun _ => Component)).toEquiv
    intro b
    simp only [spinWeight, Fin.prod_univ_two]
    rfl
  rw [hSum, Fintype.sum_prod_type]
  rcases hs : s 0 with ⟨i,j⟩ | a <;> rcases hs' : s 1 with ⟨l,m⟩ | b
  all_goals
    simp only [W, hs, hs', tensorScalarSector, tensorScalarValue, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_unique, spinEntry, mul_zero, zero_mul, mul_one,
      one_mul, Finset.sum_const_zero, add_zero, zero_add]
  · rw [h, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by
        rw [mul_div_assoc]
  · rw [h, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by
        rw [mul_div_assoc]
        rfl

private abbrev restFrame (g : Rotation) := wickVertexDyadic_restFrame g

private abbrev restRotation (g : Rotation) :=
  (vacancyLorentzRotation (restFrame g) (wickVertexDyadic_restFrame_fixes_time g 1)).val

private theorem carrierRotation_wave (S : Sectors H) (g : Rotation) (v : H.E) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ s : Spins m,
      S.wave m (wickVertexDyadic_physicalRotation S g v) k s =
        spinMix (restRotation g)
          (S.wave m v (vacancyShellIsometry (restRotation g).symm m k)) s :=
  wave_boost_rest (S.fock 1) (restFrame g) (wickVertexDyadic_restFrame_fixes_time g 1) m v

private theorem openingPair_rotate (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (g : Rotation) (v : H.E) :
    let T := rareReturn_ordered_physicalOpeningShell S c cut D n
    let V := wickVertexDyadic_physicalRotation S g
    T (V v) = V (T v) := by
  intro T V
  let R := restRotation g
  let f := scalarRead S v
  let f' : Amp := fun k a => f (R.symm k) a
  have hScalar : ∀ᵐ k ∂volume, scalarRead S (V v) k sc = f' k sc := by
    filter_upwards [singleShell_preserving.quasiMeasurePreserving.ae
      (carrierRotation_wave S g v 1)] with k hk
    exact (hk (fun _ => sc)).trans (spinMix_sc_one R _)
  apply S.ext
  intro m
  have hJ := (vacancyShellIsometry_measurePreserving R.symm m).quasiMeasurePreserving
  by_cases hm : m = 2
  · subst m
    have hL := (openingPair_wave S c cut D n (V v)).trans
      (openingSector_congr c cut D n hScalar)
    filter_upwards [hL, carrierRotation_wave S g (T v) 2,
      hJ.ae (openingPair_wave S c cut D n v)] with k hL' hR hK
    funext s
    rw [hL', hR s, hK]
    apply openingSpin_rotate
    intro x y i j
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      openingKernel_rotate c cut D n R f (R.symm x,R.symm y) i j
  · filter_upwards [(rareReturn_ordered_physicalOpeningShell_wave S c cut D n (V v)).2 m hm,
      carrierRotation_wave S g (T v) m,
      hJ.ae ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n v).2 m hm)] with k hL hR hz
    funext s
    rw [hL, hR s, hz]
    simp [spinMix]

private theorem carrierSign_wave (S : Sectors H) (v : H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ s : Spins n,
      S.wave n (S.sign v) k s = RowSign.weight s * S.wave n v k s :=
  RowSign.wave_sign (S.symmetries 1) n v

private theorem openingPair_sign (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    let T := rareReturn_ordered_physicalOpeningShell S c cut D n
    T (S.sign v) = S.sign (T v) := by
  intro T
  let f := scalarRead S v
  have hScalar : ∀ᵐ k ∂volume, scalarRead S (S.sign v) k sc = -f k sc := by
    filter_upwards [singleShell_preserving.quasiMeasurePreserving.ae
      (carrierSign_wave S v 1)] with k hk
    have hh : scalarRead S (S.sign v) k sc =
        RowSign.weight (fun _ : Fin 1 => sc) * f k sc := hk (fun _ => sc)
    simpa only [RowSign.weight, Fin.prod_univ_one, ite_true, neg_one_mul] using hh
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    have hL := (openingPair_wave S c cut D n (S.sign v)).trans
      (openingSector_congr c cut D n (g' := -f) hScalar)
    filter_upwards [hL, carrierSign_wave S (T v) 2,
      openingPair_wave S c cut D n v] with k hL' hR hK
    funext s
    rw [hL', hR s, hK]
    rcases hs : s 0 with ⟨i,j⟩ | a <;> rcases hs' : s 1 with ⟨b,l⟩ | d <;>
      simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue,
        hs, hs', Fin.prod_univ_two, RowSign.weight, sc, openingKernel_radial, f, neg_div]
  · filter_upwards [(rareReturn_ordered_physicalOpeningShell_wave S c cut D n (S.sign v)).2 m hm,
      carrierSign_wave S (T v) m,
      (rareReturn_ordered_physicalOpeningShell_wave S c cut D n v).2 m hm] with k hL hR hz
    funext s
    change S.wave m (T (S.sign v)) k = 0 at hL
    change S.wave m (T v) k = 0 at hz
    rw [hL, hR s, hz, Pi.zero_apply, mul_zero]

private theorem openingRadial_neg (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (k p : Space3) :
    openingRadial c cut D n (-k,-p) = openingRadial c cut D n (k,p) := by
  exact openingRadial_rotate c cut D n (LinearIsometryEquiv.neg ℝ) (k,p)

private theorem openingKernel_mate (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (f : Amp) (k p : Space3) (i j : Axis) :
    rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n)
      (fun x a => conj (f (-x) a)) (k,p) i j =
    conj (rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f (-k,-p) i j) := by
  have hP : Project (-k) = Project k := by
    ext a b
    simp [Project, PiLp.neg_apply]
  have hT : TTproject (-k) (Matrix.of fun a b => (-k + -p) a * (-k + -p) b) =
      TTproject k (Matrix.of fun a b => (k+p) a * (k+p) b) := by
    have he : (Matrix.of fun a b => (-k + -p) a * (-k + -p) b) =
        (Matrix.of fun a b => (k+p) a * (k+p) b) := by
      ext a b
      rw [← neg_add]
      simp [PiLp.neg_apply]
      ring
    rw [he, TTproject, hP, TTproject]
  simp only [openingKernel_radial, openingRadial_neg, hT, map_mul, Complex.conj_ofReal]
  rw [neg_add]

private theorem openingPair_mate (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    let T := rareReturn_ordered_physicalOpeningShell S c cut D n
    T (S.mate v) = S.mate (T v) := by
  intro T
  let f := scalarRead S v
  let f' : Amp := fun x a => conj (f (-x) a)
  have hScalar : ∀ᵐ k ∂volume, scalarRead S (S.mate v) k sc = f' k sc := by
    filter_upwards [singleShell_preserving.quasiMeasurePreserving.ae (S.wave_mate v 1)] with k hk
    exact congrFun hk (fun _ => sc)
  apply S.ext
  intro m
  by_cases hm : m = 2
  · subst m
    have hL := (openingPair_wave S c cut D n (S.mate v)).trans
      (openingSector_congr c cut D n hScalar)
    refine hL.trans ?_
    refine EventuallyEq.trans ?_ ((S.wave_mate (T v) 2).trans (mateSector_congr
      (openingPair_wave S c cut D n v))).symm
    apply ae_of_all
    intro k
    funext s
    rcases hs : s 0 with ⟨i,j⟩ | a <;> rcases hs' : s 1 with ⟨b,l⟩ | d <;>
      simp [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue,
        mateSector, hs, hs', f', openingKernel_mate, f]
  · refine ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n (S.mate v)).2 m hm).trans ?_
    refine EventuallyEq.trans ?_ ((S.wave_mate (T v) m).trans (mateSector_congr
      ((rareReturn_ordered_physicalOpeningShell_wave S c cut D n v).2 m hm))).symm
    exact ae_of_all _ fun _ => funext fun _ => by simp [mateSector]

private theorem rotation_scalar (S : Sectors H) (g : Rotation) {v : H.E}
    (hv : isScalarSingleWave (S.wave 1 v)) :
    isScalarSingleWave (S.wave 1 (wickVertexDyadic_physicalRotation S g v)) := by
  have hJ := (vacancyShellIsometry_measurePreserving (restRotation g).symm 1).quasiMeasurePreserving
  filter_upwards [carrierRotation_wave S g v 1, hJ.ae hv] with k hk h s hs
  rw [hk s]
  exact spinMix_scalar_preserved _ _ h s hs

private theorem rotation_no_single (S : Sectors H) (g : Rotation) {v : H.E}
    (hv : S.wave 1 v =ᵐ[volume] 0) :
    S.wave 1 (wickVertexDyadic_physicalRotation S g v) =ᵐ[volume] 0 := by
  have hJ := (vacancyShellIsometry_measurePreserving (restRotation g).symm 1).quasiMeasurePreserving
  filter_upwards [carrierRotation_wave S g v 1, hJ.ae hv] with k hk h
  funext s
  rw [hk s, h]
  simp [spinMix]

private theorem sign_scalar (S : Sectors H) {v : H.E} (hv : isScalarSingleWave (S.wave 1 v)) :
    isScalarSingleWave (S.wave 1 (S.sign v)) := by
  filter_upwards [carrierSign_wave S v 1, hv] with k hk h s hs
  rw [hk s, h s hs, mul_zero]

private theorem sign_no_single (S : Sectors H) {v : H.E} (hv : S.wave 1 v =ᵐ[volume] 0) :
    S.wave 1 (S.sign v) =ᵐ[volume] 0 := by
  filter_upwards [carrierSign_wave S v 1, hv] with k hk h
  funext s
  simp only [hk s, h, Pi.zero_apply, mul_zero]

private theorem mate_scalar (S : Sectors H) {v : H.E} (hv : isScalarSingleWave (S.wave 1 v)) :
    isScalarSingleWave (S.wave 1 (S.mate v)) := by
  have hNeg : MeasurePreserving (Neg.neg : Shell 1 → Shell 1) volume volume :=
    volume_preserving_pi (f := fun _ : Fin 1 => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [S.wave_mate v 1, hNeg.quasiMeasurePreserving.ae hv]
    with k hk h s hs
  simp only [hk, mateSector, h s hs, map_zero]

private theorem mate_no_single (S : Sectors H) {v : H.E} (hv : S.wave 1 v =ᵐ[volume] 0) :
    S.wave 1 (S.mate v) =ᵐ[volume] 0 :=
  (S.wave_mate v 1).trans ((mateSector_congr hv).trans (ae_of_all _ fun _ => by
    funext s
    simp [mateSector]))

private theorem cartesianOpening_average (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hu : S.wave 1 u =ᵐ[volume] 0) (hv : isScalarSingleWave (S.wave 1 v)) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    let K (x y : H.E) := ∫ p, cartesianShellContact c R D.rho ℓ s
      (S.wave 2 x) (S.wave 1 y) p ∂relativeEntry_wickShellMeasure 0
    let P (x y : H.E) := (Real.sqrt s : ℂ) * (K x y + star (K y x))
    let A (x y : H.E) := ∫ g : Rotation, P ((wickVertexDyadic_physicalRotation S g).symm x)
      ((wickVertexDyadic_physicalRotation S g).symm y) ∂rotationHaar
    let B (x y : H.E) := (A x y + A (S.sign x) (S.sign y)) / 2
    (B u v - star (B (S.mate u) (S.mate v))) / 2 =
      ⟪u, (Complex.I * (c.hbar : ℂ)) • rareReturn_ordered_physicalOpeningShell S c cut D n v⟫_ℂ := by
  intro s ℓ K P A B
  let T := rareReturn_ordered_physicalOpeningShell S c cut D n
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  have hA (x y : H.E) (hx : S.wave 1 x =ᵐ[volume] 0)
      (hy : isScalarSingleWave (S.wave 1 y)) :
      A x y = z * ⟪x,T y⟫_ℂ := by
    have hPoint (g : Rotation) :
        P ((wickVertexDyadic_physicalRotation S g).symm x)
          ((wickVertexDyadic_physicalRotation S g).symm y) = z * ⟪x,T y⟫_ℂ := by
      rw [show P ((wickVertexDyadic_physicalRotation S g).symm x)
        ((wickVertexDyadic_physicalRotation S g).symm y) =
          P (wickVertexDyadic_physicalRotation S g⁻¹ x)
            (wickVertexDyadic_physicalRotation S g⁻¹ y) by
              simp only [wickVertexDyadic_physicalRotation_symm]]
      let V := wickVertexDyadic_physicalRotation S g⁻¹
      have hP : P (V x) (V y) = ⟪V x,z • T (V y)⟫_ℂ :=
        rareReturn_closingSingle_cartesianHermitian_matrix S c cut D n R hR hStage _ _
          (rotation_no_single S _ hx) (rotation_scalar S _ hy)
      rw [hP, inner_smul_right, openingPair_rotate S c cut D n g⁻¹, V.inner_map_map]
    have hInt := integral_congr_ae (ae_of_all rotationHaar hPoint)
    change A x y = (∫ _ : Rotation, z * ⟪x,T y⟫_ℂ ∂rotationHaar) at hInt
    simpa using hInt
  have hB (x y : H.E) (hx : S.wave 1 x =ᵐ[volume] 0)
      (hy : isScalarSingleWave (S.wave 1 y)) :
      B x y = z * ⟪x,T y⟫_ℂ := by
    change (A x y + A (S.sign x) (S.sign y))/2 = _
    rw [hA x y hx hy, hA (S.sign x) (S.sign y) (sign_no_single S hx) (sign_scalar S hy),
      openingPair_sign S c cut D n, S.sign.inner_map_map]
    ring
  rw [hB u v hu hv, hB (S.mate u) (S.mate v) (mate_no_single S hu) (mate_scalar S hv),
    openingPair_mate S c cut D n, S.anti, inner_smul_right]
  change (z * ⟪u,T v⟫_ℂ - conj (z * conj ⟪u,T v⟫_ℂ))/2 = z * ⟪u,T v⟫_ℂ
  simp only [z, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem energyPair_no_single (S : Sectors H) (c : Constants) (B : ℝ) (u : H.E) :
    S.wave 1 ((S.fock c.hbar).energy.P (Iic B) (countNumberSector S 2 u)) =ᵐ[volume] 0 := by
  let P := countNumberSector S 2
  let A := ShellObservable.charge c.hbar
  have hQ := A.spectral_event S (Prod.fst ⁻¹' Iic B) (measurable_fst measurableSet_Iic) 1 (P u)
  have hP := ShellObservable.number.spectral_event S {(2 : ℝ)} (measurableSet_singleton _) 1 u
  filter_upwards [hQ, hP] with k hk h
  have hp : S.wave 1 (P u) k = 0 := by
    simpa [P, countNumberSector, ShellObservable.number] using h
  change S.wave 1 ((A.spectral S).P (Prod.fst ⁻¹' Iic B) (P u)) k = 0
  rw [hk, hp, ite_self]

/-- The literal matched projected dyad acts by the signed canonical opening
on the closing scalar single, with an energy window containing its two
daughter momenta. -/
theorem rareReturn_closingSingle_matchedShell {N : ℕ} (C : WickVertexCubeFamily N)
    (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (hℓ : 1 ≤ gapStageWidth D (cutDyad D.first n))
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)))
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) →
        ∃! t, t ∈ I ∧ k ∈ t.region)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    (hCap : ∀ a, cap < a → F a = 0) (hF₀ : F 0 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {B : ℝ} (hB : 2*c.hbar/(cutDyad D.first n) ≤ B)
    (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R D.rho
      (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) I S cap F B u v)
    (a : H.E) (ha : ∀ m, m ≠ 1 → S.wave m a =ᵐ[volume] 0)
    (haScalar : isScalarSingleWave (S.wave 1 a))
    (haFixed : (S.fock c.hbar).energy.P (Iic B) a = a) :
    let s := cutDyad D.first n
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    M a = (Complex.I * (c.hbar : ℂ)) • rareReturn_ordered_physicalOpeningShell S c cut D n a := by
  intro s M
  let ℓ := gapStageWidth D s
  let Q := (S.fock c.hbar).energy.P (Iic B)
  let T := rareReturn_ordered_physicalOpeningShell S c cut D n
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  have hs : 0 < s := cutDyad_pos _ _
  have hB₀ : 0 ≤ B := (div_nonneg (mul_nonneg (by norm_num) c.quantum.le) hs.le).trans hB
  have hρ : ContDiff ℝ ∞ D.rho := contDiff_infty.mpr D.smooth
  have hρ₀ (t : ℝ) (ht : t ≤ 1/4) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).1.not_ge ht
  have hρ₁ (t : ℝ) (ht : 1 ≤ t) : D.rho t = 0 := by
    by_contra h
    exact (D.support (subset_tsupport _ (Function.mem_support.mpr h))).2.not_ge ht
  have hPure (m : ℕ) (hm : m ≠ 2) : S.wave m (z • T a) =ᵐ[volume] 0 := by
    filter_upwards [S.wave_smul m z (T a),
      (rareReturn_ordered_physicalOpeningShell_wave S c cut D n a).2 m hm] with k hk hz
    change S.wave m (T a) k = 0 at hz
    rw [hk, Pi.smul_apply, hz, smul_zero]
    rfl
  apply rareReturn_closingSingle_projectedShell_of_pairMatrix C c R D.rho s ℓ I S cap F B
    (C₁/s) (C₂/s^2) U hU ha hPure
  intro u
  have hMatrix := rareReturn_closingSingle_projectedShell_matrix C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S cap F hF hCap hF₀ hC₁ hC₂ hB₀ U hU a u ha
  dsimp only at hMatrix
  rw [haFixed] at hMatrix
  refine hMatrix.trans ((cartesianOpening_average S c cut D n R hR hStage _ _
    (energyPair_no_single S c B u) haScalar).trans ?_)
  have hAdj : Q.adjoint = Q := (S.fock c.hbar).energy.symm (Iic B) measurableSet_Iic
  have hFix : Q (T a) = T a := openingPair_energyFixed S c cut D n hB a
  change ⟪Q (countNumberSector S 2 u),z • T a⟫_ℂ = _
  calc
    _ = ⟪countNumberSector S 2 u, Q.adjoint (z • T a)⟫_ℂ :=
      (Q.adjoint_inner_right _ _).symm
    _ = _ := by rw [hAdj, map_smul, hFix]

end QG.Scalar.Fields
