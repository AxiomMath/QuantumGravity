import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellFamily
import QG.Scalar.BlackHoles.Binding.MovingFibres.RecoilRead

/-! The normalized filling and hard profiles give the complementary
isometry and the full canonical fibre embedding. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.ReserveFibre QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (shape)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding.MovingComplement

open MovingHardSpinProfiles HardFibreProduct
open private productClass productClass_ae productClass_inner
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
open private kernel kernel_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreProduct
open private HardFibreDensity.Patch.hardCut from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

abbrev Index (N : ℕ) := {i : Internal // i.allowed N}

/-- The sector filling wave read in the full occupation measure. -/
def fillingWave (fill : ∀ l, ℕ → Sector l) (i : ℕ) (q : Occupation) : ℂ :=
  fill q.1 i q.2.1 q.2.2

/-- Exact occupation-space input for the normalized filling waves. -/
structure Filling (N : ℕ) (fill : ∀ l, ℕ → Sector l) where
  memLp : ∀ i : Fin N, MemLp (fillingWave fill i) 2 occupationMeasure
  orthonormal : Orthonormal ℂ (fun i : Fin N => (memLp i).toLp (fillingWave fill i))

/-- Pointwise support inside a fixed recoil cut. -/
def FillingSupported (c : Constants) (d : ℝ) (p : Space3) (N : ℕ)
    (fill : ∀ l, ℕ → Sector l) : Prop :=
  ∀ (i : Fin N) (q : Occupation), fillingWave fill i q ≠ 0 → q ∈ recoilCut c d p

private def digit {N : ℕ} (i : Index N) : Fin N := ⟨i.1.1, i.2.1⟩

private def magnetic {N : ℕ} (i : Index N) : MovingSpin.Weight (2 * i.1.2.2.1) :=
  ⟨i.1.2.2.2, i.2.2⟩

private abbrev patch (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :=
  MovingHardGeometry.densityPatch c (n := m + 1) hn

private abbrev profiles (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :=
  (HardCellFamily.packed c hn (MovingHardQuotient.bands hn)).weights.signedBands

private local instance referenceFinite (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :
    IsFiniteMeasure (MovingHardQuotient.reference c hn) := by
  let _ := MovingHardQuotient.reference_probability c hn
  infer_instance

private def restrictedFilling {c : Constants} {d : ℝ} {p : Space3} {N : ℕ}
    {fill : ∀ l, ℕ → Sector l} (F : Filling N fill) (i : Fin N) :
    Lp ℂ 2 (occupationMeasure.restrict (recoilCut c d p)) :=
  ((F.memLp i).restrict _).toLp (fillingWave fill i)

private theorem restrictedFilling_ae {c : Constants} {d : ℝ} {p : Space3} {N : ℕ}
    {fill : ∀ l, ℕ → Sector l} (F : Filling N fill) (i : Fin N) :
    restrictedFilling (c := c) (d := d) (p := p) F i =ᵐ[occupationMeasure.restrict (recoilCut c d p)]
      fillingWave fill i :=
  ((F.memLp i).restrict _).coeFn_toLp

private theorem inner_toLp {μ : Measure Occupation} {f g : Occupation → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ q, conj (f q) * g q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with q hq hq'
  simp only [hq, hq', RCLike.inner_apply']

/-- Construct the filling input directly from its exact occupation Gram integral. -/
theorem Filling.ofInner {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (hL : ∀ i : Fin N, MemLp (fillingWave fill i) 2 occupationMeasure)
    (hG : ∀ i j : Fin N,
      (∫ q, conj (fillingWave fill i q) * fillingWave fill j q ∂occupationMeasure) =
        if i = j then 1 else 0) : Filling N fill where
  memLp := hL
  orthonormal := orthonormal_iff_ite.mpr fun i j => (inner_toLp (hL i) (hL j)).trans (hG i j)

private theorem restrictedFilling_inner {c : Constants} {d : ℝ} {p : Space3} {N : ℕ}
    {fill : ∀ l, ℕ → Sector l} (F : Filling N fill)
    (hF : FillingSupported c d p N fill) (i j : Fin N) :
    ⟪restrictedFilling (c := c) (d := d) (p := p) F i, restrictedFilling F j⟫_ℂ =
      if i = j then 1 else 0 := by
  have hgram := (orthonormal_iff_ite.mp F.orthonormal) i j
  rw [inner_toLp] at hgram
  rw [restrictedFilling, restrictedFilling, inner_toLp, ← integral_indicator (recoilCut_measurable c d p)]
  rw [← hgram]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  by_cases hq : q ∈ recoilCut c d p
  · rw [indicator_of_mem hq]
  · rw [indicator_of_notMem hq]
    simp [not_ne_iff.mp (mt (hF i q) hq)]

private def productProfile (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (i : Index N) :
    Lp ℂ 2 (shapeFillingMeasure (patch c hn) d p) :=
  productClass ((profiles c hn).vector s i.1.2.1 i.1.2.2.1 (magnetic i))
    (restrictedFilling F (digit i))

private theorem productProfile_ae (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (i : Index N) :
    productProfile c hn s d p F i =ᵐ[shapeFillingMeasure (patch c hn) d p] fun z =>
      (profiles c hn).hard s i.1.2.1 i.1.2.2.1 i.1.2.2.2 z.1 * fillingWave fill i.1.1 z.2 := by
  let v := (profiles c hn).vector s i.1.2.1 i.1.2.2.1 (magnetic i)
  let w := restrictedFilling (c := c) (d := d) (p := p) F (digit i)
  have hv := (profiles c hn).vector_read s i.1.2.1 i.1.2.2.1 (magnetic i)
  have hw := restrictedFilling_ae (c := c) (d := d) (p := p) F (digit i)
  filter_upwards [productClass_ae v w, Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hw] with z hz hzv hzw
  change productClass v w z = _
  rw [hz]
  change v z.1 * w z.2 = _
  rw [show v z.1 = _ from hzv, show w z.2 = _ from hzw]
  exact congrArg (fun x => x * fillingWave fill i.1.1 z.2)
    (((profiles c hn).hard_fin s i.1.2.1 i.1.2.2.1 (magnetic i) z.1).symm)

private theorem productProfile_orthonormal (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (hF : FillingSupported c d p N fill) :
    Orthonormal ℂ (productProfile c hn s d p F) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hp := productClass_inner
    ((profiles c hn).vector s i.1.2.1 i.1.2.2.1 (magnetic i))
    ((profiles c hn).vector s j.1.2.1 j.1.2.2.1 (magnetic j))
    (restrictedFilling (c := c) (d := d) (p := p) F (digit i))
    (restrictedFilling (c := c) (d := d) (p := p) F (digit j))
  change ⟪productProfile c hn s d p F i, productProfile c hn s d p F j⟫_ℂ = _ at hp
  rw [hp, SignedBands.vector_inner, restrictedFilling_inner F hF]
  by_cases h : i = j
  · subst j
    simp
  · rw [ite_eq_right h]
    by_cases hd : digit i = digit j
    · rw [ite_eq_left hd, mul_one]
      apply ite_eq_right
      rintro ⟨hq, hJ, hm⟩
      exact h (Subtype.ext (Prod.ext (congrArg Fin.val hd)
        (Prod.ext (Prod.mk.inj hq).1 (Prod.ext hJ hm))))
    · rw [ite_eq_right hd, mul_zero]

/-- The actual isometric product profile of one frozen internal label. -/
def recoilProfile (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (i : Index N) :
    Lp ℂ 2 ((patch c hn).hardMeasure.recoiling d p) :=
  recoilRead (patch c hn) d p (productProfile c hn s d p F i)

/-- The entire complementary family is orthonormal on the physical recoil fibre. -/
theorem recoilProfile_orthonormal (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (hF : FillingSupported c d p N fill) :
    Orthonormal ℂ (recoilProfile c hn s d p F) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [recoilProfile, recoilProfile, LinearIsometry.inner_map_map]
  exact orthonormal_iff_ite.mp (productProfile_orthonormal c hn s d p F hF) i j

theorem recoilProfile_ae (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (i : Index N) :
    recoilProfile c hn s d p F i =ᵐ[(patch c hn).hardMeasure.recoiling d p] fun z =>
      ((patch c hn).halfDensity z.1 : ℂ) * fillingWave fill i.1.1 z.2 *
        (profiles c hn).hard s i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape z.1) := by
  filter_upwards [recoilRead_ae (patch c hn) d p (productProfile c hn s d p F i)
    (productProfile_ae c hn s d p F i)] with z hz
  simpa only [recoilProfile, ← mul_assoc, mul_right_comm] using hz

private theorem recoiling_energy (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (d : ℝ) (p : Space3) :
    ∀ᵐ z ∂(patch c hn).hardMeasure.recoiling d p, Body.energy c z.1 = d := by
  have hmeas : Measurable fun k : Shell (m + 2) => Body.energy c k :=
    measurable_fst.comp (vacancyTotals_measurable c _)
  rw [ae_iff]
  change occupationMeasure.bind (kernel c (m + 1) d p)
    {z | ¬ Body.energy c z.1 = d} = 0
  have hs : MeasurableSet {z : Shell (m + 2) × Occupation | ¬ Body.energy c z.1 = d} :=
    (measurableSet_eq_fun (hmeas.comp measurable_fst) measurable_const).compl
  rw [Measure.bind_apply hs (kernel_measurable c (m + 1) d p).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine ae_of_all _ fun q => ?_
  change Measure.map (fun k : Shell (m + 2) => (k, q))
    (vacancyMovingFibre c (d, p - remainderMomentum c q)) _ = 0
  have hpair : Measurable (fun k : Shell (m + 2) => (k, q)) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_apply hpair hs]
  exact ae_iff.mp (((patch c hn).hardMeasure.totals
    (d, p - remainderMomentum c q)).mono fun _ hk => hk.1)

private theorem recoilProfile_cut (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (s : Bool) (d : ℝ) (p : Space3) {N : ℕ} {fill : ∀ l, ℕ → Sector l}
    (F : Filling N fill) (i : Index N) (shapeOK : Shell (m + 2) → Prop)
    (hShape : ∀ {y}, y ∈ MovingHardGeometry.patch (m + 2) → shapeOK y) :
    recoilProfile c hn s d p F i =ᵐ[(patch c hn).hardMeasure.recoiling d p] fun z =>
      if shapeOK (shape z.1) ∧
          (∀ k, frequency c (z.1 k) / d ∈ Ioo (1/10 : ℝ) (15/100)) ∧
          ‖Body.momentum c z.1‖ < d / 100 then
        ((patch c hn).halfDensity z.1 : ℂ) * fillingWave fill i.1.1 z.2 *
          (profiles c hn).hard s i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape z.1)
      else 0 := by
  filter_upwards [recoilProfile_ae c hn s d p F i, recoiling_energy c hn d p] with z hz hd
  rw [hz]
  by_cases hk : z.1 ∈ HardFibreDensity.Patch.hardCut (patch c hn)
  · have hlegs := (patch c hn).legs z.1 hk.1 hk.2
    rw [hd] at hlegs
    have hcone := hk.2
    change ‖Body.momentum c z.1‖ < Body.energy c z.1 / 100 at hcone
    rw [hd] at hcone
    rw [ite_eq_left ⟨hShape hk.1, hlegs, hcone⟩]
  · rw [HardFibreDensity.Patch.halfDensity, indicator_of_notMem hk]
    simp

/-- The concrete signed hard profile in the sector prescribed by the cell. -/
def hard (c : Constants) (a : Cell) (q J m : ℕ) : Shell a.hardCount → ℂ :=
  match a with
  | ⟨_, sign, false, _⟩ => (profiles c (m := 7) (Or.inr rfl)).hard sign q J m
  | ⟨_, sign, true, _⟩ => (profiles c (m := 6) (Or.inl rfl)).hard sign q J m

theorem hard_measurable (c : Constants) (a : Cell) (q J m : ℕ) :
    Measurable (hard c a q J m) := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact (profiles c (m := 7) (Or.inr rfl)).hard_measurable s q J m
    · exact (profiles c (m := 6) (Or.inl rfl)).hard_measurable s q J m

theorem hard_rotate (c : Constants) (a : Cell) (g : Rotation) (q J m : ℕ)
    (y : Shell a.hardCount) (hm : m < 2 * J + 1) :
    hard c a q J m (fun j => g.momentum (y j)) =
      ∑ l : Fin (2 * J + 1), (if a.positive then spinEntry g J m l else conj (spinEntry g J m l)) *
        hard c a q J l y := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact (profiles c (m := 7) (Or.inr rfl)).hard_rotate s g q J m y hm
    · exact (profiles c (m := 6) (Or.inl rfl)).hard_rotate s g q J m y hm

theorem hard_perm (c : Constants) (a : Cell) (q J m : ℕ)
    (π : Equiv.Perm (Fin a.hardCount)) (y : Shell a.hardCount) :
    hard c a q J m (y ∘ π) = hard c a q J m y := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact (profiles c (m := 7) (Or.inr rfl)).hard_perm s q J m π y
    · exact (profiles c (m := 6) (Or.inl rfl)).hard_perm s q J m π y

theorem hard_mate (c : Constants) (a : Cell) (q J m : ℕ) (y : Shell a.hardCount) :
    hard c a.mate q J m (-y) = conj (hard c a q J m y) := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact (profiles c (m := 7) (Or.inr rfl)).hard_mate s q J m y
    · exact (profiles c (m := 6) (Or.inl rfl)).hard_mate s q J m y

private def basisProfile (c : Constants) (a : Cell) (d : ℝ) (p : Space3)
    {N : ℕ} {fill : ∀ l, ℕ → Sector l} (F : Filling N fill) (i : Index N) :
    Lp ℂ 2 ((MovingHardGeometry.hardMeasure c a).recoiling d p) := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact recoilProfile c (m := 7) (Or.inr rfl) s d p F i
    · exact recoilProfile c (m := 6) (Or.inl rfl) s d p F i

private theorem basisProfile_orthonormal (c : Constants) (a : Cell) (d : ℝ) (p : Space3)
    {N : ℕ} {fill : ∀ l, ℕ → Sector l} (F : Filling N fill)
    (hF : FillingSupported c d p N fill) :
    Orthonormal ℂ (basisProfile c a d p F) := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact recoilProfile_orthonormal c (m := 7) (Or.inr rfl) s d p F hF
    · exact recoilProfile_orthonormal c (m := 6) (Or.inl rfl) s d p F hF

private theorem basisProfile_read (c : Constants) (a : Cell) (d : ℝ) (p : Space3)
    {N : ℕ} {fill : ∀ l, ℕ → Sector l} (F : Filling N fill) (i : Index N) :
    basisProfile c a d p F i =ᵐ[(MovingHardGeometry.hardMeasure c a).recoiling d p] fun q =>
      if hardShape (a := a) (shape q.1) ∧
          (∀ k, frequency c (q.1 k) / d ∈ Ioo (1/10 : ℝ) (15/100)) ∧
          ‖Body.momentum c q.1‖ < d / 100 then
        ((MovingHardGeometry.hardMeasure c a).halfDensity q.1 : ℂ) *
          fill q.2.1 i.1.1 q.2.2.1 q.2.2.2 *
          hard c a i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)
      else 0 := by
  cases a with
  | mk j s parity k =>
    cases parity
    · exact recoilProfile_cut c (m := 7) (Or.inr rfl) s d p F i
        (hardShape (a := ⟨j, s, false, k⟩))
        (fun {y} hy => MovingHardGeometry.patch_hardShape (a := ⟨j, s, false, k⟩) (y := y) hy)
    · exact recoilProfile_cut c (m := 6) (Or.inl rfl) s d p F i
        (hardShape (a := ⟨j, s, true, k⟩))
        (fun {y} hy => MovingHardGeometry.patch_hardShape (a := ⟨j, s, true, k⟩) (y := y) hy)

/-- The frozen full travelling fibre embedding with the actual complementary waves. -/
def fibre {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
    (X : ProductCoordinates x first a) (d : ℝ) (p : Space3)
    {fill : ∀ l, ℕ → Sector l} (F : Filling X.digits fill)
    (hF : FillingSupported c d p X.digits fill) :
    FibreEmbedding X (MovingHardGeometry.hardMeasure c a) d p :=
  MovingFibreEmbedding.fibre (MovingFibreEmbedding.complementRead
    (basisProfile_orthonormal c a d p F hF))

/-- The canonical complementary basis read on the physical measure. -/
theorem complementRead {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
    (X : ProductCoordinates x first a) (d : ℝ) (p : Space3)
    {fill : ∀ l, ℕ → Sector l} (F : Filling X.digits fill)
    (hF : FillingSupported c d p X.digits fill) (i : Index X.digits) :
    ∀ᵐ q ∂(MovingHardGeometry.hardMeasure c a).recoiling d p,
      let K := fibre X d p F hF
      K.remainingRead (K.complement (X.basis i)) q =
        if hardShape (a := a) (shape q.1) ∧
            (∀ k, frequency c (q.1 k) / d ∈ Ioo (1/10 : ℝ) (15/100)) ∧
            ‖Body.momentum c q.1‖ < d / 100 then
          ((MovingHardGeometry.hardMeasure c a).halfDensity q.1 : ℂ) *
            fill q.2.1 i.1.1 q.2.2.1 q.2.2.2 *
            hard c a i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)
        else 0 := by
  dsimp only
  change (fun q => MovingFibreEmbedding.complementRead
    (basisProfile_orthonormal c a d p F hF) (X.basis i) q) =ᵐ[_] _
  rw [MovingFibreEmbedding.complementRead_basis]
  exact basisProfile_read c a d p F i

/-- The same basis read before displaying the support tests. This form is
jointly measurable using the actual filling and hard profile functions. -/
theorem complementRead_raw {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
    (X : ProductCoordinates x first a) (d : ℝ) (p : Space3)
    {fill : ∀ l, ℕ → Sector l} (F : Filling X.digits fill)
    (hF : FillingSupported c d p X.digits fill) (i : Index X.digits) :
    ∀ᵐ q ∂(MovingHardGeometry.hardMeasure c a).recoiling d p,
      let K := fibre X d p F hF
      K.remainingRead (K.complement (X.basis i)) q =
        ((MovingHardGeometry.hardMeasure c a).halfDensity q.1 : ℂ) *
          fillingWave fill i.1.1 q.2 * hard c a i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1) := by
  dsimp only
  change (fun q => MovingFibreEmbedding.complementRead
    (basisProfile_orthonormal c a d p F hF) (X.basis i) q) =ᵐ[_] _
  rw [MovingFibreEmbedding.complementRead_basis]
  cases a with
  | mk j s parity k =>
    cases parity
    · exact recoilProfile_ae c (m := 7) (Or.inr rfl) s d p F i
    · exact recoilProfile_ae c (m := 6) (Or.inl rfl) s d p F i

end QG.Scalar.Binding.MovingComplement
