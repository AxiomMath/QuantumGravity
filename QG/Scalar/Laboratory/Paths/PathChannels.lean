import QG.Scalar.Laboratory.Paths.PathTrials
import QG.Witness.Split
import QG.Witness.Processing

/-! Normal physical and ideal path channels on one split. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.PathChannels
open QG.ScalarModel QG.Canonical QG.Recognition QG.Witness
open QG.ScalarModel.Paths hiding flight reading
open QG.Canonical.Paths (flight reading)
open QG.Scalar.Laboratory.PathTrials

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L} {Y : Hilbert}

private theorem ket_entry {ι : Type} [Fintype ι] (i j : ι) :
    ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 := by
  simp only [ket, EuclideanSpace.basisFun_inner]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private def column (z : Path → Y.E) : Between Input Y :=
  ∑ i, outer (z i) (ket i)

private theorem column_apply (z : Path → Y.E) (v : Input.E) :
    column z v = ∑ i, v i • z i := by
  simp only [column, sum_apply, outer, InnerProductSpace.rankOne_apply, ket,
    EuclideanSpace.basisFun_inner]

private theorem column_ket (z : Path → Y.E) (i : Path) : column z (ket i) = z i := by
  rw [column_apply]
  simp [ket, EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_smul]

private theorem ket_repr (v : Input.E) : (∑ i : Path, v i • ket i) = v := by
  simpa only [ket, EuclideanSpace.basisFun_inner] using
    (EuclideanSpace.basisFun Path ℂ).sum_repr' v

private theorem weighted_inner (z u : Path → Y.E) (v w : Input.E) :
    ⟪∑ i, v i • z i, ∑ j, w j • u j⟫_ℂ =
      ∑ i, ∑ j, (conj (v i) * w j) * ⟪z i, u j⟫_ℂ := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact normalization of the all-flag Gram matrix in the reached blank. -/
def Normalized (s : Canonical.Paths.Stored w R L) (h : Path → Test) (wait : ℝ) : Prop :=
  ∀ i j : Path, (∑ a : Outcome, s.blank.read ((flight s h wait i a).adjoint *
    flight s h wait j a)) = ⟪ket i, ket j⟫_ℂ

/-- One vector column for each blank-density vector, retaining every outcome. -/
def flightColumn (ports : Split Out s.H Y) (h : Path → Test) (wait : ℝ)
    (n : ℕ) : Between Input Y :=
  column fun i => ∑ a : Outcome, ports.pair (ket a) (flight s h wait i a (s.blank.vec n))

private theorem flightColumn_entries (ports : Split Out s.H Y) (h : Path → Test) (wait : ℝ)
    (A : Op Out) (C : Op s.H) (i j : Path) :
    HasSum (fun n => ⟪flightColumn ports h wait n (ket i),
      (ports.left.pull A * ports.right.pull C) (flightColumn ports h wait n (ket j))⟫_ℂ)
      (∑ a, ∑ d, ⟪ket a, A (ket d)⟫_ℂ *
        s.blank.read ((flight s h wait i a).adjoint * C * flight s h wait j d)) := by
  have hs := hasSum_sum (s := Finset.univ) fun a _ =>
    hasSum_sum (s := Finset.univ) fun d _ =>
      (readSum s.blank ((flight s h wait i a).adjoint * C * flight s h wait j d)).mul_left
        ⟪ket a, A (ket d)⟫_ℂ
  apply hs.congr_fun
  intro n
  have hk (p : Path) : flightColumn ports h wait n (ket p) =
      ∑ a, ports.pair (ket a) (flight s h wait p a (s.blank.vec n)) := column_ket _ p
  simp only [hk, map_sum, sum_inner, inner_sum, mul_apply_eq_comp,
    ports.first, ports.second, ports.inner, ContinuousLinearMap.adjoint_inner_right]
  rw [Finset.sum_comm]

private theorem flightColumn_identity (ports : Split Out s.H Y) (h : Path → Test) (wait : ℝ)
    (i j : Path) :
    HasSum (fun n => ⟪flightColumn ports h wait n (ket i),
      flightColumn ports h wait n (ket j)⟫_ℂ)
      (∑ a : Outcome, s.blank.read ((flight s h wait i a).adjoint * flight s h wait j a)) := by
  have hs := flightColumn_entries ports h wait 1 1 i j
  simp only [ports.left.total, ports.right.total, mul_one, one_apply_eq_self,
    ket, EuclideanSpace.basisFun_inner] at hs
  simpa [ket, EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_mul] using hs

/-- The complete matrix law and unitality force the same exact Gram. -/
theorem normalized_of_flightLaw {ports : Split Out s.H Y} {actual : Pull Input Y}
    {h : Path → Test} {wait : ℝ} (physical : FlightLaw ports actual h wait)
    (ha : IsChannel actual) : Normalized s h wait := by
  obtain ⟨V, hV⟩ := ha
  have hone : actual 1 = 1 := (hV 1).trans V.total
  intro i j
  have hp := physical 1 1 i j
  simp only [ports.left.total, ports.right.total, hone, one_apply_eq_self, mul_one, ket,
    EuclideanSpace.basisFun_inner] at hp
  rw [ket_entry i j]
  by_cases hij : i = j <;>
    simpa [EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_mul, hij] using hp.symm

/-- At the normalized Gram, the Kraus column retains the input norm
after summing over the actual density vectors. -/
theorem flightColumn_mass (ports : Split Out s.H Y) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) (v : Input.E) :
    HasSum (fun n => ‖flightColumn ports h wait n v‖ ^ 2) (‖v‖ ^ 2) := by
  have hentry (i j : Path) :
      HasSum (fun n => ⟪flightColumn ports h wait n (ket i),
        flightColumn ports h wait n (ket j)⟫_ℂ) ⟪ket i, ket j⟫_ℂ := by
    rw [← hn i j]
    exact flightColumn_identity ports h wait i j
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => (hentry i j).mul_left (conj (v i) * v j)
  have he : (∑ i, ∑ j, (conj (v i) * v j) * ⟪ket i, ket j⟫_ℂ) = ⟪v, v⟫_ℂ := by
    rw [← weighted_inner, ket_repr]
  rw [he] at hs
  have hg : HasSum (fun n => ⟪flightColumn ports h wait n v,
      flightColumn ports h wait n v⟫_ℂ) ⟪v, v⟫_ℂ := by
    apply hs.congr_fun
    intro n
    have hcol : (∑ i : Path, v i • flightColumn ports h wait n (ket i)) =
        flightColumn ports h wait n v := by
      simp only [← map_smul, ← map_sum]
      exact congrArg (flightColumn ports h wait n) (ket_repr v)
    rw [← weighted_inner, hcol]
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]
    using Complex.hasSum_re hg

private def flightStack (ports : Split Out s.H Y) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) : Input.E →L[ℂ] Idle Y ℕ :=
  stack (flightColumn ports h wait) (fun v => (flightColumn_mass ports hn v).summable)
    (fun v => (flightColumn_mass ports hn v).tsum_eq.le)

/-- The concrete column isometry with the density index as idle. -/
def flightIsometry (ports : Split Out s.H Y) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) : Iso Input (joint Y ℕ) :=
  { (flightStack ports hn).toLinearMap with
    norm_map' := fun v => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (idleSquare (flightStack ports hn v)).unique (flightColumn_mass ports hn v) }

/-- The normal channel obtained by discarding only the density index,
with all physical and erasure outputs retained. -/
def flightChannel (ports : Split Out s.H Y) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) : Channel Input Y where
  toOperation := dilation (flightStack ports hn)
    (stackBound _ _ _)
  total := by
    apply operatorDiag
    intro v
    apply (dilatedPair (flightStack ports hn) 1 v v).unique
    change HasSum (fun n => ⟪flightColumn ports h wait n v,
      (1 : Op Y) (flightColumn ports h wait n v)⟫_ℂ) ⟪v, (1 : Op Input) v⟫_ℂ
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    exact Complex.hasSum_ofReal.mpr (flightColumn_mass ports hn v)

theorem flight_channel_law (ports : Split Out s.H Y) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) : FlightLaw ports (flightChannel ports hn).pull h wait := by
  intro A C i j
  exact (dilatedPair (flightStack ports hn) _ (ket i) (ket j)).unique
    (flightColumn_entries ports h wait A C i j)

private theorem target_orthonormal (τ : ℝ) :
    Orthonormal ℂ (target x l r τ) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have he : (some i.1, some i.2) = (some j.1, some j.2) ↔ i = j := by
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    simp
  simp only [target, inner_smul_left, inner_smul_right, ket, EuclideanSpace.basisFun_inner]
  simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, he, mul_ite, mul_zero]
  split
  · rename_i hij
    subst j
    rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, forwardNorm]
    norm_num
  · simp

/-- The ideal signed phase map into the passing subspace of the same port. -/
def targetIsometry (x : Realized c) (l : Paths.Layout) (r τ : ℝ) : Iso Input Out :=
  { (column (target x l r τ)).toLinearMap with
    norm_map' := fun v => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have he : ⟪column (target x l r τ) v, column (target x l r τ) v⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [column_apply, weighted_inner]
        conv_rhs => rw [← ket_repr v, weighted_inner]
        congr 1
        funext i
        congr 1
        funext j
        rw [orthonormal_iff_ite.mp (target_orthonormal (x := x) (l := l) (r := r) τ), ket_entry]
        split <;> simp_all
      change ‖column (target x l r τ) v‖ ^ 2 = ‖v‖ ^ 2
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow] at he
      exact_mod_cast he }

theorem target_isometry_ket (τ : ℝ) (i : Path) :
    targetIsometry x l r τ (ket i) = target x l r τ i :=
  column_ket _ i

/-- Prepare the same retained blank after the ideal signed phase map. -/
def targetChannel (ports : Split Out s.H Y) (τ : ℝ) : Channel Input Y :=
  process (partialExpectation ports s.blank) (targetIsometry x l r τ)

theorem target_channel_law (ports : Split Out s.H Y) (τ : ℝ) :
    TargetLaw ports (targetChannel ports τ).pull τ := by
  intro A C i j
  simp only [targetChannel, process, ContinuousLinearMap.comp_apply, (blankFresh ports s.blank).2 A C]
  rw [sandwichEntry]
  change ⟪targetIsometry x l r τ (ket i),
    (s.blank.read C • A) (targetIsometry x l r τ (ket j))⟫_ℂ = _
  rw [target_isometry_ket, target_isometry_ket, smul_apply, inner_smul_right, mul_comm]

/-- The two normalized channels act on one common output split. -/
theorem exists_channels (s : Canonical.Paths.Stored w R L) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) (τ : ℝ) :
    ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
      FlightLaw ports actual.pull h wait ∧ TargetLaw ports ideal.pull τ := by
  obtain ⟨Y, ⟨ports⟩⟩ := hasSplit Out s.H
  exact ⟨Y, ports, flightChannel ports hn, targetChannel ports τ,
    flight_channel_law ports hn, target_channel_law ports τ⟩

private theorem adjoint_unitary_mul {H : Hilbert} (U : Unitary H H) :
    (unitaryOp U).adjoint * unitaryOp U = 1 := by
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  exact U.symm_apply_apply

private theorem spectral_add {H : Hilbert} (M : Spectrum H) {f g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    M.bounded f + M.bounded g = M.bounded (f + g) := by
  apply operatorDiag
  intro v
  let := M.finite v
  rw [add_apply, inner_add_right, boundedDiag M hf, boundedDiag M hg, boundedDiag M (bbAdd hf hg)]
  exact (integral_add (bbInt _ hf) (bbInt _ hg)).symm

private def extractionSymbol (R : Paths.Reset l r c) (L a : ℝ) :
    Option (Fin 2) → ℝ → ℂ
  | none, z => ↑(Real.cos (a * R.α (z/L)) * Real.cos (a * R.α (z/L-1)))
  | some j, z => ↑(Real.sin (a * R.α (z/L-j.val)))

private theorem symbol_borel (R : Paths.Reset l r c) (L a : ℝ) (j : Option (Fin 2)) :
    IsBoundedBorel (extractionSymbol R L a j) := by
  have hα : Continuous R.α := (R.collar.1 0).continuous
  have harg (k : ℝ) : Continuous (fun z : ℝ => a * R.α (z/L-k)) :=
    continuous_const.mul (hα.comp ((continuous_id.div_const _).sub continuous_const))
  cases j with
  | none =>
    have hc (k : ℝ) :
        IsBoundedBorel (fun z : ℝ => (↑(Real.cos (a * R.α (z/L-k))) : ℂ)) :=
      ⟨(Complex.continuous_ofReal.comp (Real.continuous_cos.comp (harg k))).measurable,
        1, fun z => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
          Real.abs_cos_le_one (a * R.α (z/L-k))⟩
    have he : extractionSymbol R L a none = fun z : ℝ =>
        (↑(Real.cos (a * R.α (z/L))) : ℂ) * ↑(Real.cos (a * R.α (z/L-1))) := by
      funext z
      change (↑(Real.cos (a * R.α (z/L)) * Real.cos (a * R.α (z/L-1))) : ℂ) = _
      rw [Complex.ofReal_mul]
    rw [he]
    simpa only [Pi.mul_def, sub_zero] using bbMul (hc 0) (hc 1)
  | some j =>
    exact ⟨(Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (harg j.val))).measurable, 1, fun z => by
        simpa only [extractionSymbol, Complex.norm_real, Real.norm_eq_abs] using
          Real.abs_sin_le_one (a * R.α (z/L-j.val))⟩

private theorem extract_square (a b : ℝ) (side : Bool) (j : Option (Fin 2)) :
    (extract w R L a b side j).adjoint * extract w R L a b side j =
      let f := extractionSymbol R L a j
      (pathMeter w R L side).bounded (star f * f) := by
  let M := pathMeter w R L side
  let f := extractionSymbol R L a j
  have hf := symbol_borel R L a j
  let U : Unitary x.H x.H := match j with
    | none => LinearIsometryEquiv.refl ℂ x.H.E
    | some k => (pathOp (l := l) (r := r) w L b (side,k)).symm
  have hE : extract w R L a b side j = unitaryOp U * M.bounded f := by
    cases j with
    | none =>
      change (M.bounded f) = (1 : Op x.H) * M.bounded f
      exact (one_mul _).symm
    | some k => rfl
  rw [hE, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  rw [show (M.bounded f).adjoint * (unitaryOp U).adjoint * (unitaryOp U * M.bounded f) =
      (M.bounded f).adjoint * ((unitaryOp U).adjoint * unitaryOp U) * M.bounded f by
    simp only [mul_assoc], adjoint_unitary_mul, mul_one, boundedAdj M hf]
  apply ContinuousLinearMap.ext
  exact boundedMul M (bbStar hf) hf

private theorem symbol_total (R : Paths.Reset l r c) (L a : ℝ) :
    let f := extractionSymbol R L a
    star (f none) * f none + (star (f (some 0)) * f (some 0) +
      star (f (some 1)) * f (some 1)) = 1 := by
  dsimp only
  funext z
  have hs : 1/4 ≤ |z/L| ∨ 1/4 ≤ |z/L-1| := by
    by_contra! hh
    linarith [(abs_lt.mp hh.1).2, (abs_lt.mp hh.2).1]
  have hc : R.α (z/L) = 0 ∨ R.α (z/L-1) = 0 :=
    hs.imp ((R.collar.2 _).2.2) ((R.collar.2 _).2.2)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.star_apply, Pi.one_apply, extractionSymbol,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one,
    Complex.ofReal_inj]
  rcases hc with h | h
  · simp [h]
    nlinarith [Real.sin_sq_add_cos_sq (a * R.α (z/L-1))]
  · simp [h]
    nlinarith [Real.sin_sq_add_cos_sq (a * R.α (z/L))]

/-- The local readout includes an erasure flag and is trace preserving
for every export angle and inverse-shift setting. -/
theorem extract_total (a b : ℝ) (side : Bool) :
    (∑ j : Option (Fin 2), (extract w R L a b side j).adjoint * extract w R L a b side j) =
      (1 : Op x.H) := by
  let f := extractionSymbol R L a
  let M := pathMeter w R L side
  have hf (j : Option (Fin 2)) : IsBoundedBorel (star (f j) * f j) :=
    bbMul (bbStar (symbol_borel R L a j)) (symbol_borel R L a j)
  simp only [extract_square, Fintype.sum_option, Fin.sum_univ_two]
  change M.bounded (star (f none) * f none) + (M.bounded (star (f (some 0)) * f (some 0)) +
    M.bounded (star (f (some 1)) * f (some 1))) = 1
  rw [spectral_add M (hf _) (hf _), spectral_add M (hf _) (bbAdd (hf _) (hf _)),
    symbol_total R L a]
  apply ContinuousLinearMap.ext
  exact boundedOne M

/-- The product readout is complete across the two local erasure flags. -/
theorem export_total (a b : Bool → ℝ) :
    (∑ y : Outcome, (exportOp w R L a b y).adjoint * exportOp w R L a b y) = (1 : Op x.H) := by
  let F := extract w R L (a false) (b false) false
  let G := extract w R L (a true) (b true) true
  have hs : (∑ y : Outcome, (exportOp w R L a b y).adjoint * exportOp w R L a b y) =
      ∑ j, (G j).adjoint * (∑ i, (F i).adjoint * F i) * G j := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [exportOp, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      F, G, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hs, extract_total]
  simpa only [mul_one] using
    (extract_total (w := w) (R := R) (L := L) (a true) (b true) true)

private theorem split_left_mul {H K N : Hilbert} (J : Split H K N) (P Q : Op H) :
    J.left.pull (P * Q) = J.left.pull P * J.left.pull Q := by
  apply ContinuousLinearMap.ext_on J.full
  rintro _ ⟨u, v, rfl⟩
  simp only [mul_apply_eq_comp, J.first]

private theorem read_sum_ops {H : Hilbert} {ι : Type} (ρ : State H) (S : Finset ι)
    (f : ι → Op H) : ρ.read (∑ i ∈ S, f i) = ∑ i ∈ S, ρ.read (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [Density.read]
  | insert i S hi ih => simp [Finset.sum_insert hi, readAdd, ih]

/-- Export and signed wait leave the all-flag Gram equal to the exact
loaded-blank Gram. -/
theorem flight_gram_eq_load (s : Canonical.Paths.Stored w R L) (h : Path → Test)
    (wait : ℝ) (i j : Path) :
    (∑ a : Outcome, s.blank.read ((flight s h wait i a).adjoint * flight s h wait j a)) =
      s.blank.read (s.J.left.pull ((unitaryOp (load w l r L h i)).adjoint *
        unitaryOp (load w l r L h j))) := by
  let U := unitaryOp (x.wait wait)
  let V := fun i => unitaryOp (load w l r L h i)
  let E := exportOp w R L 1 1
  calc
    _ = ∑ a : Outcome, s.blank.read (s.J.left.pull
      ((V i).adjoint * U.adjoint * ((E a).adjoint * E a) * U * V j)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [flight, reading]
      rw [← pullAdjoint s.J.left.toOperation, ← split_left_mul]
      simp only [U, V, E, ← ContinuousLinearMap.star_eq_adjoint, star_mul, mul_assoc]
    _ = s.blank.read (s.J.left.pull
      ((V i).adjoint * U.adjoint * (∑ a : Outcome, (E a).adjoint * E a) * U * V j)) := by
      rw [← read_sum_ops, ← map_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      rw [show (∑ a : Outcome, (E a).adjoint * E a) = 1 from export_total 1 1,
        mul_one, mul_assoc (V i).adjoint, show U.adjoint * U = 1 from adjoint_unitary_mul _,
        mul_one]

/-- The only additional normalization test is exact orthogonality of
distinct perturbed loads in the original reached blank. The diagonal
follows from unitarity and normalization of that blank. -/
theorem normalized_iff_load_orthogonal (s : Canonical.Paths.Stored w R L)
    (h : Path → Test) (wait : ℝ) :
    Normalized s h wait ↔ ∀ i j : Path, i ≠ j →
      s.blank.read (s.J.left.pull ((unitaryOp (load w l r L h i)).adjoint *
        unitaryOp (load w l r L h j))) = 0 := by
  constructor
  · intro hn i j hij
    rw [← flight_gram_eq_load s h wait, hn i j, ket_entry, ite_eq_right hij]
  · intro hn i j
    rw [flight_gram_eq_load s h wait, ket_entry]
    by_cases hij : i = j
    · subst j
      rw [adjoint_unitary_mul, s.J.left.total, readOne, ite_eq_left rfl]
    · rw [hn i j hij, ite_eq_right hij]

/-- Existence of the exact pair of channels is equivalent to the
off-diagonal loaded-blank overlaps vanishing. -/
theorem exists_channels_iff_load_orthogonal (s : Canonical.Paths.Stored w R L)
    (h : Path → Test) (wait τ : ℝ) :
    (∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
      FlightLaw ports actual.pull h wait ∧ TargetLaw ports ideal.pull τ) ↔
      ∀ i j : Path, i ≠ j →
        s.blank.read (s.J.left.pull ((unitaryOp (load w l r L h i)).adjoint *
          unitaryOp (load w l r L h j))) = 0 := by
  rw [← normalized_iff_load_orthogonal s h wait]
  constructor
  · rintro ⟨Y, ports, actual, ideal, physical, _⟩
    exact normalized_of_flightLaw physical ⟨actual, fun _ => rfl⟩
  · intro hn
    exact exists_channels s hn τ

end QG.Scalar.Laboratory.PathChannels
