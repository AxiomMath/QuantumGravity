import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWickFourth
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWickBinomial

/-! Summation of the paired slots of the physical Wick column. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition
open Filter hiding join
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private screenAmp screenAmp_valid screenAmp_pair from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private waveMemLp_of_spin from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickCoefficients
open private wickLeftAmp_valid from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWickFourth
open private leftSlots mixedSlots from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWickBinomial
open private wickTransport from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickSector
open private screenExp_congr from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
open private enclosureExpSum_wave from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickWeyl

private def retained {u v : ℕ} (a b : Amp) : Sector (u+v) :=
  productSector (Fin.append (fun _ : Fin u => a) (fun _ : Fin v => b))

private theorem factorial_normalization (u v r : ℕ) :
    (enclosureWickWeight u v r : ℂ) /
      ((Real.sqrt (u+r).factorial : ℂ) * (Real.sqrt (v+r).factorial : ℂ)) =
    (Real.sqrt (u+v).factorial : ℂ) / ((u.factorial : ℂ) * v.factorial * r.factorial) := by
  have h₁ : 0 ≤ ((u+v).factorial : ℝ) := by positivity
  have h₂ : 0 ≤ ((u+r).factorial : ℝ) := by positivity
  rw [enclosureWickFactorial, Real.sqrt_mul (mul_nonneg h₁ h₂), Real.sqrt_mul h₁]
  push_cast
  have hn (k : ℕ) : (Real.sqrt k.factorial : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k)))
  field_simp [hn, Nat.factorial_ne_zero]

private theorem retained_join {u v : ℕ} (a b : Amp) (x : Modes u) (y : Modes v) :
    retained a b (join x y).1 (join x y).2 = enclosurePowerWave a x * enclosurePowerWave b y := by
  simp only [retained, join, enclosurePowerWave, productSector, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]

private theorem retained_conj_neg (q : dialScreen) :
    (fun k σ => conj (wickLeftAmp q k σ)) = -screenAmp q := by
  funext k σ
  simp [wickLeftAmp]

variable {ι : Type*}

private theorem pairedPoint {u v r : ℕ} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (q : ι → dialScreen)
    (p : Modes (u+v)) :
    (enclosureWickWeight u v r : ℂ) *
      enclosureWickPair (enclosureWickMixed u r s c (wickLeftAmp ∘ q) f)
        (enclosureWickMixed v r s c (screenAmp ∘ q) f) p.1 p.2 =
    ∑ i ∈ s, ∑ j ∈ s,
      (conj (c i) * c j * ((Real.sqrt (u+v).factorial : ℂ) /
        ((u.factorial : ℂ) * v.factorial)) * (pairAmp (f i) (f j) ^ r / r.factorial)) *
      retained (-screenAmp (q i)) (screenAmp (q j)) p.1 p.2 := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (joinEquiv u v).surjective p
  simp only [joinEquiv_apply]
  rw [enclosureWickPair_mixed s c _ _ f hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hw : conj (enclosurePowerWave (wickLeftAmp (q i)) x) =
      enclosurePowerWave (-screenAmp (q i)) x := by
    simp only [enclosurePowerWave, productSector, map_prod]
    apply Finset.prod_congr rfl
    intro m _
    exact congrFun (congrFun (retained_conj_neg (q i)) (x.1 m)) (x.2 m)
  simp only [Function.comp_apply, map_div₀, Complex.conj_ofReal, hw, retained_join]
  have he := factorial_normalization u v r
  calc
    _ = ((enclosureWickWeight u v r : ℂ) /
        ((Real.sqrt (u+r).factorial : ℂ) * (Real.sqrt (v+r).factorial : ℂ))) *
        (conj (c i) * c j * pairAmp (f i) (f j) ^ r *
          (enclosurePowerWave (-screenAmp (q i)) x * enclosurePowerWave (screenAmp (q j)) y)) := by ring
    _ = _ := by rw [he]; ring

private def retainedLp {u v : ℕ} (a b : Amp) : Lp ℂ 2 (dm (u+v)) :=
  sqRep (dm (u+v)) (fun p => symmetrize (retained a b) p.1 p.2)

private theorem retained_memLp {u v : ℕ} {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    MemLp (fun p : Modes (u+v) => retained a b p.1 p.2) 2 (dm (u+v)) := by
  apply waveMemLp_of_spin
  intro σ
  exact product_mem (fun j => Fin.addCases (motive := fun j =>
    Amplitude (Fin.append (fun _ : Fin u => a) (fun _ : Fin v => b) j))
    (fun i => by simpa only [Fin.append_left] using ha)
    (fun i => by simpa only [Fin.append_right] using hb) j) σ

private theorem retainedLp_coe {u v : ℕ} {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    ⇑(retainedLp (u := u) (v := v) a b) =ᵐ[dm (u+v)]
      fun p => symmetrize (retained a b) p.1 p.2 := by
  have hm := (enclosureSymmetrize_bound (retained_memLp (u := u) (v := v) ha hb)).1
  rw [retainedLp, sqRepEq hm]
  exact hm.coeFn_toLp

private def splitCoeff (u v : ℕ) : ℂ :=
  (Real.sqrt (u+v).factorial : ℂ) / ((u.factorial : ℂ) * v.factorial)

private theorem pairedSymmetrized {u v r : ℕ} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (q : ι → dialScreen)
    (p : Modes (u+v)) :
    (enclosureWickWeight u v r : ℂ) *
      symmetrize (enclosureWickPair (enclosureWickMixed u r s c (wickLeftAmp ∘ q) f)
        (enclosureWickMixed v r s c (screenAmp ∘ q) f)) p.1 p.2 =
    ∑ i ∈ s, ∑ j ∈ s,
      (conj (c i) * c j * splitCoeff u v * (pairAmp (f i) (f j) ^ r / r.factorial)) *
      symmetrize (retained (-screenAmp (q i)) (screenAmp (q j))) p.1 p.2 := by
  unfold symmetrize
  rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [pairedPoint s c f hf q (_, _), Finset.sum_div]
  conv_rhs => simp only [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro π _
  unfold splitCoeff
  ring

private theorem double_coe {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (s : Finset ι) (V : ι → ι → Lp ℂ 2 μ) (g : ι → ι → Y → ℂ)
    (hg : ∀ i ∈ s, ∀ j ∈ s, ⇑(V i j) =ᵐ[μ] g i j) :
    ⇑(∑ i ∈ s, ∑ j ∈ s, V i j) =ᵐ[μ] fun p => ∑ i ∈ s, ∑ j ∈ s, g i j p := by
  have h (i : ι) (hi : i ∈ s) : ⇑(∑ j ∈ s, V i j) =ᵐ[μ] ∑ j ∈ s, g i j :=
    (Lp.coeFn_finsetSum s _).trans (eventuallyEq_sum (hg i hi))
  refine ((Lp.coeFn_finsetSum s (fun i => ∑ j ∈ s, V i j)).trans (eventuallyEq_sum h)).trans ?_
  exact Eventually.of_forall fun p => by simp only [Finset.sum_apply]

private theorem lp_coe_smul {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (z : ℂ) (V : Lp ℂ 2 μ) {g : Y → ℂ} (h : ⇑V =ᵐ[μ] g) :
    ⇑(z • V) =ᵐ[μ] fun p => z * g p :=
  (Lp.coeFn_smul z V).trans (h.fun_comp (fun x => z * x))

set_option maxHeartbeats 800000 in
private theorem pairedLp {u v r : ℕ} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (q : ι → dialScreen) :
    enclosureWickTerm s c (wickLeftAmp ∘ q) (screenAmp ∘ q) f u v r =
      ∑ i ∈ s, ∑ j ∈ s, (pairAmp (f i) (f j) ^ r / (r.factorial : ℂ)) •
        ((conj (c i) * c j * splitCoeff u v) •
          retainedLp (u := u) (v := v) (-screenAmp (q i)) (screenAmp (q j))) := by
  let l := wickLeftAmp ∘ q
  let a := screenAmp ∘ q
  let U : Modes (u+v) → ℂ := fun p => symmetrize (enclosureWickPair
    (enclosureWickMixed u r s c l f) (enclosureWickMixed v r s c a f)) p.1 p.2
  have hl : ∀ i ∈ s, Amplitude (l i) := fun i _ => wickLeftAmp_valid (q i)
  have ha : ∀ i ∈ s, Amplitude (a i) := fun i _ => screenAmp_valid (q i)
  have hm : MemLp U 2 (dm (u+v)) := (enclosureSymmetrize_bound (enclosureWickPair_bound
    (enclosureWickMixed_memLp u r s c hl hf) (enclosureWickMixed_memLp v r s c ha hf)).1).1
  let w : ℂ := (enclosureWickWeight u v r : ℂ)
  let V : ι → ι → Lp ℂ 2 (dm (u+v)) := fun i j =>
    (pairAmp (f i) (f j) ^ r / (r.factorial : ℂ)) •
      ((conj (c i) * c j * splitCoeff u v) • retainedLp (-a i) (a j))
  change w • sqRep (dm (u+v)) U = ∑ i ∈ s, ∑ j ∈ s, V i j
  rw [sqRepEq hm]
  apply Lp.ext
  have hLeft := lp_coe_smul w _ hm.coeFn_toLp
  refine hLeft.trans ?_
  let g (i j : ι) (p : Modes (u+v)) := (pairAmp (f i) (f j) ^ r / (r.factorial : ℂ)) *
    ((conj (c i) * c j * splitCoeff u v) * symmetrize (retained (-a i) (a j)) p.1 p.2)
  have hg (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : ⇑(V i j) =ᵐ[dm (u+v)] g i j :=
    lp_coe_smul _ _ (lp_coe_smul _ _ (retainedLp_coe (amplitude_neg (ha i hi)) (ha j hj)))
  apply EventuallyEq.trans _ (double_coe s V g hg).symm
  filter_upwards [] with p
  have h := pairedSymmetrized (u := u) (v := v) (r := r) s c f hf q p
  change w * U p = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g, a, Function.comp_apply]
  ring

private theorem pairedLp_hasSum {u v : ℕ} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (q : ι → dialScreen) :
    HasSum (enclosureWickTerm s c (wickLeftAmp ∘ q) (screenAmp ∘ q) f u v)
      (∑ i ∈ s, ∑ j ∈ s, Complex.exp (pairAmp (f i) (f j)) •
        ((conj (c i) * c j * splitCoeff u v) •
          retainedLp (u := u) (v := v) (-screenAmp (q i)) (screenAmp (q j)))) := by
  have hExp (z : ℂ) : HasSum (fun r : ℕ => z ^ r / (r.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).hasSum
  have h (i j : ι) := (hExp (pairAmp (f i) (f j))).smul_const
    ((conj (c i) * c j * splitCoeff u v) •
      retainedLp (u := u) (v := v) (-screenAmp (q i)) (screenAmp (q j)))
  have hsum := hasSum_sum (s := s) fun i _ => hasSum_sum (s := s) fun j _ => h i j
  refine hsum.congr_fun ?_
  intro r
  simpa only [Finset.sum_apply] using pairedLp (u := u) (v := v) (r := r) s c f hf q

private theorem splitCoeff_choose (u v : ℕ) : splitCoeff u v =
    ((u+v).choose u : ℂ) / (Real.sqrt (u+v).factorial : ℂ) := by
  have hpos (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hS : (Real.sqrt (u+v).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hpos (u+v))).ne'
  have hFact : ((u+v).choose u : ℂ) * (u.factorial : ℂ) * v.factorial =
      ((u+v).factorial : ℂ) := by
    exact_mod_cast (show (u+v).choose u * u.factorial * v.factorial = (u+v).factorial by
      simpa only [Nat.add_comm v u, Nat.mul_right_comm _ v.factorial u.factorial] using
        Nat.add_choose_mul_factorial_mul_factorial v u)
  have hSq : (Real.sqrt (u+v).factorial : ℂ) ^ 2 = ((u+v).factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hpos (u+v)).le
  unfold splitCoeff
  have hD (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply (div_eq_div_iff (mul_ne_zero (hD u) (hD v)) hS).mpr
  rw [← pow_two, hSq, ← mul_assoc]
  exact hFact.symm

private def mergedTerm (k u : ℕ) (a b : Amp) : Lp ℂ 2 (dm k) :=
  ((k.choose u : ℂ) / (Real.sqrt k.factorial : ℂ)) • sqRep (dm k)
    (fun p => symmetrize (mixedSlots (leftSlots k u) a b) p.1 p.2)

private theorem mergedTerm_coe (k u : ℕ) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    ⇑(mergedTerm k u a b) =ᵐ[dm k] fun p =>
      ((k.choose u : ℂ) / (Real.sqrt k.factorial : ℂ)) *
        symmetrize (mixedSlots (leftSlots k u) a b) p.1 p.2 := by
  have hRaw : MemLp (fun p : Modes k => mixedSlots (leftSlots k u) a b p.1 p.2) 2 (dm k) := by
    apply waveMemLp_of_spin
    intro σ
    unfold mixedSlots
    exact product_mem (fun j => by split <;> assumption) σ
  have hm := (enclosureSymmetrize_bound hRaw).1
  rw [mergedTerm, sqRepEq hm]
  exact lp_coe_smul _ _ hm.coeFn_toLp

private theorem mergedTerm_sum (k : ℕ) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    (∑ u ∈ Finset.range (k+1), mergedTerm k u a b) =
      sqRep (dm k) (fun p => exponentialSector (a+b) k p.1 p.2) := by
  have hm := sector_memLp (exponential_valid (amplitude_add ha hb) k)
  rw [sqRepEq hm]
  apply Lp.ext
  have hLeft := (Lp.coeFn_finsetSum (Finset.range (k+1)) (fun u => mergedTerm k u a b)).trans
    (eventuallyEq_sum fun u _ => mergedTerm_coe k u ha hb)
  have h : (∑ i ∈ Finset.range (k + 1), fun p : Modes k =>
        (k.choose i : ℂ) / (Real.sqrt k.factorial : ℂ) *
          symmetrize (mixedSlots (leftSlots k i) a b) p.1 p.2) =
      (fun p => exponentialSector (a+b) k p.1 p.2) := by
    funext p
    simp only [Finset.sum_apply, exponentialSector]
    change _ = productSector (fun _ : Fin k => a+b) p.1 p.2 / _
    rw [symmetrize_coherent_add, Finset.sum_apply, Finset.sum_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h] at hLeft
  exact hLeft.trans hm.coeFn_toLp.symm

/-- Summing the contracted occupations yields the ordinary normalized
exponential wave in every fixed retained sector. -/
theorem wickSectorColumn_eq_exp (s : Finset ι) (c : ι → ℂ) (f : ι → Amp)
    (hf : ∀ i ∈ s, Amplitude (f i)) (q : ι → dialScreen) (k : ℕ) :
    enclosureWickSectorColumn s c (wickLeftAmp ∘ q) (screenAmp ∘ q) f k =
      ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j * Complex.exp (pairAmp (f i) (f j))) •
        sqRep (dm k) (fun p => exponentialSector (-screenAmp (q i)+screenAmp (q j)) k p.1 p.2) := by
  let A := Finset.HasAntidiagonal.antidiagonal k
  let z (i j : ι) := conj (c i) * c j * Complex.exp (pairAmp (f i) (f j))
  have hAttach (p : {p // p ∈ A}) :
      wickTransport p (∑' r, enclosureWickTerm s c (wickLeftAmp ∘ q) (screenAmp ∘ q)
        f p.val.1 p.val.2 r) = ∑ i ∈ s, ∑ j ∈ s, z i j •
          mergedTerm k p.val.1 (-screenAmp (q i)) (screenAmp (q j)) := by
    obtain ⟨⟨u,v⟩,hp⟩ := p
    dsimp [A] at hp
    have hk := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst k
    change (∑' r, enclosureWickTerm s c (wickLeftAmp ∘ q) (screenAmp ∘ q) f u v r) = _
    rw [(pairedLp_hasSum (u := u) (v := v) s c f hf q).tsum_eq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mergedTerm, ← splitCoeff_choose, mixedSlots_append]
    simp only [z, retainedLp, retained, smul_smul]
    congr 1
    ring
  change (∑ p ∈ A.attach, _) = _
  simp_rw [hAttach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum, Finset.sum_attach A
    (fun p => mergedTerm k p.1 (-screenAmp (q i)) (screenAmp (q j)))]
  dsimp only [A]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u _ => mergedTerm k u (-screenAmp (q i)) (screenAmp (q j))) ]
  rw [mergedTerm_sum k (amplitude_neg (screenAmp_valid (q i))) (screenAmp_valid (q j))]

private theorem screenExp_subtraction {K : Hilbert} {hbar : ℝ} (F : Fock K hbar)
    (a b : dialScreen) : screenExp F (-a+b) = F.expVec (-screenAmp a + screenAmp b) := by
  symm
  apply screenExp_congr F _ (amplitude_add (amplitude_neg (screenAmp_valid a)) (screenAmp_valid b))
  have hneg : screenAmp (-a) =ᵐ[volume] -screenAmp a := by
    change frameRep (-(a : RealFrameAmbient)) =ᵐ[volume] -frameRep (a : RealFrameAmbient)
    simpa only [neg_one_smul] using frameRep_smul (-1 : ℂ) (a : RealFrameAmbient)
  exact (hneg.symm.add EventuallyEq.rfl).trans
    (frameRep_add (-(a : RealFrameAmbient)) (b : RealFrameAmbient)).symm

/-- Full physical sector readback of the weighted product on the same
ordinary Fock carrier. -/
theorem coherentWick_sector_readback {K : Hilbert} {hbar : ℝ} (F : Fock K hbar)
    (s : Finset ι) (c : ι → ℂ) (a q : ι → dialScreen) (k : ℕ) :
    let y := ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j * Complex.exp ⟪a i,a j⟫_ℂ) •
      screenExp F (-q i + q j)
    sqRep (dm k) (fun p => F.wave k y p.1 p.2) =
      enclosureWickSectorColumn s c (wickLeftAmp ∘ q) (screenAmp ∘ q) (screenAmp ∘ a) k := by
  intro y
  let f (ij : ι × ι) := -screenAmp (q ij.1) + screenAmp (q ij.2)
  let z (ij : ι × ι) := conj (c ij.1) * c ij.2 * Complex.exp ⟪a ij.1,a ij.2⟫_ℂ
  have hf (ij : ι × ι) : Amplitude (f ij) :=
    amplitude_add (amplitude_neg (screenAmp_valid _)) (screenAmp_valid _)
  have hy : y = ∑ ij ∈ s ×ˢ s, z ij • F.expVec (f ij) := by
    simp only [y, Finset.sum_product, screenExp_subtraction, z, f]
  have hw : F.wave k y =ᵐ[volume] ∑ ij ∈ s ×ˢ s, z ij • exponentialSector (f ij) k := by
    rw [hy]
    exact enclosureExpSum_wave F _ z f (fun ij _ => hf ij) k
  have hwM : ∀ᵐ p : Modes k ∂dm k,
      F.wave k y p.1 = (∑ ij ∈ s ×ˢ s, z ij • exponentialSector (f ij) k) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hw
  rw [wickSectorColumn_eq_exp s c (screenAmp ∘ a) (fun i _ => screenAmp_valid (a i)) q k]
  have hR (i j : ι) :
      (pairAmp ((screenAmp ∘ a) i) ((screenAmp ∘ a) j)) = ⟪a i,a j⟫_ℂ :=
    screenAmp_pair (a i) (a j)
  simp_rw [hR]
  have hValid := sector_memLp (F.valid k y)
  rw [sqRepEq hValid]
  apply Lp.ext
  refine hValid.coeFn_toLp.trans ?_
  refine EventuallyEq.trans ?_ (double_coe s _ (fun i j (p : Modes k) =>
    z (i,j) * exponentialSector (f (i,j)) k p.1 p.2) ?_).symm
  · filter_upwards [hwM] with p hp
    have he := congrFun hp p.2
    simpa only [Finset.sum_product, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
  · intro i _ j _
    have h := sector_memLp (exponential_valid (hf (i,j)) k)
    change ⇑(z (i,j) • sqRep (dm k) (fun p => exponentialSector (f (i,j)) k p.1 p.2)) =ᵐ[dm k] _
    rw [sqRepEq h]
    exact lp_coe_smul _ _ h.coeFn_toLp

open QG.Spectral QG.ScalarModel.Null QG.Canonical.Null

/-- The physical fourth-root estimate with the two weighted columns on
one original enlarged commutant, for every finite Weyl sum. -/
theorem physical_enlarged_WickFourth {τ : Type} [Fintype τ] {c₀ : Constants} {x : Realized c₀}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R)
    (c : τ → ℂ) (a : τ → dialScreen)
    (ha : ∀ i, a i ∈ (physical_enlargedStandard B t R hR).toClosedSubmodule.symplComp) :
    ∃ (KR : Spectrum areaEnclosureScreenHilbert) (q r : τ → dialScreen),
      let D := ∑ i, c i • screenCoherentWeyl x.F (a i)
      let y := ∑ i, ∑ j,
        (conj (c i) * c j * Complex.exp ⟪a i,a j⟫_ℂ) • screenExp x.F (-q i + q j)
      let w := ∑ i, c i • screenExp x.F ((Real.sqrt 3 : ℂ) • r i)
      (D.adjoint (D x.F.o),y) ∈ coherentWeightGraph x.F (KR.mult (enclosureExpSymbol (1 / 4))) ∧
      (D x.F.o,w) ∈ coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ∧
      ‖y‖ ≤ ‖w‖ ^ 2 := by
  obtain ⟨KR,q,r,hy,hw,hBound⟩ := physical_enlarged_WickFourth_of_expansion B t R hR c a ha
  exact ⟨KR,q,r,hy,hw,hBound (coherentWick_sector_readback x.F Finset.univ c a q)⟩

end QG.Scalar.Laboratory.Enlargement
