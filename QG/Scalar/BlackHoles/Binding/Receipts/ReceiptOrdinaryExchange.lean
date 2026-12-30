import QG.ScalarModel.BlackHoles.Harvest
import QG.Canonical.InstalledSupply
import QG.Scalar.BlackHoles.Binding.Receipts.AxialStandardFrame
import QG.Scalar.BlackHoles.Binding.Receipts.FreshNumber
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! The ordinary receipt exchange on the entire field and equipment carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Binding.ReceiptOrdinaryExchange

open ScalarModel ScalarModel.BH ScalarModel.BH.Body QG.Boson QG.Recognition QG.Witness
open private occupationCoefficient finiteOccupation_hasSum finiteOccupation_separating
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private pair_sum from QG.Scalar.BlackHoles.Binding.Receipts.AxialStandardFrame
open private pair_total_of_total from QG.Scalar.BlackHoles.Binding.Receipts.FreshNumber
open private coherent_inner coherent_total from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister

section Memory

variable {n : ℕ} {K : Hilbert}

/-- The Hermitian pairing of the finite packet coordinates. -/
def coordinatePairing (z w : Fin n → ℂ) : ℂ := ∑ i, conj (z i) * w i

private theorem dot_add_left (a z w : Fin n → ℂ) : coordinatePairing (a + z) w = coordinatePairing a w + coordinatePairing z w := by
  simp only [coordinatePairing, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem dot_add_right (a z w : Fin n → ℂ) : coordinatePairing a (z + w) = coordinatePairing a z + coordinatePairing a w := by
  simp only [coordinatePairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_conj (z w : Fin n → ℂ) : conj (coordinatePairing z w) = coordinatePairing w z := by
  simp only [coordinatePairing, map_sum, map_mul, Complex.conj_conj, mul_comm]

private abbrev OccupationSpace (n : ℕ) := lp (fun _ : Fin n → ℕ => ℂ) 2

private def occupationVector (z : Fin n → ℂ) : OccupationSpace n :=
  ⟨fun a => ∏ i, occupationCoefficient (z i) (a i), memℓp_gen (by
    have hh : HasSum (fun a : Fin n → ℕ => conj (∏ i, occupationCoefficient (z i) (a i)) *
        (∏ i, occupationCoefficient (z i) (a i))) (Complex.exp (coordinatePairing z z)) := by
      apply (finiteOccupation_hasSum z z).congr_fun
      intro a
      rw [map_prod, Finset.prod_mul_distrib]
    have h := Complex.reCLM.hasSum hh
    simpa only [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      ENNReal.toReal_ofNat, Real.rpow_two] using h.summable)⟩

private theorem occupationVector_inner (z w : Fin n → ℂ) :
    ⟪occupationVector z, occupationVector w⟫_ℂ = Complex.exp (coordinatePairing z w) := by
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  apply (finiteOccupation_hasSum z w).congr_fun
  intro a
  change ⟪(∏ i, occupationCoefficient (z i) (a i)),
      (∏ i, occupationCoefficient (w i) (a i))⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm, map_prod, Finset.prod_mul_distrib]

variable (b : HilbertBasis (Fin n → ℕ) ℂ K.E)

/-- The unnormalized exponential vector of the equipment occupation basis. -/
def memoryCoherent (z : Fin n → ℂ) : K.E := b.repr.symm (occupationVector z)

theorem memoryCoherent_coefficient (z : Fin n → ℂ) (a : Fin n → ℕ) :
    ⟪b a, memoryCoherent b z⟫_ℂ = ∏ i, z i ^ a i / Real.sqrt (a i).factorial := by
  rw [← b.repr_apply_apply, memoryCoherent, b.repr.apply_symm_apply]
  rfl

/-- The canonical stored blank is the zero-occupation basis column. -/
theorem memoryCoherent_vacuum : memoryCoherent b 0 = b 0 := by
  apply b.repr.injective
  apply lp.ext
  funext a
  rw [b.repr_apply_apply, b.repr_apply_apply, memoryCoherent_coefficient,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases ha : a = 0
  · subst a
    simp
  · rw [ite_eq_right ha]
    have h : ∃ i, a i ≠ 0 := by
      by_contra! hh
      exact ha (funext hh)
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

/-- These coefficients determine an equipment vector in the full
occupation basis. -/
theorem memoryCoherent_unique (z : Fin n → ℂ) (v : K.E)
    (h : ∀ a, ⟪b a, v⟫_ℂ = ∏ i, z i ^ a i / Real.sqrt (a i).factorial) :
    v = memoryCoherent b z := by
  apply b.repr.injective
  apply lp.ext
  funext a
  rw [b.repr_apply_apply, b.repr_apply_apply, h, memoryCoherent_coefficient]

private theorem memoryCoherent_inner (z w : Fin n → ℂ) :
    ⟪memoryCoherent b z, memoryCoherent b w⟫_ℂ = Complex.exp (coordinatePairing z w) := by
  simpa only [memoryCoherent, b.repr.symm.inner_map_map] using occupationVector_inner z w

private theorem memoryCoherent_total : Total (memoryCoherent b) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  have hz (z : Fin n → ℂ) : ⟪a, memoryCoherent b z⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have he := (Submodule.mem_orthogonal _ _).mp ha (memoryCoherent b z)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self z)))
    rw [he, map_zero]
  have h (z : Fin n → ℂ) : HasSum (fun m : Fin n → ℕ =>
      conj (b.repr a m) * ∏ i, occupationCoefficient (z i) (m i)) 0 := by
    have hs := lp.hasSum_inner (𝕜 := ℂ) (b.repr a) (occupationVector z)
    have he : ⟪b.repr a, occupationVector z⟫_ℂ = 0 := by
      rw [← b.repr.apply_symm_apply (occupationVector z), b.repr.inner_map_map]
      exact hz z
    rw [he] at hs
    exact hs.congr_fun (fun _ => by rw [RCLike.inner_apply, mul_comm]; rfl)
  apply b.repr.injective
  rw [map_zero]
  apply lp.ext
  funext m
  have hm := congrFun (finiteOccupation_separating (fun m => conj (b.repr a m)) h) m
  change conj (b.repr a m) = (0 : ℂ) at hm
  change b.repr a m = (0 : ℂ)
  simpa only [map_zero, Complex.conj_conj] using congrArg conj hm

private def memoryShiftCoeff (a z : Fin n → ℂ) : ℂ :=
  Complex.exp (-coordinatePairing a a / 2 - coordinatePairing a z)

private theorem memoryDisplacement_exists (a : Fin n → ℂ) :
    ∃ U : Unitary K K, ∀ z, U (memoryCoherent b z) =
      memoryShiftCoeff a z • memoryCoherent b (a + z) := by
  let g := fun z => memoryShiftCoeff a z • memoryCoherent b (a + z)
  have hg : Total g := by
    rw [totalSpan]
    apply ((totalSpan _).mp (memoryCoherent_total b)).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    have he : a + (z - a) = z := by abel
    have h := Submodule.smul_mem (Submodule.span ℂ (Set.range g))
      (memoryShiftCoeff a (z - a))⁻¹ (Submodule.subset_span (Set.mem_range_self (z - a)))
    change memoryCoherent b z ∈ Submodule.span ℂ (Set.range g)
    simpa only [g, he, smul_smul,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul, memoryShiftCoeff] using h
  apply totalEquiv (memoryCoherent_total b) hg
  ext z w
  rw [Matrix.gram_apply, Matrix.gram_apply, memoryCoherent_inner]
  change Complex.exp (coordinatePairing z w) =
    ⟪memoryShiftCoeff a z • memoryCoherent b (a + z),
      memoryShiftCoeff a w • memoryCoherent b (a + w)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, memoryCoherent_inner]
  simp only [memoryShiftCoeff, ← Complex.exp_conj, ← Complex.exp_add, map_sub, map_div₀,
    map_neg, map_ofNat, dot_conj, dot_add_left, dot_add_right]
  congr 1
  ring

/-- The Weyl displacement on the full equipment carrier associated to
its occupation basis. -/
def memoryDisplacement (a : Fin n → ℂ) : Unitary K K :=
  (memoryDisplacement_exists b a).choose

theorem memoryDisplacement_coherent (a z : Fin n → ℂ) :
    memoryDisplacement b a (memoryCoherent b z) =
      Complex.exp (-coordinatePairing a a / 2 - coordinatePairing a z) • memoryCoherent b (a + z) :=
  (memoryDisplacement_exists b a).choose_spec z

/-- Matrix coefficients against every occupation column, with the exact
Weyl phase and unnormalized exponential convention. -/
theorem memoryDisplacement_coefficient (a z : Fin n → ℂ) (m : Fin n → ℕ) :
    ⟪b m, memoryDisplacement b a (memoryCoherent b z)⟫_ℂ =
      Complex.exp (-coordinatePairing a a / 2 - coordinatePairing a z) *
        ∏ i, (a i + z i) ^ m i / Real.sqrt (m i).factorial := by
  rw [memoryDisplacement_coherent, inner_smul_right, memoryCoherent_coefficient]
  rfl

end Memory

section Replacement

variable {n : ℕ} (u : Fin n → Amp)

private def coordinates (f : Amp) (i : Fin n) : ℂ := pairAmp (u i) f

private def packetSum (z : Fin n → ℂ) : Amp := ∑ i, z i • u i

private def residual (f : Amp) : Amp := f - packetSum u (coordinates u f)

private def replace (f : Amp) (z : Fin n → ℂ) : Amp := residual u f + packetSum u z

private theorem replace_eq (f : Amp) (z : Fin n → ℂ) :
    replace u f z = f + ∑ i, (z i - pairAmp (u i) f) • u i := by
  simp only [replace, residual, packetSum, sub_smul, Finset.sum_sub_distrib, coordinates]
  abel

variable (hu : ∀ i, Amplitude (u i))
  (hg : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

include hu in
private theorem packetSum_valid (z : Fin n → ℂ) : Amplitude (packetSum u z) :=
  (pair_sum Finset.univ zero_amplitude _ (fun i => amplitude_smul (z i) (hu i))).1

include hu in
private theorem pair_packetSum_right {f : Amp} (hf : Amplitude f) (z : Fin n → ℂ) :
    pairAmp f (packetSum u z) = ∑ i, z i * pairAmp f (u i) := by
  rw [packetSum, (pair_sum Finset.univ hf _ (fun i => amplitude_smul (z i) (hu i))).2]
  simp only [pair_smul_right]

include hu in
private theorem pair_packetSum_left {f : Amp} (hf : Amplitude f) (z : Fin n → ℂ) :
    pairAmp (packetSum u z) f = coordinatePairing z (coordinates u f) := by
  rw [← pair_conj, pair_packetSum_right u hu hf, map_sum]
  simp only [coordinatePairing, coordinates, map_mul, pair_conj]

include hu hg in
private theorem packetSum_coordinates (z : Fin n → ℂ) :
    coordinates u (packetSum u z) = z := by
  funext i
  simp [coordinates, pair_packetSum_right u hu (hu i), hg, mul_ite]

include hu in
private theorem residual_valid {f : Amp} (hf : Amplitude f) : Amplitude (residual u f) := by
  rw [residual, sub_eq_add_neg]
  exact amplitude_add hf (amplitude_neg (packetSum_valid u hu _))

include hu in
private theorem replace_valid {f : Amp} (hf : Amplitude f) (z : Fin n → ℂ) :
    Amplitude (replace u f z) :=
  amplitude_add (residual_valid u hu hf) (packetSum_valid u hu z)

include hu hg in
private theorem residual_coordinates {f : Amp} (hf : Amplitude f) :
    coordinates u (residual u f) = 0 := by
  funext i
  rw [coordinates, residual, sub_eq_add_neg, pair_add_right hf
    (amplitude_neg (packetSum_valid u hu _)) (hu i)]
  have hp := congrFun (packetSum_coordinates u hu hg (coordinates u f)) i
  rw [show -(packetSum u (coordinates u f)) = (-1 : ℂ) • packetSum u (coordinates u f) by simp,
    pair_smul_right]
  change pairAmp (u i) f + -1 * coordinates u (packetSum u (coordinates u f)) i = 0
  rw [hp]
  simp [coordinates]

include hu hg in
private theorem replace_coordinates {f : Amp} (hf : Amplitude f) (z : Fin n → ℂ) :
    coordinates u (replace u f z) = z := by
  funext i
  rw [coordinates, replace, pair_add_right (residual_valid u hu hf) (packetSum_valid u hu z) (hu i)]
  change coordinates u (residual u f) i + coordinates u (packetSum u z) i = z i
  rw [residual_coordinates u hu hg hf, packetSum_coordinates u hu hg z]
  simp

private theorem replace_self (f : Amp) : replace u f (coordinates u f) = f := by
  simp only [replace, residual, sub_add_cancel]

include hu hg in
private theorem replace_twice {f : Amp} (hf : Amplitude f) (z : Fin n → ℂ) :
    replace u (replace u f z) (coordinates u f) = f := by
  have h : residual u (replace u f z) = residual u f := by
    unfold residual
    rw [replace_coordinates u hu hg hf, replace, add_sub_cancel_right]
    rfl
  change residual u (replace u f z) + packetSum u (coordinates u f) = f
  rw [h, residual, sub_add_cancel]

include hu hg in
private theorem replace_pair {f g : Amp} (hf : Amplitude f) (hgg : Amplitude g)
    (z w : Fin n → ℂ) :
    pairAmp (replace u f z) (replace u g w) = pairAmp (residual u f) (residual u g) + coordinatePairing z w := by
  have hr : ∀ i, pairAmp (residual u f) (u i) = 0 := fun i => by
    rw [← pair_conj]
    change conj (coordinates u (residual u f) i) = 0
    rw [residual_coordinates u hu hg hf]
    simp
  have hres : pairAmp (residual u f) (replace u g w) =
      pairAmp (residual u f) (residual u g) := by
    unfold replace
    rw [pair_add_right (residual_valid u hu hgg) (packetSum_valid u hu w) (residual_valid u hu hf),
      pair_packetSum_right u hu (residual_valid u hu hf)]
    simp [hr]
  change pairAmp (residual u f + packetSum u z) (replace u g w) = _
  rw [pair_add_left (residual_valid u hu hf) (packetSum_valid u hu z) (replace_valid u hu hgg w),
    hres, pair_packetSum_left u hu (replace_valid u hu hgg w), replace_coordinates u hu hg hgg]

private theorem packetSum_add (a z : Fin n → ℂ) :
    packetSum u (a + z) = packetSum u a + packetSum u z := by
  simp only [packetSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

include hu hg in
private theorem coordinates_add_packets {f : Amp} (hf : Amplitude f) (a : Fin n → ℂ) :
    coordinates u (packetSum u a + f) = a + coordinates u f := by
  funext i
  change pairAmp (u i) (packetSum u a + f) = a i + coordinates u f i
  rw [pair_add_right (packetSum_valid u hu a) hf (hu i)]
  change coordinates u (packetSum u a) i + coordinates u f i = _
  rw [packetSum_coordinates u hu hg a]

include hu hg in
private theorem replace_add_packets {f : Amp} (hf : Amplitude f) (a z : Fin n → ℂ) :
    replace u (packetSum u a + f) z = replace u f z := by
  simp only [replace, residual, coordinates_add_packets u hu hg hf, packetSum_add]
  abel

private theorem packetSum_single (i : Fin n) (a : ℂ) :
    packetSum u (Pi.single i a) = a • u i := by
  rw [packetSum, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j hj hij
    rw [Pi.single_eq_of_ne hij, zero_smul]
  · simp

end Replacement

section Exchange

variable {c : Constants} {x : Realized c} {K L : Hilbert} {n : ℕ}
  (J : Split x.H K L) (b : HilbertBasis (Fin n → ℕ) ℂ K.E)
  (u : Fin n → Amp) (hu : ∀ i, Amplitude (u i))
  (hg : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

private def column (p : ValidAmp × (Fin n → ℂ)) : L.E :=
  J.pair (x.J (x.F.expVec p.1)) (memoryCoherent b p.2)

private def exchangeLabel (p : ValidAmp × (Fin n → ℂ)) : ValidAmp × (Fin n → ℂ) :=
  (⟨replace u p.1 p.2, replace_valid u hu p.1.property p.2⟩, coordinates u p.1)

include hu hg in
private theorem exchangeLabel_involutive : Function.Involutive (exchangeLabel u hu) := by
  intro p
  apply Prod.ext
  · exact Subtype.ext (replace_twice u hu hg p.1.property p.2)
  · exact replace_coordinates u hu hg p.1.property p.2

private theorem mapped_total {A C : Hilbert} {ι : Type} (U : Unitary A C)
    {e : ι → A.E} (he : Total e) : Total (U ∘ e) := by
  have hmap : ⇑(Finsupp.linearCombination ℂ (U ∘ e)) =
      U ∘ Finsupp.linearCombination ℂ e := by
    funext f
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, map_sum, map_smul]
  rw [Total, hmap]
  exact U.surjective.denseRange.comp he U.continuous

set_option maxHeartbeats 800000 in
private theorem column_total : Total (column (x := x) J b) := by
  let e : ValidAmp → x.H.E := fun f => x.F.expVec f
  let g : ValidAmp → x.H.E := x.J ∘ e
  let m : (Fin n → ℂ) → K.E := memoryCoherent b
  have he : Total e := coherent_total x
  have hg : Total g := mapped_total x.J he
  have hm : Total m := memoryCoherent_total b
  change Total (fun p : ValidAmp × (Fin n → ℂ) => J.pair (g p.1) (m p.2))
  exact @pair_total_of_total x.H K L ValidAmp (Fin n → ℂ) J g m hg hm

include hu hg in
private theorem column_gram :
    Matrix.gram ℂ (column (x := x) J b) = Matrix.gram ℂ (column (x := x) J b ∘ exchangeLabel u hu) := by
  ext p q
  simp only [Matrix.gram_apply, column, Function.comp_apply, J.inner, x.J.inner_map_map, exchangeLabel]
  rw [coherent_inner x p.1.property q.1.property,
    coherent_inner x (replace_valid u hu p.1.property p.2) (replace_valid u hu q.1.property q.2),
    memoryCoherent_inner, memoryCoherent_inner, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h := replace_pair u hu hg p.1.property q.1.property (coordinates u p.1) (coordinates u q.1)
  rw [replace_self, replace_self] at h
  rw [h, replace_pair u hu hg p.1.property q.1.property p.2 q.2]
  ring

include hu hg in
/-- The exact ordinary exchange exists on the entire tensor product. -/
theorem exists_exchange :
    ∃ W : Unitary L L, ∀ f, Amplitude f → ∀ z,
      let h := fun i => pairAmp (u i) f
      let restore := f + ∑ i, (z i - h i) • u i
      W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)) =
        J.pair (x.J (x.F.expVec restore)) (memoryCoherent b h) := by
  have hSurj := (exchangeLabel_involutive u hu hg).surjective
  have hTotal : Total (column (x := x) J b ∘ exchangeLabel u hu) := by
    rw [totalSpan, Set.range_comp, hSurj.range_eq, Set.image_univ]
    exact (totalSpan _).mp (column_total (x := x) J b)
  obtain ⟨W, hW⟩ := totalEquiv (column_total (x := x) J b) hTotal (column_gram (x := x) J b u hu hg)
  refine ⟨W, fun f hf z => ?_⟩
  have he := hW (⟨f, hf⟩, z)
  change W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)) =
    J.pair (x.J (x.F.expVec (f + ∑ i, (z i - pairAmp (u i) f) • u i)))
      (memoryCoherent b (coordinates u f))
  simpa only [column, Function.comp_apply, exchangeLabel, Subtype.coe_mk, replace_eq] using he

/-- Ordinary field displacement transported by the actual field identification. -/
def fieldDisplacement (x : Realized c) (f : Amp) : Unitary x.H x.H :=
  (x.J.symm.trans (x.F.D f)).trans x.J

private theorem fieldDisplacement_apply (f g : Amp) :
    fieldDisplacement x f (x.J (x.F.expVec g)) = x.J (x.F.D f (x.F.expVec g)) := by
  simp [fieldDisplacement]

include hu hg in
/-- The full tensor unitary carries each ordinary field Weyl displacement
in the packet span to the corresponding displacement of the equipment. -/
theorem exchange_displacement (W : Unitary L L)
    (hW : ∀ f, Amplitude f → ∀ z,
      let h := fun i => pairAmp (u i) f
      let restore := f + ∑ i, (z i - h i) • u i
      W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)) =
        J.pair (x.J (x.F.expVec restore)) (memoryCoherent b h))
    (a : Fin n → ℂ) :
    (unitaryOp W).comp (J.left.pull (unitaryOp (fieldDisplacement x (packetSum u a)))) =
      (J.right.pull (unitaryOp (memoryDisplacement b a))).comp (unitaryOp W) := by
  have hex (f : Amp) (hf : Amplitude f) (z : Fin n → ℂ) :
      W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)) =
        J.pair (x.J (x.F.expVec (replace u f z))) (memoryCoherent b (coordinates u f)) := by
    rw [replace_eq]
    exact hW f hf z
  have hs (s : ℂ) (f : x.H.E) (m : K.E) :
      J.pair (s • f) m = s • J.pair f m :=
    (pairWith J m).map_smul s f
  have ht (s : ℂ) (f : x.H.E) (m : K.E) :
      J.pair f (s • m) = s • J.pair f m :=
    (pairWith (QG.Scalar.Records.swapLegs J) f).map_smul s m
  apply onTotal (column_total (x := x) J b)
  rintro ⟨f, z⟩
  have hf := f.property
  let g := packetSum u a
  have hgValid := packetSum_valid u hu a
  change W (J.left.pull (unitaryOp (fieldDisplacement x g))
    (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z))) =
    J.right.pull (unitaryOp (memoryDisplacement b a))
      (W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)))
  rw [J.first]
  change W (J.pair (fieldDisplacement x g (x.J (x.F.expVec f))) (memoryCoherent b z)) = _
  rw [fieldDisplacement_apply, x.F.ordinary g f hgValid hf, map_smul, hs, map_smul,
    hex (g + f) (amplitude_add hgValid hf) z, hex f hf z, J.second]
  change _ = J.pair _ (memoryDisplacement b a (memoryCoherent b (coordinates u f)))
  rw [memoryDisplacement_coherent, ht]
  unfold g
  rw [replace_add_packets u hu hg hf, coordinates_add_packets u hu hg hf,
    pair_packetSum_left u hu hf, pair_packetSum_left u hu hgValid, packetSum_coordinates u hu hg]

include hu hg in
/-- Equality for the individual packet's shift in each canonical quadrature,
with the equipment displacement supported on that same occupation index. -/
theorem exchange_packet_quadratures (W : Unitary L L)
    (hW : ∀ f, Amplitude f → ∀ z,
      let h := fun i => pairAmp (u i) f
      let restore := f + ∑ i, (z i - h i) • u i
      W (J.pair (x.J (x.F.expVec f)) (memoryCoherent b z)) =
        J.pair (x.J (x.F.expVec restore)) (memoryCoherent b h))
    (i : Fin n) (p : Bool) (t : ℝ) :
    let phase : ℂ := if p then -(Real.sqrt 2 : ℂ)⁻¹ else Complex.I / Real.sqrt 2
    let axis := if p then Canonical.InstalledSupply.modeP (u i)
      else Canonical.InstalledSupply.modeQ (u i)
    (unitaryOp W).comp (J.left.pull (unitaryOp (fieldDisplacement x (t • axis)))) =
      (J.right.pull (unitaryOp (memoryDisplacement b (Pi.single i ((t : ℂ) * phase))))).comp
        (unitaryOp W) := by
  dsimp only
  let phase : ℂ := if p then -(Real.sqrt 2 : ℂ)⁻¹ else Complex.I / Real.sqrt 2
  have haxis : (if p then Canonical.InstalledSupply.modeP (u i)
      else Canonical.InstalledSupply.modeQ (u i)) = phase • u i := by
    cases p <;> rfl
  rw [haxis, ← Complex.coe_smul, smul_smul]
  have h := exchange_displacement J b u hu hg W hW (Pi.single i ((t : ℂ) * phase))
  rw [packetSum_single] at h
  exact h

end Exchange

end QG.Scalar.Binding.ReceiptOrdinaryExchange
