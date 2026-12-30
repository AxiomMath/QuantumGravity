import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBalancedTrace
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

/-! Balanced occupations on the original realized Fock space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Microscopic (visitSectors visitOccupationVector visitOccupationVector_coherent visitOccupationVector_inner)
open QG.Scalar.Records (packetSynthesis packetSynthesis_basis)
open scoped Classical ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Binding.PressureFillingPhysicalBalanced

open PressureFillingBalancedTrace PressureFillingNeutralSpectral
open private restLorentz actualSectors boost_eq translation_apply charges_bounded_eq from
  QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private InnerSpace InnerSpace.E tensorPower tensorMap tensorPoint_inner
  occupationTensor tensorMap_occupationTensor occupationTensor_inner coefficientSpace
  amplitudeSpace from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private occupationList occupationWave occupationNormalization occupationWave_representatives from
  QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

/-- The one-particle amplitude of the original translation followed by rotation. -/
def motionAmp (c : Constants) (q : VacancySO3 × Space3) (f : Amp) : Amp :=
  transformAmp (restLorentz q.1) (spaceAmp ((-c.length) • q.2) f)

theorem motionAmp_valid {c : Constants} (q : VacancySO3 × Space3) {f : Amp}
    (hf : Amplitude f) : Amplitude (motionAmp c q f) :=
  transform_valid _ (space_valid _ hf)

theorem motionAmp_pair {c : Constants} (q : VacancySO3 × Space3) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (motionAmp c q f) (motionAmp c q g) = pairAmp f g :=
  (transform_pair _ (space_valid _ hf) (space_valid _ hg)).trans (space_pair _ _ _)

private theorem rotationAmp_mate (g : VacancySO3) (f : Amp) :
    transformAmp (restLorentz g) (realMate f) =
      realMate (transformAmp (restLorentz g) f) := by
  let R := spatial g
  have hinv (p : Space3) : ((restLorentz g).L.symm (nullVec p)).2 = R.symm p := rfl
  have hscreen (p : Space3) (j : Axis) :
      screenMap (restLorentz g) (-p) j = screenMap (restLorentz g) p j := by
    have h (v : Space3) : screenMap (restLorentz g) v j =
        R (axis j) - (v j / ‖v‖ ^ 2) • R v := by
      unfold screenMap
      change R (axis j - (v j / ‖v‖ ^ 2) • v) - (0 / ‖v‖) • R v = _
      rw [zero_div, zero_smul, sub_zero, map_sub, map_smul]
    rw [h, h, norm_neg, map_neg, PiLp.neg_apply, neg_div, neg_smul, smul_neg, neg_neg]
  funext p i
  rcases i with ⟨i, j⟩ | ⟨⟩ <;>
    simp only [realMate, transformAmp, hinv, map_neg, norm_neg, hscreen, map_mul, map_sum,
      Complex.conj_ofReal]

/-- The actual one-particle motion commutes with the conjugating momentum mate. -/
theorem motionAmp_mate {c : Constants} (q : VacancySO3 × Space3) (f : Amp) :
    motionAmp c q (realMate f) = realMate (motionAmp c q f) := by
  unfold motionAmp
  rw [← space_mate, rotationAmp_mate]

private theorem motionAmp_congr {c : Constants} (q : VacancySO3 × Space3) {f g : Amp}
    (h : f =ᵐ[volume] g) : motionAmp c q f =ᵐ[volume] motionAmp c q g := by
  have hR := (spatial q.1).symm.measurePreserving.quasiMeasurePreserving
  filter_upwards [hR.ae h] with p hp
  have hinv : ((restLorentz q.1).L.symm (nullVec p)).2 = (spatial q.1).symm p := rfl
  funext i
  rcases i with ⟨i, j⟩ | ⟨⟩ <;> simp only [motionAmp, transformAmp, hinv, spaceAmp, hp]

private theorem motionAmp_onto {c : Constants} (q : VacancySO3 × Space3) {f : Amp}
    (hf : Amplitude f) : ∃ g, Amplitude g ∧ motionAmp c q g =ᵐ[volume] f := by
  obtain ⟨g, hg, h⟩ := transform_onto (restLorentz q.1) hf
  exact ⟨spaceAmp (-((-c.length) • q.2)) g, space_valid _ hg,
    (by simpa only [motionAmp, space_inverse] using h)⟩

private theorem motion_coherent {c : Constants} (x : Realized c) (q : VacancySO3 × Space3)
    {f : Amp} (hf : Amplitude f) :
    rotation x q.1 (translation x q.2 ((visitSectors x).expVec f)) =
      (visitSectors x).expVec (motionAmp c q f) := by
  let S := actualSectors x
  have ht (v : x.H.E) : translation x q.2 v =
      (freeOrbit (S.fock c.hbar) c.quantum).V (0, (-c.length) • q.2) v := by
    rw [translation_apply, (freeOrbit _ c.quantum).spectral, charges_bounded_eq x (charBB _ _)]
  change rotation x q.1 (translation x q.2 (S.expVec f)) = S.expVec (motionAmp c q f)
  rw [ht, S.onSpace c.quantum _ hf, PressureFillingNeutralSpectral.rotation, boost_eq x]
  exact S.helicity _ _ (space_valid _ hf)

private theorem pairAmp_congr_right (a : Amp) {f g : Amp} (h : f =ᵐ[volume] g) :
    pairAmp a f = pairAmp a g :=
  integral_congr_ae (h.mono fun _ hk => by dsimp only; rw [hk])

/-- The ordinary realized rotation and translation propagate every sorted
occupation by applying the actual amplitude motion to each occupied leg. -/
theorem motion_occupation {c : Constants} (x : Realized c) (q : VacancySO3 × Space3)
    {κ : Type} [DecidableEq κ] (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (a : κ →₀ ℕ) :
    let S := visitSectors x
    let g := motionAmp c q ∘ e
    let hg (i : κ) := motionAmp_valid (c := c) q (he i)
    let hgo (i j : κ) := (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j)
    rotation x q.1 (translation x q.2 (visitOccupationVector S e he ho a)) =
      visitOccupationVector S g hg hgo a := by
  let S := visitSectors x
  let g := motionAmp c q ∘ e
  let hg (i : κ) := motionAmp_valid (c := c) q (he i)
  let hgo (i j : κ) := (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j)
  change rotation x q.1 (translation x q.2 (visitOccupationVector S e he ho a)) =
    visitOccupationVector S g hg hgo a
  apply eqByTotal S.total
  rintro ⟨f, hf⟩
  obtain ⟨b, hb, hbf⟩ := motionAmp_onto (c := c) q hf
  have hcoh : rotation x q.1 (translation x q.2 (S.expVec b)) = S.expVec f :=
    (motion_coherent x q hb).trans (S.expVec_congr (motionAmp_valid (c := c) q hb) hf hbf)
  change ⟪S.expVec f, rotation x q.1 (translation x q.2 (visitOccupationVector S e he ho a))⟫_ℂ =
    ⟪S.expVec f, visitOccupationVector S g hg hgo a⟫_ℂ
  rw [← hcoh, (rotation x q.1).inner_map_map, (translation x q.2).inner_map_map,
    hcoh, visitOccupationVector_coherent S e he ho b hb,
    visitOccupationVector_coherent S g hg hgo f hf]
  congr 2
  funext i
  exact ((pairAmp_congr_right (g i) hbf).symm.trans (motionAmp_pair (c := c) q (he i) hb)).symm

private theorem occupation_single_wave {c : Constants} (x : Realized c)
    {α : Type} [DecidableEq α] (e : α → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i : α) :
    let S := visitSectors x
    let v := visitOccupationVector S e he ho (Finsupp.single i 1)
    (S.wave 1 v =ᵐ[volume] productSector (fun _ : Fin 1 => e i)) ∧
      ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0 := by
  let S := visitSectors x
  let a := Finsupp.single i 1
  have hlist : occupationList a = [i] := by
    simp [occupationList, a, Finsupp.toMultiset_single]
  have h := occupationWave_representatives S e he ho a
  constructor
  · have hh := h.1
    have hn : (occupationList a).length = 1 := by rw [hlist]; rfl
    have hnorm : occupationNormalization a = 1 := by
      simp [occupationNormalization, hn, a, Finsupp.prod_single_index]
    have hw : ∀ j : Fin (occupationList a).length, (occupationList a).get j = i := by
      intro j
      generalize hl : occupationList a = l at j ⊢
      rw [hlist] at hl
      subst l
      have hj : j = 0 := by
        apply Fin.ext
        have hj := j.isLt
        change j.val < 1 at hj
        change j.val = 0
        omega
      subst j
      rfl
    simp only [occupationWave, hnorm, one_smul, hw] at hh
    rw [hn] at hh
    have hs (u : Sector 1) : symmetrize u = u := by
      funext k σ
      have hterm (p : Equiv.Perm (Fin 1)) : u (k ∘ p) (σ ∘ p) = u k σ := by
        have hp : p = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
        rw [hp]
        rfl
      simp only [symmetrize, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Nat.factorial_one, one_nsmul, Nat.cast_one, div_one]
    exact hh.trans (Filter.Eventually.of_forall fun k => congrFun (hs _) k)
  · intro m hm
    apply h.2 m
    simpa only [hlist, List.length_singleton] using hm

/-- The installed one-particle Hilbert isometry can be identified with the
degree-one occupation by its actual one-sector wave and vanishing other sectors. -/
theorem occupation_single_eq {c : Constants} (x : Realized c)
    {α : Type} [DecidableEq α] (e : α → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i : α)
    (v : x.H.E) (h1 : x.F.wave 1 v =ᵐ[volume] productSector (fun _ : Fin 1 => e i))
    (hzero : ∀ m, m ≠ 1 → x.F.wave m v =ᵐ[volume] 0) :
    visitOccupationVector (visitSectors x) e he ho (Finsupp.single i 1) = v := by
  obtain ⟨hw, hother⟩ := occupation_single_wave x e he ho i
  apply (visitSectors x).ext
  intro m
  by_cases hm : m = 1
  · subst m
    exact hw.trans h1.symm
  · exact (hother m hm).trans (hzero m hm).symm

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Compress the actual one-particle motion to the same bank on both sides. -/
def motionCompression (c : Constants) (q : VacancySO3 × Space3) (e : κ → Amp)
    (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  (packetSynthesis e he ho).toContinuousLinearMap.adjoint.comp
    (packetSynthesis (motionAmp c q ∘ e) (fun i => motionAmp_valid (c := c) q (he i))
      (fun i j => (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j))).toContinuousLinearMap

theorem motionCompression_entry {c : Constants} (q : VacancySO3 × Space3) (e : κ → Amp)
    (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i j : κ) :
    ⟪EuclideanSpace.basisFun κ ℂ i,
      motionCompression c q e he ho (EuclideanSpace.basisFun κ ℂ j)⟫_ℂ =
      pairAmp (e i) (motionAmp c q (e j)) := by
  classical
  let E := (packetSynthesis e he ho).toContinuousLinearMap
  let G := (packetSynthesis (motionAmp c q ∘ e) (fun i => motionAmp_valid (c := c) q (he i))
      (fun i j => (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j))).toContinuousLinearMap
  change ⟪EuclideanSpace.basisFun κ ℂ i,
    E.adjoint (G (EuclideanSpace.basisFun κ ℂ j))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [E, G, LinearIsometry.coe_toContinuousLinearMap, packetSynthesis_basis]
  exact ampLp_inner (he i) (motionAmp_valid (c := c) q (he j))

/-- Entries of the one-particle compression are the matrix elements of the
same original realized motion on the degree-one columns. -/
theorem motionCompression_entry_single {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i j : κ) :
    let E := EuclideanSpace.basisFun κ ℂ
    let v k := visitOccupationVector (visitSectors x) e he ho (Finsupp.single k 1)
    ⟪E i, motionCompression c q e he ho (E j)⟫_ℂ =
      ⟪v i, rotation x q.1 (translation x q.2 (v j))⟫_ℂ := by
  let S := visitSectors x
  let g := motionAmp c q ∘ e
  let hg (i : κ) := motionAmp_valid (c := c) q (he i)
  let hgo (i j : κ) := (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j)
  let v := visitOccupationVector S e he ho (Finsupp.single i 1)
  let w := visitOccupationVector S g hg hgo (Finsupp.single j 1)
  dsimp only
  rw [motionCompression_entry, motion_occupation x q e he ho]
  change pairAmp (e i) (g j) = ⟪v,w⟫_ℂ
  obtain ⟨hv, hz⟩ := occupation_single_wave x e he ho i
  obtain ⟨hw, _⟩ := occupation_single_wave x g hg hgo j
  rw [← (S.inner v w).tsum_eq, tsum_eq_single 1]
  · rw [sectorInner_congr hv hw, product_inner]
    simp
  · intro m hm
    rw [sectorInner_congr (hz m hm) EventuallyEq.rfl]
    simp [sectorInner]

theorem motionCompression_contraction {c : Constants} (q : VacancySO3 × Space3) (e : κ → Amp)
    (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    ‖motionCompression c q e he ho‖ ≤ 1 := by
  classical
  let E := (packetSynthesis e he ho).toContinuousLinearMap
  let G := (packetSynthesis (motionAmp c q ∘ e) (fun i => motionAmp_valid (c := c) q (he i))
      (fun i j => (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j))).toContinuousLinearMap
  change ‖E.adjoint.comp G‖ ≤ 1
  apply (E.adjoint.opNorm_comp_le G).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)).trans
    (LinearIsometry.norm_toContinuousLinearMap_le _)

/-- The original occupation diagonal is precisely the coordinate tensor
compression. It does not require that the one-particle bank is invariant. -/
theorem motion_occupation_diagonal {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (a : κ →₀ ℕ) :
    let v := visitOccupationVector (visitSectors x) e he ho a
    let b := occupationTensor (V := coefficientSpace κ) (EuclideanSpace.basisFun κ ℂ) a
    ⟪v, rotation x q.1 (translation x q.2 v)⟫_ℂ =
      ⟪b, tensorLift (motionCompression c q e he ho) (occupationList a).length b⟫_ℂ := by
  classical
  let S := visitSectors x
  let g := motionAmp c q ∘ e
  let hg (i : κ) := motionAmp_valid (c := c) q (he i)
  let hgo (i j : κ) := (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j)
  let b := occupationTensor (V := coefficientSpace κ) (EuclideanSpace.basisFun κ ℂ) a
  change ⟪visitOccupationVector S e he ho a,
    rotation x q.1 (translation x q.2 (visitOccupationVector S e he ho a))⟫_ℂ =
    ⟪b, tensorMap (V := coefficientSpace κ) (W := coefficientSpace κ)
      (motionCompression c q e he ho) (occupationList a).length b⟫_ℂ
  rw [motion_occupation x q e he ho a, ← occupationTensor_inner S e g he hg ho hgo a,
    tensorMap_occupationTensor]
  simp only [b, occupationTensor, inner_smul_left, inner_smul_right, inner_sum, sum_inner,
    tensorPoint_inner, Function.comp_apply, ampLp_inner (he _) (hg _),
    motionCompression_entry, g]

open private tensorIso tensorIso_map from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

private theorem coordinate_occupation_norm {c : Constants} (x : Realized c)
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (a : κ →₀ ℕ) :
    ‖occupationTensor (V := coefficientSpace κ) (EuclideanSpace.basisFun κ ℂ) a‖ = 1 := by
  classical
  let b := occupationTensor (V := coefficientSpace κ) (EuclideanSpace.basisFun κ ℂ) a
  let T := tensorIso (V := coefficientSpace κ) (W := amplitudeSpace)
    (packetSynthesis e he ho) (occupationList a).length
  have hn := T.norm_map b
  have ht : T b = occupationTensor (V := amplitudeSpace) (ampLp ∘ e) a := by
    change T.toContinuousLinearMap b = _
    rw [tensorIso_map, tensorMap_occupationTensor]
    congr 1
    funext i
    exact packetSynthesis_basis e he ho i
  rw [ht] at hn
  have h := occupationTensor_inner (visitSectors x) e e he he ho ho a
  rw [visitOccupationVector_inner, ite_eq_left rfl] at h
  change ‖b‖ = 1
  rw [← hn]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, RCLike.one_re, one_pow]

omit [DecidableEq κ] in
private theorem tensor_entry_sub (k : ℕ)
    (U D : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (hU : ‖U‖ ≤ 1) (hD : ‖D‖ ≤ 1)
    (b : CoordinateTensor κ k) (hb : ‖b‖ = 1) :
    ‖⟪b, tensorLift U k b⟫_ℂ - ⟪b, tensorLift D k b⟫_ℂ‖ ≤ (k : ℝ) * ‖U - D‖ := by
  have h := tensor_compression_trace_error (I := Unit) k U D hU hD
    (fun _ => b) (fun _ => hb.le)
  simpa [PressureFillingBalancedTrace.average] using h

private theorem average_re {I : Type*} [Fintype I] (F : I → ℂ) :
    (PressureFillingBalancedTrace.average F).re = (Fintype.card I : ℝ)⁻¹ * ∑ i, (F i).re := by
  unfold PressureFillingBalancedTrace.average
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

private theorem list_get_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (∑ i : Fin l.length, if l.get i = a then (1 : ℕ) else 0) = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    change (∑ i : Fin (l.length + 1), if (b :: l).get i = a then (1 : ℕ) else 0) = _
    rw [Fin.sum_univ_succ]
    by_cases h : b = a
    · subst b
      have hh := congrArg (1 + ·) ih
      rw [Nat.add_comm 1 (l.count a)] at hh
      simpa [List.count_cons] using hh
    · have h' : a ≠ b := Ne.symm h
      simpa [List.count_cons, h, h'] using ih

private theorem occupation_list_count {α : Type} [DecidableEq α] (a : α →₀ ℕ) (j : α) :
    (∑ i : Fin (occupationList a).length, if (occupationList a).get i = j then (1 : ℕ) else 0) =
      a j := by
  rw [list_get_count]
  have h := Finsupp.count_toMultiset a j
  rw [← Multiset.coe_toList a.toMultiset] at h
  simpa only [Multiset.coe_count] using h

/-- The ordered word of an occupation of a prescribed degree. -/
def wordAtDegree {α : Type} (a : α →₀ ℕ) {n : ℕ}
    (h : (occupationList a).length = n) (i : Fin n) : α :=
  (occupationList a).get ((finCongr h).symm i)

/-- Regrouping the sorted sum of two degree-`n` occupations preserves the
label of every slot, including repeated labels, by an explicit fibre bijection. -/
theorem balanced_word_order {α : Type} [DecidableEq α] (a b : α →₀ ℕ) {n : ℕ}
    (ha : (occupationList a).length = n) (hb : (occupationList b).length = n) :
    ∃ e : Fin (occupationList (a.sumElim b)).length ≃ Fin n ⊕ Fin n,
      ∀ i, (occupationList (a.sumElim b)).get i =
        Sum.map (wordAtDegree a ha) (wordAtDegree b hb) (e i) := by
  classical
  let f := (occupationList (a.sumElim b)).get
  let g := Sum.map (wordAtDegree a ha) (wordAtDegree b hb)
  have hcount (j : α ⊕ α) : Fintype.card {i // f i = j} = Fintype.card {i // g i = j} := by
    calc
      _ = ∑ i, if f i = j then (1 : ℕ) else 0 := by
        rw [Fintype.card_subtype]
        exact (Finset.sum_boole (fun i => f i = j) Finset.univ).symm
      _ = ∑ i, if g i = j then (1 : ℕ) else 0 := by
        dsimp only [f, g]
        rw [occupation_list_count, Fintype.sum_sum_type]
        cases j with
        | inl j =>
          simp only [Finsupp.sumElim_inl, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr_ne_inl,
            ite_false, Finset.sum_const_zero, add_zero]
          have hh := (finCongr ha).symm.sum_comp
            (fun i => if (occupationList a).get i = j then (1 : ℕ) else 0)
          exact (occupation_list_count a j).symm.trans hh.symm
        | inr j =>
          simp only [Finsupp.sumElim_inr, Sum.map_inl, Sum.map_inr, Sum.inr.injEq, Sum.inl_ne_inr,
            ite_false, Finset.sum_const_zero, zero_add]
          have hh := (finCongr hb).symm.sum_comp
            (fun i => if (occupationList b).get i = j then (1 : ℕ) else 0)
          exact (occupation_list_count b j).symm.trans hh.symm
      _ = _ := by
        rw [Fintype.card_subtype]
        exact Finset.sum_boole (fun i => g i = j) Finset.univ
  let E (j : α ⊕ α) : {i // f i = j} ≃ {i // g i = j} := Fintype.equivOfCardEq (hcount j)
  exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩

set_option maxHeartbeats 1000000 in
/-- A two-bank compression with rapid cross leakage gives the lower bound on
the original rotation trace of the corresponding pure balanced occupations.
It applies the label-preserving regrouping to the actual sorted occupation.
The diagonal blocks are read from the original one-particle motion. -/
theorem rotationTrace_balanced_lower {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) {I : Type} [Fintype I] {n : ℕ}
    (e : κ ⊕ κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hMate : ∀ i, e (Sum.inr i) =ᵐ[volume] realMate (e (Sum.inl i)))
    (occ : I → κ →₀ ℕ) (hdegree : ∀ i, (occupationList (occ i)).length = n)
    (D : EuclideanSpace ℂ (κ ⊕ κ) →L[ℂ] EuclideanSpace ℂ (κ ⊕ κ)) (hD : ‖D‖ ≤ 1)
    (hBlock :
      let E := EuclideanSpace.basisFun (κ ⊕ κ) ℂ
      let A : Matrix κ κ ℂ := Matrix.of fun i j =>
        pairAmp (e (Sum.inl i)) (motionAmp c q (e (Sum.inl j)))
      let B : Matrix κ κ ℂ := Matrix.of fun i j =>
        pairAmp (e (Sum.inr i)) (motionAmp c q (e (Sum.inr j)))
      ∀ i j, ⟪E i, D (E j)⟫_ℂ = pairedOccupationMatrix A B i j)
    {ε : ℝ} (hCross : ‖motionCompression c q e he ho - D‖ ≤ ε) :
    -(2 * n : ℝ) * ε ≤ rotationTrace x
      (fun p : I × I => visitOccupationVector (visitSectors x) e he ho
        ((occ p.1).sumElim (occ p.2))) q := by
  classical
  let a (p : I × I) := (occ p.1).sumElim (occ p.2)
  let word (i : I) := wordAtDegree (occ i) (hdegree i)
  choose order horder using fun p : I × I =>
    balanced_word_order (occ p.1) (occ p.2) (hdegree p.1) (hdegree p.2)
  let v (p : I × I) := visitOccupationVector (visitSectors x) e he ho (a p)
  let U := motionCompression c q e he ho
  let A : Matrix κ κ ℂ := Matrix.of fun i j =>
    pairAmp (e (Sum.inl i)) (motionAmp c q (e (Sum.inl j)))
  let B : Matrix κ κ ℂ := Matrix.of fun i j =>
    pairAmp (e (Sum.inr i)) (motionAmp c q (e (Sum.inr j)))
  let w (i : I) := occupationWeight (occ i)
  let F (p : I × I) := ⟪v p, rotation x q.1 (translation x q.2 (v p))⟫_ℂ
  let G := balancedDiagonal A B word w
  have hConj (i j : κ) : B i j = conj (A i j) := by
    change pairAmp (e (Sum.inr i)) (motionAmp c q (e (Sum.inr j))) = _
    rw [realFrame_pair_congr (hMate i) (motionAmp_congr q (hMate j)), motionAmp_mate, mate_pair]
    rfl
  have hPos : 0 ≤ (PressureFillingBalancedTrace.average G).re := by
    rw [balancedDiagonal_average A B hConj word w, Complex.ofReal_re]
    positivity
  have hε : 0 ≤ ε := (norm_nonneg _).trans hCross
  have hEntry (p : I × I) : ‖F p - G p‖ ≤ (2 * n : ℝ) * ε := by
    let k := (occupationList (a p)).length
    let b := occupationTensor (V := coefficientSpace (κ ⊕ κ))
      (EuclideanSpace.basisFun (κ ⊕ κ) ℂ) (a p)
    have hk : k = 2 * n := by
      have hh := Fintype.card_congr (order p)
      simpa only [Fintype.card_fin, Fintype.card_sum, two_mul, k, a] using hh
    change ‖⟪v p, rotation x q.1 (translation x q.2 (v p))⟫_ℂ - G p‖ ≤ _
    rw [motion_occupation_diagonal x q e he ho (a p)]
    have hDP : ⟪b, tensorLift D k b⟫_ℂ = G p :=
      sorted_balanced_diagonal D A B word w p (a p) (order p) (horder p)
        (occupationWeight_sumElim (occ p.1) (occ p.2)) hBlock
    rw [← hDP]
    have hb : ‖b‖ = 1 := coordinate_occupation_norm x e he ho (a p)
    calc
      _ ≤ (k : ℝ) * ‖U - D‖ :=
        tensor_entry_sub k U D (motionCompression_contraction (c := c) q e he ho) hD b hb
      _ ≤ (2 * n : ℝ) * ε := by
        rw [hk, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hCross (by positivity)
  have hAbs := average_sub_norm_le F G (by positivity) hEntry
  have hRe := (Complex.abs_re_le_norm (PressureFillingBalancedTrace.average F - PressureFillingBalancedTrace.average G)).trans hAbs
  change |(PressureFillingBalancedTrace.average F).re - (PressureFillingBalancedTrace.average G).re| ≤ _ at hRe
  have hF : (PressureFillingBalancedTrace.average F).re = rotationTrace x v q := average_re F
  rw [hF] at hRe
  linarith [(abs_le.mp hRe).1]

private theorem tensorMap_id (V : InnerSpace) (k : ℕ) :
    tensorMap (V := V) (W := V) (ContinuousLinearMap.id ℂ (InnerSpace.E V)) k =
      ContinuousLinearMap.id ℂ (InnerSpace.E (tensorPower V k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tensorMap, ih]
    exact TensorProduct.mapL_id_id

private theorem average_one (I : Type*) [Fintype I] [Nonempty I] :
    PressureFillingBalancedTrace.average (fun _ : I => (1 : ℂ)) = 1 := by
  simp [PressureFillingBalancedTrace.average]

set_option maxHeartbeats 1000000 in
/-- On any nonempty finite menu of normalized occupations, a uniform
one-particle offset from the identity costs at most the largest occupation.
This compares the original real normalized trace with one. -/
theorem rotationTrace_near_one {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) {I : Type} [Fintype I] [Nonempty I]
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (a : I → κ →₀ ℕ) (m : ℕ) (hdegree : ∀ i, (occupationList (a i)).length ≤ m)
    {δ : ℝ} (hOffset : ‖motionCompression c q e he ho -
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ)‖ ≤ δ) :
    |rotationTrace x (fun i => visitOccupationVector (visitSectors x) e he ho (a i)) q
      - 1| ≤ (m : ℝ) * δ := by
  classical
  let U := motionCompression c q e he ho
  let D := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ)
  let v (i : I) := visitOccupationVector (visitSectors x) e he ho (a i)
  let F (i : I) := ⟪v i, rotation x q.1 (translation x q.2 (v i))⟫_ℂ
  have hD : ‖D‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hOffset
  have hEntry (i : I) : ‖F i - 1‖ ≤ (m : ℝ) * δ := by
    let k := (occupationList (a i)).length
    let b := occupationTensor (V := coefficientSpace κ) (EuclideanSpace.basisFun κ ℂ) (a i)
    have hb : ‖b‖ = 1 := coordinate_occupation_norm x e he ho (a i)
    have hI : ⟪b, tensorLift D k b⟫_ℂ = 1 := by
      change ⟪b, tensorMap (V := coefficientSpace κ) (W := coefficientSpace κ) D k b⟫_ℂ = _
      dsimp only [D]
      rw [tensorMap_id, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, hb]
      simp
    change ‖⟪v i, rotation x q.1 (translation x q.2 (v i))⟫_ℂ - 1‖ ≤ _
    rw [motion_occupation_diagonal x q e he ho (a i), ← hI]
    calc
      _ ≤ (k : ℝ) * ‖U - D‖ :=
        tensor_entry_sub k U D (motionCompression_contraction (c := c) q e he ho) hD b hb
      _ ≤ (m : ℝ) * δ :=
        mul_le_mul (by exact_mod_cast hdegree i) hOffset (norm_nonneg _) (by positivity)
  have hAvg := average_sub_norm_le F (fun _ => 1) (by positivity) hEntry
  rw [average_one I] at hAvg
  have hh := (Complex.abs_re_le_norm (PressureFillingBalancedTrace.average F - 1)).trans hAvg
  have hF : (PressureFillingBalancedTrace.average F).re = rotationTrace x v q := average_re F
  simpa only [Complex.sub_re, Complex.one_re, hF] using hh

/-- The degree-weighted motion offset of at most one half provides the
required lower bound on the original normalized trace near identity. -/
theorem rotationTrace_near_half {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) {I : Type} [Fintype I] [Nonempty I]
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (a : I → κ →₀ ℕ) (m : ℕ) (hdegree : ∀ i, (occupationList (a i)).length ≤ m)
    (hOffset : (m : ℝ) * ‖motionCompression c q e he ho -
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ)‖ ≤ 1 / 2) :
    1 / 2 ≤ rotationTrace x (fun i => visitOccupationVector (visitSectors x) e he ho (a i)) q := by
  have h := rotationTrace_near_one x q e he ho a m hdegree le_rfl
  linarith [(abs_le.mp (h.trans hOffset)).1]

/-- A polynomial occupation ceiling preserves all inverse-power orders of
the cross bound, pointwise on any common family of motions. -/
theorem negative_part_rapid {T δ : ℝ → ℝ} {degree : ℝ → ℕ} {p : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hδ : ∀ K ≥ 1, 0 ≤ δ K)
    (hdegree : ∀ K ≥ 1, (degree K : ℝ) ≤ A * K ^ p)
    (htrace : ∀ K ≥ 1, -(degree K : ℝ) * δ K ≤ T K)
    (hCross : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1, δ K ≤ C / K ^ m) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1, max (-T K) 0 ≤ C / K ^ m := by
  intro m
  obtain ⟨C, hC, h⟩ := hCross (m + p)
  refine ⟨A * C, mul_nonneg hA hC, fun K hK => max_le ?_ (by positivity)⟩
  have hK₀ : K ≠ 0 := ne_of_gt (zero_lt_one.trans_le hK)
  calc
    -T K ≤ degree K * δ K := by linarith [htrace K hK]
    _ ≤ (A * K ^ p) * (C / K ^ (m + p)) :=
      mul_le_mul (hdegree K hK) (h K hK) (hδ K hK) (by positivity)
    _ = A * C / K ^ m := by
      rw [pow_add]
      field_simp

end QG.Scalar.Binding.PressureFillingPhysicalBalanced
