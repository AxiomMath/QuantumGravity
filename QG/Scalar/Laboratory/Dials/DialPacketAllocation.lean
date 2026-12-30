import QG.Scalar.Laboratory.Dials.DialStockCompression
import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! Coherent coefficients of the ordinary ladder columns on the original Fock carrier. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply
open private graph_inner from QG.Boson.Propagation

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

set_option maxHeartbeats 750000 in
private theorem dialCoherent_annihilation (S : Sectors x.H) {e g : Amp}
    (he : Amplitude e) (hg : Amplitude g)
    (hQ : Stone (w.freeΦ (modeQ e)) (fun t => S.displacement (t • modeQ e)))
    (hP : Stone (w.freeΦ (modeP e)) (fun t => S.displacement (t • modeP e))) :
    ∃ q p, Graph (w.freeΦ (modeQ e)).operator (S.expVec g) q ∧
      Graph (w.freeΦ (modeP e)).operator (S.expVec g) p ∧
      ((Real.sqrt 2 : ℂ)⁻¹) • (q + Complex.I • p) = pairAmp e g • S.expVec g := by
  obtain ⟨q, hq, hqCoeff⟩ := Fields.ordinary_graph S (amplitude_smul _ he) hg hQ
  obtain ⟨p, hp, hpCoeff⟩ := Fields.ordinary_graph S (amplitude_smul _ he) hg hP
  refine ⟨q, p, hq, hp, ?_⟩
  let tests := fun f : {f : Amp // Amplitude f} => S.expVec f.val
  have ht : Total tests := by
    rw [totalSpan, show Set.range tests = S.expVec '' {f | Amplitude f} from by
      ext v
      exact ⟨fun ⟨f, hv⟩ => ⟨f.val, f.property, hv⟩, fun ⟨f, hf, hv⟩ => ⟨⟨f, hf⟩, hv⟩⟩]
    exact S.expVec_total
  apply eqByTotal ht
  rintro ⟨f, hf⟩
  change ⟪S.expVec f, _⟫_ℂ = ⟪S.expVec f, _⟫_ℂ
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    hqCoeff hf, hpCoeff hf, S.coherent_pair hf hg]
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ)))
  simp only [pair_smul_left, pair_smul_right, map_div₀, map_neg,
    map_inv₀, Complex.conj_ofReal, Complex.conj_I]
  field_simp [hn]
  ring_nf
  rw [Complex.I_sq, hr]
  ring

/-- The positive occupation recurrence, with the physical creation phase fixed
by the two ordinary Stone graphs. -/
theorem dialLadder_coherent_raise (S : Sectors x.H) (T : Columns x.H (ι → ℕ))
    {e g : Amp} (he : Amplitude e) (hg : Amplitude g) {i : ι}
    (hQ : Stone (w.freeΦ (modeQ e)) (fun t => S.displacement (t • modeQ e)))
    (hP : Stone (w.freeΦ (modeP e)) (fun t => S.displacement (t • modeP e)))
    (hL : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ e)) (w.freeΦ (modeP e)) i)
    (a : ι → ℕ) (v : T.rem.E) :
    (Real.sqrt ((a i : ℝ) + 1) : ℂ) *
      ⟪T.V (changeNumber a i (a i + 1)) v, S.expVec g⟫_ℂ =
      pairAmp e g * ⟪T.V a v, S.expVec g⟫_ℂ := by
  obtain ⟨q, p, hq, hp, hAnn⟩ := dialCoherent_annihilation S he hg hQ hP
  let plus := Real.sqrt ((a i : ℝ) + 1) • T.V (changeNumber a i (a i + 1)) v
  let minus := Real.sqrt (a i : ℝ) • T.V (changeNumber a i (a i - 1)) v
  have hGraphs := hL a v
  change Graph (w.freeΦ (modeQ e)).operator (T.V a v) ((Real.sqrt 2)⁻¹ • (plus + minus)) ∧
    Graph (w.freeΦ (modeP e)).operator (T.V a v) ((Complex.I / Real.sqrt 2) • (plus - minus)) at hGraphs
  have hMatch := congrArg (fun u => ⟪T.V a v, u⟫_ℂ) hAnn
  simp only [inner_smul_right, inner_add_right] at hMatch
  rw [← graph_inner _ hGraphs.1 hq, ← graph_inner _ hGraphs.2 hp] at hMatch
  simp only [inner_smul_left, inner_add_left, inner_sub_left, ← Complex.coe_smul, map_div₀,
    map_inv₀, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_inv] at hMatch
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ)))
  have hplus : ⟪plus, S.expVec g⟫_ℂ = pairAmp e g * ⟪T.V a v, S.expVec g⟫_ℂ := by
    field_simp at hMatch
    rw [Complex.I_sq, hr] at hMatch
    linear_combination hMatch / 2
  simpa only [plus, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal] using hplus

section FiniteOccupation

open QG.Scalar.Microscopic
open private occupationCoefficient occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable [Fintype ι]

private def dialOccupationCoefficient (z : ι → ℂ) (a : ι → ℕ) : ℂ :=
  ∏ i, z i ^ a i / (Real.sqrt (a i).factorial : ℂ)

private theorem dialOccupationCoefficient_eq (z : ι → ℂ) (a : ι → ℕ) :
    visitOccupationCoefficient z (Finsupp.equivFunOnFinite.symm a) =
      dialOccupationCoefficient z a := by
  unfold visitOccupationCoefficient occupationProduct dialOccupationCoefficient
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp [occupationCoefficient])]
  rfl

private theorem dialOccupationCoefficient_raise (z : ι → ℂ) (a : ι → ℕ) (i : ι) :
    (Real.sqrt ((a i : ℝ) + 1) : ℂ) *
      dialOccupationCoefficient z (changeNumber a i (a i + 1)) =
      z i * dialOccupationCoefficient z a := by
  unfold dialOccupationCoefficient
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hRest : (∏ j ∈ Finset.univ.erase i, z j ^ changeNumber a i (a i + 1) j /
      (Real.sqrt (changeNumber a i (a i + 1) j).factorial : ℂ)) =
        ∏ j ∈ Finset.univ.erase i, z j ^ a j / (Real.sqrt (a j).factorial : ℂ) := by
    exact Finset.prod_congr rfl fun j hj => by simp [changeNumber, Finset.ne_of_mem_erase hj]
  rw [hRest, changeNumber, Function.update_self, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity), Complex.ofReal_mul, pow_succ]
  have hPos : (Real.sqrt ((a i : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hFact : (Real.sqrt (a i).factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- The ladder graphs determine all coherent occupation coefficients
relative to the same zero column. -/
theorem dialLadder_coherent_allocation (S : Sectors x.H) (T : Columns x.H (ι → ℕ))
    (e : ι → Amp) (he : ∀ i, Amplitude (e i)) {g : Amp} (hg : Amplitude g)
    (hQ : ∀ i, Stone (w.freeΦ (modeQ (e i))) (fun t => S.displacement (t • modeQ (e i))))
    (hP : ∀ i, Stone (w.freeΦ (modeP (e i))) (fun t => S.displacement (t • modeP (e i))))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (e i))) (w.freeΦ (modeP (e i))) i)
    (a : ι → ℕ) (v : T.rem.E) :
    ⟪T.V a v, S.expVec g⟫_ℂ =
      visitOccupationCoefficient (fun i => pairAmp (e i) g) (Finsupp.equivFunOnFinite.symm a) *
        ⟪T.V 0 v, S.expVec g⟫_ℂ := by
  rw [dialOccupationCoefficient_eq]
  let z := fun i => pairAmp (e i) g
  change ⟪T.V a v, S.expVec g⟫_ℂ =
    dialOccupationCoefficient z a * ⟪T.V 0 v, S.expVec g⟫_ℂ
  let d (a : ι → ℕ) : ℕ := ∑ i, a i
  induction h : d a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      simp [dialOccupationCoefficient]
    have hPos : ∃ i, 0 < a i := by
      by_contra! h
      apply ha
      funext i
      exact Nat.eq_zero_of_le_zero (h i)
    obtain ⟨i, hi⟩ := hPos
    let b := changeNumber a i (a i - 1)
    have hb : changeNumber b i (b i + 1) = a := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [b, changeNumber, Nat.sub_add_cancel hi]
      · simp [b, changeNumber, hj]
    have hd : d b < n := by
      rw [← h]
      unfold d
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have he : (∑ j ∈ Finset.univ.erase i, b j) = ∑ j ∈ Finset.univ.erase i, a j :=
        Finset.sum_congr rfl fun j hj => by simp [b, changeNumber, Finset.ne_of_mem_erase hj]
      rw [he]
      simp [b, changeNumber, Nat.sub_lt hi Nat.one_pos]
    have hStep := dialLadder_coherent_raise S T (he i) hg (hQ i) (hP i) (hL i) b v
    apply mul_left_cancel₀ (a := (Real.sqrt ((b i : ℝ) + 1) : ℂ))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne')
    rw [← hb, hStep, ← mul_assoc, dialOccupationCoefficient_raise, ih (d b) hd b rfl, mul_assoc]

open private remainderCoherent remainderCoherent_total visitCoordinates visitCoordinates_coherent
  visitRemainderSubmodule modeInclusion modeInclusion_apply occupationVector occupationProduct_eq_zero
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

private theorem dialColumns_range_of_orthogonal {α : Type} (T : Columns x.H α) (j : α)
    {z : x.H.E} (h : ∀ k, k ≠ j → ∀ u, ⟪T.V k u, z⟫_ℂ = 0) :
    z ∈ Set.range (T.V j) := by
  let V := (T.V j).toContinuousLinearMap
  let p := V (V.adjoint z)
  have hOrth (y : x.H.E) (hy : y ∈ ⋃ k, Set.range (T.V k)) :
      ⟪y, z - p⟫_ℂ = 0 := by
    obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.mp hy
    rw [inner_sub_right]
    by_cases hk : k = j
    · subst k
      change ⟪(T.V j) u, z⟫_ℂ - ⟪(T.V j) u, (T.V j) (V.adjoint z)⟫_ℂ = 0
      rw [(T.V j).inner_map_map, V.adjoint_inner_right]
      exact sub_self _
    · change ⟪T.V k u, z⟫_ℂ - ⟪T.V k u, T.V j (V.adjoint z)⟫_ℂ = 0
      rw [h k hk u, T.orthogonal _ _ hk, sub_self]
  have ht := (totalSpan _).mpr (show Dense (Submodule.span ℂ
      (Set.range (fun p : {y // y ∈ ⋃ k, Set.range (T.V k)} => p.val)) : Set x.H.E) from by
        rw [Subtype.range_coe_subtype]
        exact T.total)
  have hEq : z - p = 0 := eqByTotal ht fun ⟨y, hy⟩ => (hOrth y hy).trans (inner_zero_right _).symm
  exact ⟨V.adjoint z, (sub_eq_zero.mp hEq).symm⟩

omit [Fintype ι] in
private theorem visitDialZero_coherent (S : Sectors x.H) (e : ι → Amp)
    (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (g : RemainderAmplitude e) :
    (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S g) = S.expVec g.val.val := by
  change modeInclusion e he ho S 0 (remainderCoherent e S g) = _
  rw [modeInclusion_apply]
  apply (visitCoordinates e he ho S).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := visitCoordinates_coherent e he ho S (0, g)
  simp only [physicalCoherent, map_zero, zero_add] at h
  rw [h]
  apply lp.ext
  funext a
  by_cases ha : a = 0
  · subst a
    simp [occupationVector, occupationProduct]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
    have hz := occupationProduct_eq_zero hi (z := (0 : ι → ℂ)) (by simp)
    simp [occupationVector, ha, hz]

/-- The closed span of coherent vectors whose amplitudes are orthogonal to
all supplied ordinary modes. -/
def dialOrthogonalCoherentSpan (S : Sectors x.H) (e : ι → Amp) : Submodule ℂ x.H.E :=
  visitRemainderSubmodule e S

/-- The physical zero range of any installed ladder family is the closed
linear span of coherent amplitudes orthogonal to its full one-body list. -/
theorem dialLadder_zero_range (S : Sectors x.H) (T : Columns x.H (ι → ℕ))
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hQ : ∀ i, Stone (w.freeΦ (modeQ (e i))) (fun t => S.displacement (t • modeQ (e i))))
    (hP : ∀ i, Stone (w.freeΦ (modeP (e i))) (fun t => S.displacement (t • modeP (e i))))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (e i))) (w.freeΦ (modeP (e i))) i) :
    Set.range (T.V 0) = (dialOrthogonalCoherentSpan S e : Set x.H.E) := by
  let W := visitOccupationColumns S e he ho
  let H₀ := visitRemainderSubmodule e S
  let V := (T.V 0).toContinuousLinearMap
  have hClosed : IsClosed (Set.range (T.V 0)) :=
    (T.V 0).isometry.antilipschitzWith.isClosed_range (T.V 0).isometry.uniformContinuous
  have hMem (g : RemainderAmplitude e) : S.expVec g.val.val ∈ Set.range (T.V 0) := by
    apply dialColumns_range_of_orthogonal T
    intro a ha u
    rw [dialLadder_coherent_allocation S T e he g.val.property hQ hP hL,
      dialOccupationCoefficient_eq]
    have hx : dialOccupationCoefficient (fun i => pairAmp (e i) g.val.val) a = 0 := by
      have h : ∃ i, a i ≠ 0 := by
        by_contra! h
        exact ha (funext h)
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g.property i, zero_pow hi]
    rw [hx, zero_mul]
  have hsub : H₀ ≤ LinearMap.range (T.V 0).toLinearMap := by
    have hspan : Submodule.span ℂ (Set.range (fun g : RemainderAmplitude e => S.expVec g.val.val)) ≤
        LinearMap.range (T.V 0).toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hMem g)
    exact closure_minimal hspan hClosed
  have hIdent : W.V 0 = H₀.subtypeₗᵢ := by
    apply LinearIsometry.ext
    intro v
    have h := onTotal (remainderCoherent_total e S)
      (T := (W.V 0).toContinuousLinearMap) (U := H₀.subtypeₗᵢ.toContinuousLinearMap) (by
        intro g
        exact visitDialZero_coherent S e he ho g)
    exact DFunLike.congr_fun h v
  have hTransport (a : ι → ℕ) (u : W.rem.E) :
      W.V (Finsupp.equivFunOnFinite.symm a) u = T.V a (V.adjoint (W.V 0 u)) := by
    have hp : T.V 0 (V.adjoint (W.V 0 u)) = W.V 0 u := by
      have hu : W.V 0 u ∈ Set.range (T.V 0) := by
        rw [hIdent]
        exact hsub u.property
      obtain ⟨b, hb⟩ := hu
      rw [← hb, show V.adjoint (T.V 0 b) = b from Recognition.adjointIso (T.V 0) b]
    have ht : Total (fun f : {f : Amp // Amplitude f} => S.expVec f.val) := by
      rw [totalSpan, show Set.range (fun f : {f : Amp // Amplitude f} => S.expVec f.val) =
        S.expVec '' {f | Amplitude f} from by
        ext v
        exact ⟨fun ⟨f, hv⟩ => ⟨f.val, f.property, hv⟩, fun ⟨f, hf, hv⟩ => ⟨⟨f, hf⟩, hv⟩⟩]
      exact S.expVec_total
    apply eqByTotal ht
    rintro ⟨f, hf⟩
    have hh : ⟪W.V (Finsupp.equivFunOnFinite.symm a) u, S.expVec f⟫_ℂ =
        ⟪T.V a (V.adjoint (W.V 0 u)), S.expVec f⟫_ℂ := by
      rw [dialLadder_coherent_allocation S T e he hf hQ hP hL, hp]
      exact visitOccupation_allocation S e he ho f hf _ u
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hh
  apply Set.Subset.antisymm _ hsub
  rintro _ ⟨v, rfl⟩
  have hRange : T.V 0 v ∈ Set.range (W.V 0) := by
    apply dialColumns_range_of_orthogonal W
    intro a ha u
    let b := Finsupp.equivFunOnFinite a
    have hb : b ≠ (0 : ι → ℕ) := fun h => ha (Finsupp.equivFunOnFinite.injective h)
    rw [show a = Finsupp.equivFunOnFinite.symm b from (Finsupp.equivFunOnFinite.symm_apply_apply a).symm,
      hTransport]
    exact T.orthogonal _ _ hb _ _
  obtain ⟨u, hu⟩ := hRange
  rw [hIdent] at hu
  exact hu ▸ u.property

end FiniteOccupation

end QG.Scalar.Laboratory
