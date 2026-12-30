import QG.Scalar.BlackHoles.Microscopic.Partners.VisitHilbert

/-! The canonical gate matrix on a complete physical slot decomposition. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Microscopic

section Matrix
variable {ι : Type} [DecidableEq ι] {H : Hilbert}

local notation "L" => lp (fun _ : ι => H.E) 2

variable (A : ι → ι → ℂ)
  (hA : ∀ j k, HasSum (fun i => conj (A i j) * A i k) (if j = k then 1 else 0))
include hA

private def contactColumn (j : ι) (v : H.E) : L :=
  ⟨fun i => A i j • v, memℓp_gen (by
    have hs := Complex.reCLM.hasSum (hA j j)
    simp only [Complex.reCLM_apply, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re] at hs
    simpa only [norm_smul, ENNReal.toReal_ofNat, Real.rpow_two, mul_pow] using
      (hs.mul_right (‖v‖ ^ 2)).summable)⟩

private theorem contactColumn_inner (j k : ι) (v u : H.E) :
    ⟪contactColumn A hA j v, contactColumn A hA k u⟫_ℂ =
      (if j = k then 1 else 0) * ⟪v, u⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique ?_
  refine ((hA j k).mul_right ⟪v, u⟫_ℂ).congr_fun ?_
  intro i
  change ⟪A i j • v, A i k • u⟫_ℂ = (conj (A i j) * A i k) * ⟪v, u⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]

private def contactColumnIso (j : ι) : H.E →ₗᵢ[ℂ] L where
  toFun := contactColumn A hA j
  map_add' v u := by
    apply lp.ext
    funext i
    change A i j • (v + u) = A i j • v + A i j • u
    exact smul_add _ _ _
  map_smul' c v := by
    apply lp.ext
    funext i
    change A i j • (c • v) = c • (A i j • v)
    exact smul_comm _ _ _
  norm_map' v := by
    change ‖contactColumn A hA j v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), contactColumn_inner]
    simpa only [ite_true, one_mul] using (norm_eq_sqrt_re_inner (𝕜 := ℂ) v).symm

private theorem contactColumns_orthogonal :
    OrthogonalFamily ℂ (fun _ : ι => H.E) (contactColumnIso A hA) := by
  intro j k h v u
  change ⟪contactColumn (H := H) A hA j v, contactColumn A hA k u⟫_ℂ = 0
  rw [contactColumn_inner, ite_eq_right h, zero_mul]

private def contactIso : L →ₗᵢ[ℂ] L := (contactColumns_orthogonal A hA).linearIsometry

@[simp] private theorem contactIso_single (i j : ι) (v : H.E) :
    contactIso A hA (lp.single 2 j v) i = A i j • v := by
  unfold contactIso
  rw [OrthogonalFamily.linearIsometry_apply_single]
  rfl

private theorem conjugateColumns (j k : ι) :
    HasSum (fun i => conj (conj (A i j)) * conj (A i k)) (if j = k then 1 else 0) := by
  simpa only [eq_comm, Complex.conj_conj, mul_comm] using (hA k j)

private def contactMatrixUnitary (hs : ∀ i j, A i j = A j i) : L ≃ₗᵢ[ℂ] L := by
  let T : L →ₗᵢ[ℂ] L := contactIso A hA
  let V : L →ₗᵢ[ℂ] L := contactIso (fun i j => conj (A i j)) (conjugateColumns A hA)
  have hV : T.toContinuousLinearMap.adjoint = V.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro j
    apply ContinuousLinearMap.ext
    intro v
    change T.toContinuousLinearMap.adjoint (lp.single 2 j v) = V (lp.single 2 j v)
    apply lp.ext
    funext i
    apply ext_inner_left ℂ
    intro u
    change ⟪u, (T.toContinuousLinearMap.adjoint (lp.single 2 j v)) i⟫_ℂ =
      ⟪u, V (lp.single 2 j v) i⟫_ℂ
    calc
      _ = ⟪lp.single 2 i u, T.toContinuousLinearMap.adjoint (lp.single 2 j v)⟫_ℂ :=
        (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ι => H.E) i u
          (T.toContinuousLinearMap.adjoint (lp.single 2 j v))).symm
      _ = ⟪T (lp.single 2 i u), lp.single 2 j v⟫_ℂ :=
        T.toContinuousLinearMap.adjoint_inner_right _ _
      _ = ⟪T (lp.single 2 i u) j, v⟫_ℂ :=
        lp.inner_single_right (𝕜 := ℂ) (G := fun _ : ι => H.E) j v (T (lp.single 2 i u))
      _ = _ := by
        have hT : T (lp.single 2 i u) j = A j i • u := contactIso_single A hA j i u
        have hVi : V (lp.single 2 j v) i = conj (A i j) • v :=
          contactIso_single _ _ i j v
        rw [hT, hVi, inner_smul_left, inner_smul_right, hs j i]
  refine LinearIsometryEquiv.ofSurjective T (fun v => ⟨V v, ?_⟩)
  have h := V.adjoint_comp_self
  rw [← hV, ContinuousLinearMap.adjoint_adjoint, hV] at h
  exact DFunLike.congr_fun h v

@[simp] private theorem contactMatrixUnitary_single (hs : ∀ i j, A i j = A j i)
    (i j : ι) (v : H.E) :
    contactMatrixUnitary A hA hs (lp.single 2 j v) i = A i j • v :=
  contactIso_single A hA i j v

end Matrix

variable {s : IdleLaw.Setting} {F : Barrier} {d : Mesh s}

/-- Slot words whose occupied bins have positive frequency index. -/
abbrev VisitSlotWord := {ν : IdleLaw.Word // ∀ k ∈ ν.support, 0 < k.2}

private abbrev ContactIndex (d : Mesh s) := VisitBodyIndex d × VisitSlotWord

private def contactAddress (i : ContactIndex d) : Address := (i.1.1, i.1.2.val, i.2.val)

private theorem contactAddress_injective : Function.Injective (contactAddress (d := d)) := by
  rintro ⟨⟨m, j⟩, ν⟩ ⟨⟨n, k⟩, α⟩ h
  simp only [contactAddress, Prod.mk.injEq] at h
  rcases h with ⟨rfl, hj, hν⟩
  have he := Fin.ext hj
  have hw := Subtype.ext hν
  cases he
  cases hw
  rfl

private theorem contactAddress_acceptable (i : ContactIndex d) :
    acceptable d (i.1.1 + index i.2.val) (contactAddress i) :=
  ⟨rfl, i.1.2.isLt, i.2.property⟩

private theorem acceptable_in_contactAddress_range {m : ℕ} {a : Address}
    (h : acceptable d m a) : a ∈ Set.range (contactAddress (d := d)) :=
  ⟨(⟨a.1, ⟨a.2.1, h.2.1⟩⟩, ⟨a.2.2, h.2.2⟩), rfl⟩

private def contactCoefficient (g : Gates F d) (i j : ContactIndex d) :=
  g.C (contactAddress i) (contactAddress j)

private theorem contactCoefficient_symmetric (g : Gates F d) (i j : ContactIndex d) :
    contactCoefficient g i j = contactCoefficient g j i := g.symmetric _ _

private theorem contactCoefficient_hasSum (g : Gates F d) (j k : ContactIndex d) :
    HasSum (fun i => conj (contactCoefficient g i j) * contactCoefficient g i k)
      (if j = k then 1 else 0) := by
  by_cases h : j.1.1 + index j.2.val = k.1.1 + index k.2.val
  · have hj := contactAddress_acceptable j
    have hk := contactAddress_acceptable k
    rw [← h] at hk
    have hs : HasSum (fun a => conj (g.C a (contactAddress j)) * g.C a (contactAddress k))
        (if j = k then 1 else 0) := by
      simpa only [contactAddress_injective.eq_iff] using g.unitary _ _ _ hj hk
    refine (contactAddress_injective.hasSum_iff ?_).mpr hs
    intro a ha
    have hz : g.C a (contactAddress j) = 0 := by
      by_contra hn
      exact ha (acceptable_in_contactAddress_range (g.charge _ _ hj a hn))
    simp [hz]
  · have hne : j ≠ k := fun he => h (congrArg (fun i : ContactIndex d => i.1.1 + index i.2.val) he)
    rw [ite_eq_right hne]
    have hz (i : ContactIndex d) : conj (contactCoefficient g i j) * contactCoefficient g i k = 0 := by
      by_contra hn
      have hj : contactCoefficient g i j ≠ 0 := by
        intro he
        exact hn (by simp [he])
      have hk : contactCoefficient g i k ≠ 0 := by
        intro he
        exact hn (by simp [he])
      exact h ((g.charge _ _ (contactAddress_acceptable j) _ hj).1.symm.trans
        (g.charge _ _ (contactAddress_acceptable k) _ hk).1)
    exact (hasSum_zero : HasSum (fun _ : ContactIndex d => (0 : ℂ)) 0).congr_fun hz

variable {H : Hilbert} (slot : Columns H VisitSlotWord)

private def contactInclusion (i : ContactIndex d) : Iso slot.rem (visitHilbert d H) :=
  (visitBody d H i.1.1 i.1.2).comp (slot.V i.2)

private theorem contactInclusion_orthogonal :
    OrthogonalFamily ℂ (fun _ : ContactIndex d => slot.rem.E) (contactInclusion slot) := by
  intro i j h v u
  change ⟪visitBody d H i.1.1 i.1.2 (slot.V i.2 v),
    visitBody d H j.1.1 j.1.2 (slot.V j.2 u)⟫_ℂ = 0
  rcases i with ⟨⟨m, a⟩, ν⟩
  rcases j with ⟨⟨n, b⟩, α⟩
  by_cases hab : (m, a.val) = (n, b.val)
  · obtain ⟨rfl, hval⟩ := Prod.mk.inj hab
    have hFin : a = b := Fin.ext hval
    subst b
    rw [(visitBody d H m a).inner_map_map]
    exact slot.orthogonal _ _ (fun he => h (congrArg (fun word : VisitSlotWord => ((⟨m, a⟩, word) : ContactIndex d)) he)) _ _
  · exact visitBody_separate d H m n a b hab _ _

private theorem contactInclusion_total :
    IsHilbertSum ℂ (fun _ : ContactIndex d => slot.rem.E) (contactInclusion slot) := by
  refine IsHilbertSum.mk (contactInclusion_orthogonal slot) ?_
  let Z := (⨆ i : ContactIndex d,
    LinearMap.range (contactInclusion slot i).toLinearMap).topologicalClosure
  change ⊤ ≤ Z
  have hbody (m : ℕ) (j : Fin (dimension d m)) (v : H.E) : visitBody d H m j v ∈ Z := by
    let B := visitBody d H m j
    have hspan : Submodule.span ℂ (⋃ ν, Set.range (slot.V ν)) ≤ Z.comap B.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro x hx
      rcases Set.mem_iUnion.mp hx with ⟨ν, u, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem (⟨m, j⟩, ν) (LinearMap.mem_range_self _ u))
    have hc := closure_minimal hspan
      ((Submodule.isClosed_topologicalClosure _).preimage B.continuous)
    have hv : v ∈ closure (Submodule.span ℂ (⋃ ν, Set.range (slot.V ν)) : Set H.E) := by
      rw [slot.total.closure_eq]
      trivial
    exact hc hv
  have hspan : Submodule.span ℂ (⋃ m, ⋃ j, Set.range (visitBody d H m j)) ≤ Z := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨m, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨j, v, rfl⟩
    exact hbody m j v
  intro x _
  have hx : x ∈ closure
      (Submodule.span ℂ (⋃ m, ⋃ j, Set.range (visitBody d H m j)) : Set (visitHilbert d H).E) := by
    rw [(visitBody_dense d H).closure_eq]
    trivial
  exact closure_minimal hspan (Submodule.isClosed_topologicalClosure _) hx

/-- The gate contact acting on the body Hilbert sum through the supplied complete physical
slot decomposition. -/
def visitContact (g : Gates F d) (slot : Columns H VisitSlotWord) :
    Unitary (visitHilbert d H) (visitHilbert d H) :=
  let E := (contactInclusion_total (d := d) slot).linearIsometryEquiv
  let U := contactMatrixUnitary (H := slot.rem) (contactCoefficient g)
    (contactCoefficient_hasSum g) (contactCoefficient_symmetric g)
  (E.trans U).trans E.symm

/-- On every pair of physical slot columns the contact has the canonical
gate entry, acting by that scalar on the remaining Fock factor. -/
theorem visitContact_matrix (g : Gates F d) (slot : Columns H VisitSlotWord)
    (m n : ℕ) (j : Fin (dimension d m)) (k : Fin (dimension d n))
    (ν α : VisitSlotWord) (v u : slot.rem.E) :
    ⟪visitBody d H m j (slot.V ν v),
      visitContact g slot (visitBody d H n k (slot.V α u))⟫_ℂ =
      g.C (m, j.val, ν.val) (n, k.val, α.val) * ⟪v, u⟫_ℂ := by
  let E := (contactInclusion_total (d := d) slot).linearIsometryEquiv
  let U := contactMatrixUnitary (H := slot.rem) (contactCoefficient g)
    (contactCoefficient_hasSum g) (contactCoefficient_symmetric g)
  let i : ContactIndex d := (⟨m, j⟩, ν)
  let l : ContactIndex d := (⟨n, k⟩, α)
  change ⟪contactInclusion slot i v, E.symm (U (E (contactInclusion slot l u)))⟫_ℂ =
    contactCoefficient g i l * ⟪v, u⟫_ℂ
  have hi : E.symm (lp.single 2 i v) = contactInclusion slot i v :=
    (contactInclusion_total slot).linearIsometryEquiv_symm_apply_single v
  have hl : E.symm (lp.single 2 l u) = contactInclusion slot l u :=
    (contactInclusion_total slot).linearIsometryEquiv_symm_apply_single u
  rw [← hi, ← hl, E.apply_symm_apply, E.symm.inner_map_map, lp.inner_single_left]
  have hu : U (lp.single 2 l u) i = contactCoefficient g i l • u :=
    contactMatrixUnitary_single _ _ _ i l u
  rw [hu, inner_smul_right]

end QG.Scalar.Microscopic
