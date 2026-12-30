import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Reconstruction of the occupied symmetric Fock wave from the ordered
polygon chart samples. -/

noncomputable section

open Filter MeasureTheory Set
open MeasureTheory.Measure (QuasiMeasurePreserving)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonReconstruction

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Scattering (fin_append_volume_preserving wave_extensionality)

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} (A : Chart s μ shape)

private def splitTuple {V : Type*} (d n : ℕ) (q : Fin (d + n) → V) :
    (Fin d → V) × (Fin n → V) :=
  (fun i => q (Fin.castAdd n i), fun i => q (Fin.natAdd d i))

private theorem splitTuple_measurable {V : Type*} [MeasurableSpace V] (d n : ℕ) :
    Measurable (splitTuple (V := V) d n) := by
  exact (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)

private theorem splitTuple_preserving {V : Type} [MeasureSpace V]
    [SigmaFinite (volume : Measure V)] (d n : ℕ) :
    MeasurePreserving (splitTuple (V := V) d n) volume volume := by
  have ha := fin_append_volume_preserving (V := V) d n
  refine ⟨splitTuple_measurable d n, ?_⟩
  change Measure.map (splitTuple d n) volume = (volume : Measure (Fin d → V)).prod volume
  rw [← ha.map_eq, Measure.map_map (splitTuple_measurable d n) ha.measurable]
  have hi : splitTuple (V := V) d n ∘ (fun p : (Fin d → V) × (Fin n → V) => Fin.append p.1 p.2) = id := by
    funext p
    exact Prod.ext (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_right _ _ i)
  rw [hi, Measure.map_id]
  rfl

private def prefixCoordinates (c : Constants) (odd : Bool) (q : Shell (16 + scalarCount odd)) :
    CarrierMomenta :=
  (fun j => c.length • q (Fin.castAdd (scalarCount odd) j),
   if h : 0 < scalarCount odd then c.length • q (Fin.natAdd 16 ⟨0,h⟩) else 0)

private theorem prefixCoordinates_qmp (c : Constants) (odd : Bool) :
    QuasiMeasurePreserving (prefixCoordinates c odd) volume (momenta odd) := by
  have hc : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  have hscale (d : ℕ) : QuasiMeasurePreserving (fun q : Shell d => c.length • q) volume volume :=
    Measure.quasiMeasurePreserving_smul _ hc
  cases odd with
  | false =>
    have hzero : MeasurePreserving (fun q : Shell 16 => (q, (0 : Space3))) volume (momenta false) := by
      refine ⟨measurable_id.prodMk measurable_const, ?_⟩
      exact (Measure.prod_dirac (μ := (volume : Measure (Shell 16))) (0 : Space3)).symm
    exact hzero.quasiMeasurePreserving.comp (hscale 16)
  | true =>
    have hscalar := volume_preserving_piUnique (fun _ : Fin 1 => Space3)
    have hpair : MeasurePreserving (splitTuple (V := Space3) 16 1) volume volume :=
      splitTuple_preserving 16 1
    have hp := ((MeasurePreserving.id (volume : Measure (Shell 16))).prod hscalar).comp hpair
    exact hp.quasiMeasurePreserving.comp (hscale 17)

private def splitCoordinates (c : Constants) (odd : Bool) (n : ℕ) (q : Shell (16 + scalarCount odd + n)) :
    CarrierMomenta × Shell n :=
  Prod.map (prefixCoordinates c odd) id (splitTuple (16 + scalarCount odd) n q)

private theorem splitCoordinates_qmp (c : Constants) (odd : Bool) (n : ℕ) :
    QuasiMeasurePreserving (splitCoordinates c odd n) volume ((momenta odd).prod volume) :=
  (MeasureTheory.QuasiMeasurePreserving.prodMap (prefixCoordinates_qmp c odd)
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving).comp
    (splitTuple_preserving (V := Space3) (16 + scalarCount odd) n).quasiMeasurePreserving

private theorem insert_splitCoordinates (c : Constants) (odd : Bool) (n : ℕ)
    (q : Shell (16 + scalarCount odd + n)) :
    insertMomenta c odd (splitCoordinates c odd n q).1 (splitCoordinates c odd n q).2 = q := by
  have hc : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro l
    refine Fin.addCases ?_ ?_ l
    · intro i
      simp [insertMomenta, splitCoordinates, splitTuple, prefixCoordinates, smul_smul, hc]
    · intro i
      have h : 0 < scalarCount odd := Nat.zero_lt_of_lt i.isLt
      have hi : i = ⟨0, h⟩ := by
        cases odd
        · exact i.elim0
        · exact @Subsingleton.elim (Fin 1) _ _ _
      simp only [insertMomenta, Fin.addCases_left, Fin.addCases_right]
      change c.length⁻¹ • (if h : 0 < scalarCount odd then
        c.length • q (Fin.castAdd n (Fin.natAdd 16 ⟨0,h⟩)) else 0) =
        q (Fin.castAdd n (Fin.natAdd 16 i))
      rw [dite_eq_left h, hi, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro i
    simp [insertMomenta, splitCoordinates, splitTuple]

private theorem ae_eq_prod_of_slices {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : Measure U} {ν : Measure V} [SFinite ν] {f g : U × V → ℂ}
    (hf : AEMeasurable f (m.prod ν)) (hg : AEMeasurable g (m.prod ν))
    (h : ∀ᵐ a ∂m, ∀ᵐ b ∂ν, f (a,b) = g (a,b)) : f =ᵐ[m.prod ν] g := by
  have hm : hf.mk f =ᵐ[m.prod ν] hg.mk g := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).mpr
    filter_upwards [h, Measure.ae_ae_eq_curry_of_prod hf.ae_eq_mk,
      Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk] with a ha haf hag
    filter_upwards [ha, haf, hag] with b hb hbf hbg
    exact hbf.symm.trans (hb.trans hbg)
  exact hf.ae_eq_mk.trans (hm.trans hg.ae_eq_mk.symm)

private def OrderedAt (v u : x.H.E) (odd : Bool) (n : ℕ) (q : Shell (16 + scalarCount odd + n)) : Prop :=
  (splitCoordinates c odd n q).1 ∈ A.momenta '' A.domain odd →
    ∀ (j : Spins n) (τ : Fin 16 → Axis × Axis),
      x.F.wave (16 + scalarCount odd + n) v q (insertSpins odd τ j) =
        x.F.wave (16 + scalarCount odd + n) u q (insertSpins odd τ j)

private theorem orderedAt_ae {v u : x.H.E} (h : OrderedMomentumEq A v u) (odd : Bool) (n : ℕ) :
    ∀ᵐ q ∂volume, OrderedAt A v u odd n q := by
  let : SFinite (momenta odd) := by
    cases odd
    · change SFinite ((volume : Measure (Shell 16)).prod (Measure.dirac (0 : Space3)))
      infer_instance
    · change SFinite ((volume : Measure (Shell 16)).prod (volume : Measure Space3))
      infer_instance
  let t := A.momenta '' A.domain odd
  have ht : MeasurableSet t := (A.measurable odd).1
  let m := (momenta odd).restrict t
  have hpair (j : Spins n) (τ : Fin 16 → Axis × Axis) :
      ∀ᵐ p : CarrierMomenta × Shell n ∂m.prod volume,
        orderedWave odd n v p.1 p.2 j τ = orderedWave odd n u p.1 p.2 j τ := by
    have hs := ordered_sampling c odd n t
    apply ae_eq_prod_of_slices
    · exact ((x.F.valid _ v).1 (insertSpins odd τ j)).aestronglyMeasurable.aemeasurable
        |>.comp_quasiMeasurePreserving hs
    · exact ((x.F.valid _ u).1 (insertSpins odd τ j)).aestronglyMeasurable.aemeasurable
        |>.comp_quasiMeasurePreserving hs
    · exact (h odd).mono fun p hp => (hp n).mono fun k hk => hk j τ
  have hall : ∀ᵐ p : CarrierMomenta × Shell n ∂m.prod volume, ∀ j τ,
      orderedWave odd n v p.1 p.2 j τ = orderedWave odd n u p.1 p.2 j τ :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun τ => hpair j τ
  change ∀ᵐ _ ∂((momenta odd).restrict t).prod volume, _ at hall
  rw [Measure.restrict_prod_eq_prod_univ] at hall
  have hfull := (ae_restrict_iff' (ht.prod MeasurableSet.univ)).mp hall
  filter_upwards [(splitCoordinates_qmp c odd n).ae hfull] with q hq hmem j τ
  have he := hq (show splitCoordinates c odd n q ∈ t ×ˢ (univ : Set (Shell n)) from ⟨hmem, trivial⟩) j τ
  simpa only [orderedWave, insert_splitCoordinates] using he

private theorem split_spins {odd : Bool} {n : ℕ} (σ : Spins (16 + scalarCount odd + n))
    (ht : ∀ j : Fin 16, σ (Fin.castAdd n (Fin.castAdd (scalarCount odd) j)) ≠ sc)
    (hs : ∀ j : Fin (scalarCount odd), σ (Fin.castAdd n (Fin.natAdd 16 j)) = sc) :
    ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis), σ = insertSpins odd τ j := by
  let τ : Fin 16 → Axis × Axis := fun j =>
    (σ (Fin.castAdd n (Fin.castAdd (scalarCount odd) j))).elim id (fun _ => (0,0))
  refine ⟨fun j => σ (Fin.natAdd (16 + scalarCount odd) j), τ, ?_⟩
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      rw [insertSpins, Fin.addCases_left, Fin.addCases_left]
      have hn := ht i
      cases he : σ (Fin.castAdd n (Fin.castAdd (scalarCount odd) i)) with
      | inl a => simp [τ, he]
      | inr a => cases a; exact (hn he).elim
    · intro i
      simpa only [insertSpins, Fin.addCases_left, Fin.addCases_right] using hs i
  · intro i
    simp [insertSpins]

private def OrderedCover {N : ℕ} (k : Shell N) (σ : Spins N) : Prop :=
  ∃ (odd : Bool) (n : ℕ) (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N)),
    (splitCoordinates c odd n ((k ∘ π) ∘ Fin.cast hN)).1 ∈ A.momenta '' A.domain odd ∧
    ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis),
      (σ ∘ π) ∘ Fin.cast hN = insertSpins odd τ j

private theorem orderedCover_of_prefix {N : ℕ} {k : Shell N} {σ : Spins N} {a : Row}
    (odd : Bool) (ha : a ∈ A.domain odd) (index : Fin (16 + scalarCount odd) ↪ Fin N)
    (hLeg : ∀ j : Fin 16, σ (index (Fin.castAdd (scalarCount odd) j)) ≠ sc ∧
      c.length • k (index (Fin.castAdd (scalarCount odd) j)) = (A.momenta a).1 j)
    (hScalar : ∀ j : Fin (scalarCount odd), σ (index (Fin.natAdd 16 j)) = sc ∧
      c.length • k (index (Fin.natAdd 16 j)) = a.scalar)
    (hEven : odd = false → a.scalar = 0) :
    OrderedCover (c := c) A k σ := by
  have hn : 16 + scalarCount odd ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective index index.injective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd n) index
    (Fin.castAdd_injective _ _) index.injective
  refine ⟨odd, n, rfl, π, ?_, ?_⟩
  · have hq : (splitCoordinates c odd n (k ∘ π)).1 = A.momenta a := by
      apply Prod.ext
      · funext j
        change c.length • k (π (Fin.castAdd n (Fin.castAdd (scalarCount odd) j))) = _
        rw [hπ]
        exact (hLeg j).2
      · change (if h : 0 < scalarCount odd then c.length •
            k (π (Fin.castAdd n (Fin.natAdd 16 ⟨0,h⟩))) else 0) = a.scalar
        split
        · rw [hπ]
          exact (hScalar _).2
        · cases odd
          · exact (hEven rfl).symm
          · contradiction
    exact ⟨a, ha, hq.symm⟩
  · change ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis), σ ∘ π = insertSpins odd τ j
    exact split_spins (σ ∘ π) (fun j => by simpa [hπ] using (hLeg j).1)
      (fun j => by simpa [hπ] using (hScalar j).1)

private theorem occupied_orderedCover {N : ℕ} {k : Shell N} {σ : Spins N}
    (h : Occupied A c k σ) : OrderedCover (c := c) A k σ := by
  obtain ⟨i, l, a, ha, ht, hl, _⟩ := h
  cases l with
  | none =>
    refine orderedCover_of_prefix A false ha i ?_ (fun j => j.elim0) (fun _ => hl)
    exact ht
  | some l =>
    have hne : l ∉ range i := fun ⟨j, he⟩ => (ht j).1 (he.symm ▸ hl.1)
    let index : Fin (16 + scalarCount true) ↪ Fin N :=
      ⟨Fin.snoc i l, Fin.snoc_injective_iff.mpr ⟨i.injective, hne⟩⟩
    refine orderedCover_of_prefix A true ha index ?_ ?_ (by simp)
    · intro j
      change σ (Fin.snoc (α := fun _ => Fin N) i l j.castSucc) ≠ sc ∧
        c.length • k (Fin.snoc (α := fun _ => Fin N) i l j.castSucc) = (A.momenta a).1 j
      simpa only [Fin.snoc_castSucc] using ht j
    · intro j
      change Fin 1 at j
      have hj : Fin.natAdd 16 j = Fin.last 16 := by
        rw [Subsingleton.elim j (0 : Fin 1)]
        rfl
      change σ (Fin.snoc (α := fun _ => Fin N) i l (Fin.natAdd 16 j)) = sc ∧
        c.length • k (Fin.snoc (α := fun _ => Fin N) i l (Fin.natAdd 16 j)) = a.scalar
      simpa only [hj, Fin.snoc_last] using hl

private theorem orderedAt_all_ae {v u : x.H.E} (h : OrderedMomentumEq A v u) (N : ℕ) :
    ∀ᵐ k : Shell N ∂volume,
      ∀ (odd : Bool) (n : ℕ) (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N)),
        OrderedAt A v u odd n ((k ∘ π) ∘ Fin.cast hN) := by
  apply ae_all_iff.mpr
  intro odd
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro hN
  subst N
  apply ae_all_iff.mpr
  intro π
  exact (Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (orderedAt_ae A h odd n)

/-- On the exact occupied support, equality in the ordered momentum rows
determines the complete symmetric Fock vector. -/
theorem determines (v u : x.H.E) (hv : IsOccupied A v) (hu : IsOccupied A u)
    (h : OrderedMomentumEq A v u) : v = u := by
  apply wave_extensionality x.F
  intro N
  have hs (w : x.H.E) :
      ∀ᵐ k : Shell N ∂volume, ∀ (π : Equiv.Perm (Fin N)) σ,
        x.F.wave N w (k ∘ π) (σ ∘ π) = x.F.wave N w k σ :=
    ae_all_iff.mpr fun π => (x.F.valid N w).2.1 π
  filter_upwards [hv N, hu N, orderedAt_all_ae A h N, hs v, hs u] with k hvk huk hk hvπ huπ
  funext σ
  by_cases ho : Occupied A c k σ
  · obtain ⟨odd, n, hN, π, hm, j, τ, hspin⟩ := occupied_orderedCover A ho
    subst N
    change σ ∘ π = insertSpins odd τ j at hspin
    have he := hk odd n rfl π hm j τ
    change x.F.wave (16 + scalarCount odd + n) v (k ∘ π) (insertSpins odd τ j) =
      x.F.wave (16 + scalarCount odd + n) u (k ∘ π) (insertSpins odd τ j) at he
    rw [← hspin, hvπ π σ, huπ π σ] at he
    exact he
  · exact (not_ne_iff.mp fun hn => ho (hvk σ hn)).trans
      (not_ne_iff.mp fun hn => ho (huk σ hn)).symm

section Jacobian

open scoped Matrix

private theorem rotate_norm {g : Mat3} (hg : spinFrame g) (u : Space3) :
    ‖rotate g u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : g.mulVec u ⬝ᵥ g.mulVec u = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hg.1, Matrix.one_mulVec]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [pow_two, dotProduct, rotate, WithLp.ofLp_toLp] using h

private def center (a : Row) : Space3 :=
  (16 : ℝ)⁻¹ • (a.momentum - a.scalar)

private theorem center_measurable : Measurable center := by
  unfold center Row.momentum Row.scalar
  fun_prop

private def offset (a : Row) (j : Fin 16) : Space3 := (A.momenta a).1 j - center a

private theorem offset_measurable (j : Fin 16) : Measurable (fun a => offset A a j) := by
  have hm : Measurable A.momenta := (A.measurable false).2.2
  exact ((measurable_pi_apply j).comp hm.fst).sub center_measurable

private theorem offset_eq (a : Row) (j : Fin 16) :
    offset A a j = A.scale a • rotate a.frame (shape a.shape j) := by
  change center a + A.scale a • rotate a.frame (shape a.shape j) - center a = _
  exact add_sub_cancel_left _ _

private def scaleRep (a : Row) : ℝ := ∑ j : Fin 16, ‖offset A a j‖

private theorem scaleRep_measurable : Measurable (scaleRep A) :=
  Finset.measurable_sum _ fun j _ => (offset_measurable A j).norm

private theorem scaleRep_eq {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    scaleRep A a = A.scale a := by
  have hr := A.regular odd a ha
  have hs := hr.2.2.2.2.2.2.2.2.1
  unfold scaleRep
  simp_rw [offset_eq, norm_smul, Real.norm_of_nonneg hs.le, rotate_norm hr.1]
  rw [← Finset.mul_sum, hr.2.2.2.2.2.2.2.1, mul_one]

/-- The chart's scale is determined measurably on the stated domain by
the centred TT momenta and their normalized shape. -/
theorem scale_aemeasurable (odd : Bool) :
    AEMeasurable A.scale ((rows μ odd).restrict (A.domain odd)) :=
  (scaleRep_measurable A).aemeasurable.congr
    ((ae_restrict_mem (A.measurableDomain odd)).mono fun _ h => scaleRep_eq A h)

private def directions (a : Row) : Order := fun j =>
  (scaleRep A a)⁻¹ • offset A a j

private theorem directions_measurable : Measurable (directions A) :=
  Measurable.of_eval fun j => (scaleRep_measurable A).inv.smul (offset_measurable A j)

private theorem directions_eq {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (j : Fin 16) :
    directions A a j = rotate a.frame (shape a.shape j) := by
  have hs := (A.regular odd a ha).2.2.2.2.2.2.2.2.1
  rw [directions, scaleRep_eq A ha, offset_eq, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private def slopeRep (a : Row) : ℝ :=
  ∑ j : Fin 16, ⟪(A.momenta a).1 j, directions A a j⟫_ℝ / ‖(A.momenta a).1 j‖

private theorem slopeRep_measurable : Measurable (slopeRep A) := by
  have hm : Measurable A.momenta := (A.measurable false).2.2
  apply Finset.measurable_sum
  intro j _
  have hleg : Measurable (fun a => (A.momenta a).1 j) := (measurable_pi_apply j).comp hm.fst
  have hdir : Measurable (fun a => directions A a j) :=
    (measurable_pi_apply j).comp (directions_measurable A)
  exact (hleg.inner hdir).div hleg.norm

private theorem hasDerivAt_norm_of_ne {g : ℝ → Space3} {v : Space3} {t : ℝ}
    (hg : HasDerivAt g v t) (hn : ‖g t‖ ≠ 0) :
    HasDerivAt (fun u => ‖g u‖) (⟪g t, v⟫_ℝ / ‖g t‖) t := by
  have h := hg.norm_sq.sqrt (pow_ne_zero 2 hn)
  have he : (fun u => Real.sqrt (‖g u‖ ^ 2)) = fun u => ‖g u‖ :=
    funext fun u => Real.sqrt_sq (norm_nonneg (g u))
  rw [he, Real.sqrt_sq (norm_nonneg (g t)), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

private theorem slopeRep_eq {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    slopeRep A a = deriv (height (shape a.shape) a) (A.scale a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hleg⟩ := A.regular odd a ha
  have hr : 0 ≤ r s.1 := by unfold r; positivity
  symm
  apply HasDerivAt.deriv
  unfold height slopeRep
  apply HasDerivAt.fun_sum
  intro j _
  have hf : HasDerivAt (legs (shape a.shape) a · j) (rotate a.frame (shape a.shape j)) (A.scale a) := by
    unfold legs
    simpa only [center, one_smul] using! (((hasDerivAt_id' (A.scale a)).smul_const
      (rotate a.frame (shape a.shape j))).const_add (center a))
  have hn : ‖legs (shape a.shape) a (A.scale a) j‖ ≠ 0 :=
    ((Real.rpow_nonneg hr _).trans_lt (hleg j)).ne'
  rw [directions_eq A ha]
  exact hasDerivAt_norm_of_ne hf hn

/-- The radial height derivative is measurable on each domain using only
the chart's measured coordinates, without a measurability premise on the
parametrization of the shape function. -/
theorem slope_aemeasurable (odd : Bool) :
    AEMeasurable (fun a => deriv (height (shape a.shape) a) (A.scale a))
      ((rows μ odd).restrict (A.domain odd)) :=
  (slopeRep_measurable A).aemeasurable.congr
    ((ae_restrict_mem (A.measurableDomain odd)).mono fun _ h => slopeRep_eq A h)

theorem jacobianWeight_aemeasurable (odd : Bool)
    (h : AEMeasurable (fun a => A.density a.shape) ((rows μ odd).restrict (A.domain odd))) :
    AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)) :=
  ((h.mul ((scale_aemeasurable A odd).pow_const 44)).div (slope_aemeasurable A odd)).ennreal_ofReal

/-- The entire remaining measurability obligation is the shape density
evaluated on the chart domain, with the original row measure. -/
theorem jacobianWeight_aemeasurable_iff (odd : Bool) :
    AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)) ↔
      AEMeasurable (fun a => A.density a.shape) ((rows μ odd).restrict (A.domain odd)) := by
  refine ⟨fun h => ?_, jacobianWeight_aemeasurable A odd⟩
  have hrep := (h.ennreal_toReal.mul (slope_aemeasurable A odd)).div
    ((scale_aemeasurable A odd).pow_const 44)
  apply hrep.congr
  filter_upwards [ae_restrict_mem (A.measurableDomain odd)] with a ha
  obtain ⟨δ, hδ, hdata⟩ := A.changeOfVariables
  have hderiv := (hdata odd).1 a ha |>.2
  have hs := (A.regular odd a ha).2.2.2.2.2.2.2.2.1
  have hd : 0 < deriv (height (shape a.shape) a) (A.scale a) := hδ.trans_le hderiv
  change (jacobianWeight A a).toReal * deriv (height (shape a.shape) a) (A.scale a) /
      (A.scale a)^44 = A.density a.shape
  rw [jacobianWeight, ENNReal.toReal_ofReal (jacobian_pos A ha).le]
  unfold jacobian
  rw [div_mul_cancel₀ _ hd.ne', mul_div_cancel_right₀ _ (pow_pos hs _).ne']

theorem orderedCoordinates_of_density
    (h : ∀ odd, AEMeasurable (fun a => A.density a.shape) ((rows μ odd).restrict (A.domain odd))) :
    OrderedCoordinates (c := c) (x := x) A where
  jacobianMeasurable odd := jacobianWeight_aemeasurable A odd (h odd)
  determines := determines A

end Jacobian

end QG.Scalar.Microscopic.PhysicalPolygonReconstruction
