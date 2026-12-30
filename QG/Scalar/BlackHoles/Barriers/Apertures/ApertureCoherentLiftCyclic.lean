import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftTransport
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftIncident

/-! Packet-word cyclicity from the actual coherent closure and complex packet scaling. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.Recognition
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private sourceCoherent_inner from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical
open private sectorWeyl_column from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftTransport
open private mem_closed_of_total from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftIncident

set_option maxHeartbeats 800000

private theorem continuous_of_continuous_gram {α X : Type*} [TopologicalSpace α]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] (f : α → X)
    (h : Continuous (fun p : α × α => ⟪f p.1, f p.2⟫_ℂ)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let d (t : α) := Real.sqrt ((⟪f t, f t⟫_ℂ).re - 2 * (⟪f t, f a⟫_ℂ).re + (⟪f a, f a⟫_ℂ).re)
  have hd : Continuous d :=
    (((Complex.continuous_re.comp (h.comp (continuous_id.prodMk continuous_id))).sub
      (continuous_const.mul (Complex.continuous_re.comp (h.comp (continuous_id.prodMk continuous_const))))).add
      continuous_const).sqrt
  have he (t : α) : dist (f t) (f a) = d t := by
    unfold d
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (f t - f a)), norm_sub_sq (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ) (f t), norm_sq_eq_re_inner (𝕜 := ℂ) (f a)]
    rfl
  change Tendsto f (𝓝 a) (𝓝 (f a))
  rw [tendsto_iff_dist_tendsto_zero, show (fun t => dist (f t) (f a)) = d from funext he,
    ← (he a).symm.trans (dist_self (f a))]
  exact hd.continuousAt

private theorem list_of_span {α V : Type*} [AddCommGroup V] [Module ℂ V] (f : α → V)
    (hscale : ∀ (c : ℂ) (p : α), ∃ q, f q = c • f p) {v : V} (hv : v ∈ Submodule.span ℂ (range f)) :
    ∃ l : List α, (l.map f).sum = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨p, rfl⟩ := hv
      exact ⟨[p], by simp⟩
  | zero => exact ⟨[], rfl⟩
  | add v w hv hw ihv ihw =>
      obtain ⟨p, hp⟩ := ihv
      obtain ⟨q, hq⟩ := ihw
      exact ⟨p ++ q, by simp [hp, hq]⟩
  | smul c v hv ih =>
      obtain ⟨p, hp⟩ := ih
      let g := fun a => (hscale c a).choose
      have hg (a : α) : f (g a) = c • f a := (hscale c a).choose_spec
      have hmap (p : List α) : ((p.map g).map f).sum = c • (p.map f).sum := by
        induction p with
        | nil => simp
        | cons a p ih => simp only [List.map_cons, List.sum_cons, hg, ih, smul_add]
      exact ⟨p.map g, (hmap p).trans (congrArg (c • ·) hp)⟩

section Cyclic

variable {H P N W : Hilbert} {hbar : ℝ} (F : Fock H hbar) (J : Split H P N)
  {V : Submodule ℂ OneParticle}

private theorem coherentColumn_continuous (z : P.E) : Continuous (fun v : V => coherentColumn F J (v, z)) := by
  apply continuous_of_continuous_gram
  have h (p : V × V) :
      ⟪coherentColumn F J (p.1, z), coherentColumn F J (p.2, z)⟫_ℂ =
        Complex.exp ⟪p.1, p.2⟫_ℂ * ⟪z, z⟫_ℂ :=
    sourceCoherent_inner F J (p.1, z) (p.2, z)
  simp only [h]
  have h₁ : Continuous (Prod.fst : V × V → V) := continuous_fst
  have h₂ : Continuous (Prod.snd : V × V → V) := continuous_snd
  have hinner : Continuous (fun p : V × V => ⟪p.1, p.2⟫_ℂ) :=
    Continuous.inner (𝕜 := ℂ) (E := V) (α := V × V) (f := Prod.fst) (g := Prod.snd) h₁ h₂
  exact (Complex.continuous_exp.comp hinner).mul continuous_const

variable {α : Type} {packet : Set α} (a : α → V)
  (enter : W.E ≃ₗᵢ[ℂ] CoherentSector F J V) (input : α → Op W)
  (hin : ∀ p ∈ packet, ∀ v, enter (input p v) = sectorWeyl F J (a p) (enter v))

include hin in
private theorem coherent_word (g : List packet) (z : P.E) :
    ∃ d : ℂ, d ≠ 0 ∧
      QG.Canonical.Horizontal.word input (g.map Subtype.val)
        (enter.symm (coherentColumn F J (0, z))) =
      d • enter.symm (coherentColumn F J ((g.map fun p => a p.val).sum, z)) := by
  induction g with
  | nil =>
      exact ⟨1, one_ne_zero, by simp [QG.Canonical.Horizontal.word, one_apply_eq_self]⟩
  | cons p g ih =>
      obtain ⟨d, hd, he⟩ := ih
      let v := (g.map fun q => a q.val).sum
      let b := Complex.exp (-⟪a p.val, a p.val⟫_ℂ / 2 - ⟪a p.val, v⟫_ℂ)
      refine ⟨d * b, mul_ne_zero hd (Complex.exp_ne_zero _), ?_⟩
      apply enter.injective
      change enter (input p.val (QG.Canonical.Horizontal.word input (g.map Subtype.val)
        (enter.symm (coherentColumn F J (0, z))))) =
        enter ((d * b) • enter.symm (coherentColumn F J (a p.val + v, z)))
      let k := coherentColumn F J (v, z)
      let q := coherentColumn F J (a p.val + v, z)
      let u := QG.Canonical.Horizontal.word input (g.map Subtype.val)
        (enter.symm (coherentColumn F J (0, z)))
      let A := sectorWeyl F J (a p.val)
      have hshift : A k = b • q := sectorWeyl_column F J (a p.val) (v, z)
      have henter (r : ℂ) (w : CoherentSector F J V) : enter (r • enter.symm w) = r • w :=
        (enter.map_smul r (enter.symm w)).trans (congrArg (r • ·) (enter.apply_symm_apply w))
      calc
        enter (input p.val u) = A (enter u) := hin p.val p.property u
        _ = A (enter (d • enter.symm k)) := congrArg (fun w => A (enter w)) he
        _ = A (d • k) := congrArg A (henter d k)
        _ = d • A k := A.map_smul d k
        _ = d • (b • q) := congrArg (d • ·) hshift
        _ = (d * b) • q := smul_smul d b q
        _ = enter ((d * b) • enter.symm q) := (henter (d * b) q).symm

include hin in
/-- A complex-scalable, total packet family generates the whole incident
carrier from the enlarged seed by the canonical Weyl words. -/
theorem physicalCyclic (ha : Total (fun p : packet => a p.val))
    (hscale : ∀ (c : ℂ) (p : packet), ∃ q : packet, a q.val = c • a p.val) :
    Dense (Submodule.span ℂ {v | ∃ g : List α, (∀ p ∈ g, p ∈ packet) ∧
      ∃ z, v = QG.Canonical.Horizontal.word input g
        (enter.symm (coherentColumn F J ((0 : V), z)))} : Set W.E) := by
  let D := Submodule.span ℂ {v | ∃ g : List α, (∀ p ∈ g, p ∈ packet) ∧
    ∃ z, v = QG.Canonical.Horizontal.word input g (enter.symm (coherentColumn F J ((0 : V), z)))}
  have h (p : V × P.E) : enter.symm (coherentColumn F J p) ∈ D.topologicalClosure := by
    let m := fun v : V => enter.symm (coherentColumn F J (v, p.2))
    have hm : Continuous m := enter.symm.continuous.comp (coherentColumn_continuous F J p.2)
    have hs : (Submodule.span ℂ (range fun q : packet => a q.val) : Set V) ⊆
        m ⁻¹' (D.topologicalClosure : Set W.E) := by
      intro v hv
      obtain ⟨g, hg⟩ := list_of_span (fun q : packet => a q.val) hscale hv
      obtain ⟨d, hd, he⟩ := coherent_word F J a enter input hin g p.2
      rw [hg] at he
      have hinD : d • m v ∈ D := by
        rw [← he]
        refine Submodule.subset_span ⟨g.map Subtype.val, ?_, p.2, rfl⟩
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        exact i.property
      exact D.le_topologicalClosure ((D.smul_mem_iff hd).mp hinD)
    exact closure_minimal hs (D.isClosed_topologicalClosure.preimage hm)
      (((totalSpan _).mp ha) p.1)
  have hfull (v : W.E) : v ∈ D.topologicalClosure := by
    have hv := mem_closed_of_total (column_total (sourceCoherent F J : V × P.E → N.E))
      enter.symm.toLinearIsometry.toContinuousLinearMap D.topologicalClosure
      D.isClosed_topologicalClosure h (enter v)
    exact (enter.symm_apply_apply v) ▸ hv
  change Dense (D : Set W.E)
  intro v
  rw [← Submodule.topologicalClosure_coe]
  exact hfull v

end Cyclic
end QG.Scalar.Barriers.ApertureCoherentLift
