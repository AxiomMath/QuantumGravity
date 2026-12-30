import QG.Scalar.Scattering.Products.FieldHigh
import QG.Scalar.Scattering.Products.FieldMarkPhase
import QG.Scalar.Scattering.Products.FieldDividedLow
import QG.Scalar.Scattering.Transport.FieldExpansion
import QG.Scalar.Scattering.Products.FieldOneGroup
import QG.Scalar.Scattering.Products.OrderedComparison
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

/-! Exact field remainders at lengths zero and one, on the physical
registration. No regularity of the inverse residue is required. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Canonical.LogMass Canonical.RadialGroup
open private config_total from QG.Boson.Removal.Extension
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
  {z : Residues p f w} {A : CollisionData} {full : Bool}
  (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = (lateShear c).boundary S B)
  (ha : Assigned x f) (hz : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
  (hgen : GeneratorLaw p A full) (M : Ends z)

private theorem empty_inject (p : Packets x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (g : Fin 0 → Amp) :
    p.inject 0 (invariant c (productLabel g)) = x.F.o := by
  apply eqByTotal (config_total S)
  intro h
  have h₁ := ordered_product_pair p S hF (g := g) (fun i => Fin.elim0 i) h
  simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, one_smul,
    Finset.univ_eq_empty, Finset.prod_empty] at h₁
  rw [h₁, hF]
  change 1 = ⟪S.expVec (configuration h), S.vac⟫_ℂ
  rw [Sectors.vac, S.coherent_pair (config_valid h) zero_amplitude]
  simp [pairAmp]

include ha hgen in
theorem fieldError_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (j : Fin 0 → MarkKind) (out : Bool) (t : ℝ) (g : Fin 0 → Amp) :
    fieldError M (some j) out t (invariant c (productLabel g)) = 0 := by
  have hv := finiteCount_mono (show 0 ≤ 1 by decide)
    (inject_finiteCount p (ordered_productPacket c (g := g) (fun i => Fin.elim0 i)))
  rw [fieldError, datedEnergyColumn, Ends.column, fieldDivided_zero, field_spectral_vacuum ha,
    Spectral.free_fixed x.F (vacuum_energy x.F), fieldReference, collision_low hgen _ hv,
    empty_inject p S hF, sub_self]

include hx ha hz in
private theorem incident_graph (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    Graph (z.D j g) x.o (z.vacuum j g) := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = _
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = S.vac := by
    rw [← ho]
    exact fieldMap_preserves_vacuum ha
  rw [hz, z.operator j g hg, ← graph_markOperator]
  exact cutMark_graph (lateShear c) S B hx hJ w j hg

include hx ha hz hgen in
theorem fieldError_one (j : Fin 1 → MarkKind) (out : Bool) (t : ℝ) (g : Fin 1 → Amp)
    (hg : Annular (g 0)) :
    fieldError M (some j) out t (invariant c (productLabel g)) =
      x.F.free (-t) (x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖)
        (fockHighCountProjection x.F
          (x.energyMap (z.vacuum (j 0) (z.undo (j 0) (g 0)))))) := by
  have hprod : productLabel g = oneBody (g 0) := by
    funext k i
    simp only [productLabel, Fintype.prod_unique, oneBody]
    rfl
  have hu := (z.positive (j 0) (g 0) hg.1).2.1
  have hd := fieldDivided_one M j t g hg
    (incident_graph S B hx ha hz _ (incident_valid z (j 0) t hg.1))
  have ht := spectral_cutMark_freeFlight p S B hx ha (j 0) t hu
  have hp := field_single_pole z (j 0) hg.1
  rw [fieldError, datedEnergyColumn, Ends.column, hd, fieldReference, hprod]
  rw [hz] at hp ⊢
  rw [← field_centered_phase ha t _ _ ht hg.1 hp, map_sub (x.F.free (-t)),
    show x.F.free (-t) (x.F.free t (p.single (g 0))) = p.single (g 0) from
      by simpa only [neg_neg] using free_cancel x (-t) (p.single (g 0)),
    collision_low hgen _ (inject_finiteCount p (ordered_oneBody_cartesian c hg.1))]
  rfl

include hx ha hz hgen in
theorem fieldExpansion_of_multiple (ϑ : Cutoff)
    (hm : ∀ n ≥ 2, ∀ (j : Fin n → MarkKind) (out : Bool) (g : Fin n → Amp),
      (∀ i, Annular (g i)) → FieldApproximation x (FieldOutput x ϑ) out
        (fun t => fieldError M (some j) out t (invariant c (productLabel g)))) :
    FieldExpansion M ϑ := by
  intro n j out g hg
  match n with
  | 0 =>
    have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
    simp_rw [fieldError_zero ha hgen M S hF]
    intro ε hε
    refine ⟨0, .split ⟨0, fun n _ _ => ?_, fun n => ⟨0, ⟨fun _ _ => by simp, fun _ _ => rfl⟩,
      fun t => ?_⟩⟩, .of_forall (fun _ => by simpa using hε.le)⟩
    · rw [hF]
      exact Fields.wave_zero S n
    · rw [hF]
      exact (Fields.wave_zero S n).trans (.of_forall fun k => funext fun i => by simp [splitSector])
  | 1 =>
    simp_rw [fieldError_one S B hx ha hz hgen M j out _ g (hg 0)]
    intro ε hε
    obtain ⟨v, hv, h⟩ := field_one_group x out
      (fockHighCountProjection_wave_low x.F (by decide : 0 < 2)
        (x.energyMap (z.vacuum (j 0) (z.undo (j 0) (g 0)))))
      (fockHighCountProjection_wave_low x.F (by decide : 1 < 2) _) ε hε
    exact ⟨v, .split hv, h⟩
  | n+2 => exact hm (n+2) (by omega) j out g hg

end QG.Scalar.Scattering
