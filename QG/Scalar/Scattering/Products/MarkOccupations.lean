import QG.Scalar.Scattering.Products.MarkLine
import QG.Scalar.Scattering.Products.MarkSingle
import QG.Scalar.Scattering.Products.PoleVacuumSingle
import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

/-! The two occupations of the cut vacuum column. The quadratic Wick
part is on the pair sector, so complexification leaves the entire
one-particle projection equal to the input. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension
open private single_coherent_pair from QG.Scalar.Scattering.Products.PoleVacuumSingle
open private quadratic_vacuum_graph_two from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

variable {c : Constants} {x : Realized c}
  (p : Packets x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
  (hF : x.F = S.fock c.hbar)
include hF

set_option maxHeartbeats 800000 in
theorem cutLine_pair_column {g : Amp} (hg : Amplitude g) :
    let Q := (A.form (shift g)).quadraticPart
    ∃ q, Graph (Q.stoneSpectrum S B).operator S.vac q ∧
      (∀ n, n ≠ 2 → x.F.wave n q =ᵐ[volume] 0) ∧
      cutLine A S B g = p.single g + (-Complex.I / (c.hbar : ℂ)) • q := by
  intro Q
  obtain ⟨q, hq, hcoef, hzero⟩ := quadratic_vacuum_graph_two S B Q rfl rfl
  refine ⟨q, hq, ?_, eqByTotal (config_total S) ?_⟩
  · rw [hF]
    exact hzero
  intro u
  simp only [(cutLine_spec A S B hg).2 u, inner_add_right, inner_smul_right,
    single_coherent_pair p S hF hg (config_valid u), hcoef]
  simp only [Q, WickForm.quadraticPart, A.form_B, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem cutLine_counts {g : Amp} (hg : Amplitude g) :
    x.F.number.P {1} (cutLine A S B g) = p.single g ∧ finiteCount x 2 (cutLine A S B g) := by
  classical
  obtain ⟨q, -, hzero, he⟩ := cutLine_pair_column p A S B hF hg
  have hq : x.F.number.P {1} q = 0 := by
    apply wave_extensionality x.F
    intro n
    have hz : x.F.wave n 0 =ᵐ[volume] 0 := by
      rw [hF]
      exact Fields.wave_zero S n
    refine EventuallyEq.trans ?_ hz.symm
    have hc := x.F.count {1} (measurableSet_singleton _) n q
    by_cases hn : n = 1
    · subst n
      filter_upwards [hc, hzero 1 (by decide)] with k hk h0
      simpa only [Set.mem_singleton_iff, Nat.cast_one, ite_true, h0] using hk
    · filter_upwards [hc] with k hk
      simpa only [Set.mem_singleton_iff, Nat.cast_eq_one, ite_eq_right hn, Pi.zero_apply] using hk
  have hp := (single_range p _).mpr ⟨g, hg, rfl⟩
  have hps : finiteCount x 2 (p.single g) := (finiteCount_iff _ _).mpr fun n hn =>
    (finiteCount_iff _ _).mp (single_count p hg) n (by omega)
  have hqs : finiteCount x 2 q := (finiteCount_iff _ _).mpr fun n hn => hzero n (ne_of_gt hn)
  rw [he]
  constructor
  · rw [map_add, map_smul, hp, hq, smul_zero, add_zero]
  · unfold finiteCount at *
    rw [map_add, map_smul, hps, hqs]

theorem cutMark_counts (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    x.F.number.P {1} (cutMark A S B j g) = p.single g ∧ finiteCount x 2 (cutMark A S B j g) :=
  markComplex_counts p _ (fun _ hf => cutLine_counts p A S B hF hf) j hg

end QG.Scalar.Scattering
