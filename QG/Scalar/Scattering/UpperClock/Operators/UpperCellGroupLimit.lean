import QG.Scalar.Scattering.UpperClock.Operators.UpperCellLimit
import QG.Scalar.Scattering.UpperClock.Operators.UpperFiniteCountLimit
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! Free conjugation of the realized fixed-cell groups at both signed ends. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition LogMass RadialDelay RadialGroup QG.Scalar.Scattering

open private countCore countP mem_countCore cellCountP from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private times_neBot free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private upperCellCount_fixes cellCollisionColumn cellCollisionColumn_eq
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellLimit
open private generator_cell_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}
variable {p : Packets x} {A : CollisionData}

private def upperFreeUnitary (x : Realized c) (t : ℝ) : Unitary x.H x.H :=
  QG.Spectral.unitaryPhase x.F.energy (forwardBB c.hbar t) (by
    rw [forwardWave, ← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem upperFreeUnitary_symm (t : ℝ) (v : x.H.E) :
    (upperFreeUnitary x t).symm v = x.F.free (-t) v := by
  apply (upperFreeUnitary x t).injective
  exact ((upperFreeUnitary x t).apply_symm_apply v).trans (free_cancel x t v).symm

private theorem upperFreeUnitary_count (t : ℝ) (n : ℕ) {v : x.H.E}
    (h : v ∈ countCore x n) : upperFreeUnitary x t v ∈ countCore x n := by
  apply (mem_countCore x n _).2
  change countP x n (x.F.free t v) = x.F.free t v
  rw [show countP x n (x.F.free t v) = x.F.free t (countP x n v) from
    delay_number_free_commute _ measurableSet_Iic t v]
  rw [show countP x n v = v from (mem_countCore x n v).mp h]

private def limitCompression (g : GeneratorLaw p A false) (j : ℕ) (hK : CollisionCellBound x M j)
    (out : Bool) (N : ℕ) : Op x.H :=
  ((if out then -(1/2) else 1/2 : ℝ) : ℂ) • (cellCountP x M j N * cellCollisionColumn g j N hK)

private theorem limitCompression_tendsto (g : GeneratorLaw p A false) (R : Data d V)
    (j : ℕ) (hK : CollisionCellBound x M j) (out : Bool) (N : ℕ) (v : x.H.E) :
    Tendsto (fun t => FiniteCount.conjugate (upperFreeUnitary x t)
      (upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N) v)
      (times out) (𝓝 (limitCompression g j hK out N v)) := by
  have h := (upperCellCountCut_free_tendsto g R j N hK out v).const_smul (-Complex.I)
  have he : (-Complex.I) • ((if out then -Complex.I / 2 else Complex.I / 2) •
      cellCountP x M j N (cellCollisionColumn g j N hK v)) = limitCompression g j hK out N v := by
    rw [smul_smul, limitCompression, smul_apply, mul_apply_eq_comp]
    congr 1
    cases out
    · simp only [Bool.false_eq_true, ite_false, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, neg_mul]
      rw [← mul_div_assoc, Complex.I_mul_I, neg_div, neg_neg]
    · simp only [ite_true, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, neg_mul_neg, neg_div]
      rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
  rw [he] at h
  refine h.congr fun t => ?_
  change (-Complex.I) • (x.F.free (-t) (Complex.I •
    upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N (x.F.free t v))) =
    (upperFreeUnitary x t).symm
      (upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N (x.F.free t v))
  rw [upperFreeUnitary_symm, map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private def upperCellLimitAction (g : GeneratorLaw p A false) (R : Data d V)
    (j : ℕ) (hK : CollisionCellBound x M j) (out : Bool) : FiniteCount.Action x.H := by
  let _ := times_neBot out
  let C := upperCellFiniteCountAction g R.frame (compressionCount_of_data R)
    R.total (carrier_star_eq_neg R.total) j hK
  apply C.of_conjugate_cutoff_limits (upperFreeUnitary x) (limitCompression g j hK out)
    (l := times out)
  · intro n
    exact isClosed_eq ((countP x n).continuous.sub continuous_id) continuous_const
  · exact fun t n v h => upperFreeUnitary_count t n h
  · intro t n v h
    rw [upperFreeUnitary_symm]
    exact upperFreeUnitary_count (-t) n h
  · exact limitCompression_tendsto g R j hK out

private theorem limitCompression_on_core (g : GeneratorLaw p A false)
    (j : ℕ) (hK : CollisionCellBound x M j) (out : Bool)
    {v w : x.H.E} {n : ℕ} (hn : finiteCount x n v)
    (h : Graph x.K.operator v w) :
    limitCompression g j hK out (n+1) (cellProjection x M j v) =
      (if out then -(1/2) else 1/2 : ℝ) • cellProjection x M j w := by
  let P := cellProjection x M j
  have hPv : P (P v) = P v :=
    DFunLike.congr_fun (cellProjection_idempotent x M j) v
  have hPw : P (P w) = P w :=
    DFunLike.congr_fun (cellProjection_idempotent x M j) w
  have hE : boundedEnergy x (c.mass * M.edge (j+1)) (P v) :=
    cellProjection_boundedEnergy x M j v
  have hn' : finiteCount x n (P v) := cellProjection_count x M j n hn
  have hh := generator_cell_graph (M := M) g j h
  have hwN := (hK.bound n hn' hE hh).1
  have hnv : finiteCount x (n+1) (P v) := QG.Scalar.Scattering.finiteCount_mono (by omega) hn'
  have hw := cellCollisionColumn_eq g j (n+1) hK hPv hnv hh
  rw [limitCompression, smul_apply, mul_apply_eq_comp, hw, upperCellCount_fixes j (n+1) hPw hwN,
    Complex.coe_smul]

private theorem upperCellLimitAction_eq (g : GeneratorLaw p A false) (R : Data d V)
    (j : ℕ) (hK : CollisionCellBound x M j) (out : Bool) (s : ℝ) (v : x.H.E) :
    let q : ℝ := if out then -1/2 else 1/2
    (upperCellLimitAction g R j hK out).unitaryGroup s (cellProjection x M j v) =
      collision x (q*s) (cellProjection x M j v) := by
  let B := upperCellLimitAction g R j hK out
  let P := cellProjection x M j
  let q : ℝ := if out then -1/2 else 1/2
  obtain ⟨S, hS⟩ := Boson.stone_exists B.unitaryGroup B.unitaryGroup_add B.unitaryGroup_continuous
  have hgraph v w : Graph x.K.operator v w → Graph S.operator (P v) (q • P w) := by
    intro h
    have hom : Continuous (fun z : x.H.E × x.H.E => (P z.1, q • P z.2)) := by fun_prop
    have hclosed : IsClosed ((S.operator.graph : Set (x.H.E × x.H.E))) :=
      (S.real id measurable_id).isClosed
    apply graphMem.mpr
    apply closure_minimal _ (hclosed.preimage hom) ((g.2.2.1 _ _).mp h)
    intro z hz
    rcases z with ⟨u,y⟩
    obtain ⟨n, _, _, hn⟩ := hz.1
    have hc : P u ∈ B.core n := (mem_countCore x n _).mpr (cellProjection_count x M j n hn)
    have hd := B.unitaryGroup_hasDerivAt_zero hc
    change HasDerivAt (fun t => B.unitaryGroup t (P u))
      (Complex.I • limitCompression g j hK out (n+1) (P u)) 0 at hd
    rw [limitCompression_on_core g j hK out hn hz.2] at hd
    exact graphMem.mp ((hS.2 _ _).mp (by simpa only [q, P, neg_div] using hd))
  have hKstone := stoneOfGroup x.K (fun t v => rfl : ∀ t v,
    collisionUnitary x t v = x.K.bounded (wave t) v)
  have he := stone_group_intertwines hKstone hS P q hgraph s v
  have hcomm := collision_energy g (q*s) _ (cellEvent_measurable c M j) v
  change collision x (q*s) (P v) = P (collision x (q*s) v) at hcomm
  exact he.symm.trans hcomm.symm

/-- Hilbert-strong free ends on one physical energy cell for its constructed
untruncated upper group. -/
theorem upperCellGroup_free_tendsto (g : GeneratorLaw p A false) (R : Data d V)
    (j : ℕ) (hK : CollisionCellBound x M j) (out : Bool) (v : x.H.E) :
    let q : ℝ := if out then -1/2 else 1/2
    let C := upperCellFiniteCountAction g R.frame (compressionCount_of_data R)
      R.total (carrier_star_eq_neg R.total) j hK
    Tendsto (fun t => freeTranslate x (C.unitaryGroup 1) t (cellProjection x M j v))
      (times out) (𝓝 (collision x q (cellProjection x M j v))) := by
  let C := upperCellFiniteCountAction g R.frame (compressionCount_of_data R)
    R.total (carrier_star_eq_neg R.total) j hK
  let B := upperCellLimitAction g R j hK out
  have h := C.conjugate_group_tendsto B (upperFreeUnitary x)
    (fun _ _ => Iff.rfl) (fun t n _ hv => upperFreeUnitary_count t n hv)
    (limitCompression_tendsto g R j hK out) 1 (cellProjection x M j v)
  rw [upperCellLimitAction_eq g R j hK out 1 v, mul_one] at h
  exact h.congr fun t => by rw [upperFreeUnitary_symm]; rfl

end QG.Canonical.UpperClock
