import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCutSupport
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCutRank
import QG.Scalar.BlackHoles.Records.Memory.Leakage
import QG.Scalar.BlackHoles.Records.Memory.Flagged

/-! The same stopped blank and a single Born test bound every tape cut. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

/-- The all-zero string of the actual tape, in its own digit coordinates. -/
def zeroTapeString (P : Tape) : P.String := fun j => ⟨0, P.positive j⟩

/-- The Born test on the full tape, with no guard or additional flags. -/
def zeroTapeProjection (P : Tape) : Op P.H := diag (zeroTapeString P)

theorem zeroTapeProjection_star (P : Tape) : IsStarProjection (zeroTapeProjection P) :=
  InnerProductSpace.isStarProjection_rankOne_self
    ((EuclideanSpace.basisFun P.String ℂ).norm_eq_one _)

private theorem zero_cut_read_mono {P : Tape} {d : Marginals P}
    (K : CutRead P d) (S : P.Part) (ρ : State P.H) :
    (ρ.read (zeroTapeProjection P)).re ≤
      (ρ.read (occupiedEffect K S {cut S (zeroTapeString P)})).re := by
  let T := zeroTapeProjection P
  let E := occupiedEffect K S {cut S (zeroTapeString P)}
  have hT : IsStarProjection T := zeroTapeProjection_star P
  have hE : IsStarProjection E := by
    dsimp only [E]
    rw [occupiedEffect_eq]
    exact split_left_projection (d.split S) (projector_star _)
  have hprod : E * T = T := by
    apply ContinuousLinearMap.ext
    intro v
    change E (⟪ket (zeroTapeString P), v⟫_ℂ • ket (zeroTapeString P)) = _
    rw [map_smul, cut_occupiedEffect_ket, ite_eq_left (Finset.mem_singleton_self _)]
    rfl
  have hprod' : T * E = T := by
    have hs := congrArg star hprod
    simpa only [star_mul, hE.isSelfAdjoint.star_eq, hT.isSelfAdjoint.star_eq] using hs
  have hsub := hT.sub_of_mul_eq_left hE hprod'
  have hp : 0 ≤ (ρ.read (E - T)).re := by
    refine HasSum.nonneg (fun j => ?_) (Complex.hasSum_re (readSum ρ (E - T)))
    change 0 ≤ (ev (ρ.vec j) (E - T)).re
    rw [projectionEv hsub, Complex.ofReal_re]
    exact sq_nonneg _
  change 0 ≤ (readFunctional ρ (E - T)).re at hp
  rw [map_sub, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

private theorem isometry_outer_image {H K : Hilbert} (I : Iso H K) (z : H.E) :
    isometry I (outer (I z) (I z)) = outer z z := by
  apply ContinuousLinearMap.ext
  intro v
  change I.toContinuousLinearMap.adjoint (outer (I z) (I z) (I v)) = _
  simp only [ScalarModel.outer, InnerProductSpace.rankOne_apply, I.inner_map_map, map_smul, adjointIso]

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The exact scalar premise on the stopped, separately installed vacuum run. -/
def ArmedBlankZeroBorn (V : Run Q r) (e : ℝ) : Prop :=
  1 - e ≤ (ev (V.engine.atTime V.engine.stop x.o)
    (V.line.deliver V.engine.stop (zeroTapeProjection Q.tape))).re

/-- Predual comparison to the vacuum of the very same tape implies the one
Born test needed below. -/
theorem armedBlankZeroBorn_of_predual (V : Run Q r) {e : ℝ}
    (he : predual V.read.blank (stateAt (zeroTapeString Q.tape)) ≤ e) :
    ArmedBlankZeroBorn V e := by
  have hnorm := predualBound V.read.blank (stateAt (zeroTapeString Q.tape)) zero_lt_one
    (zeroTapeProjection_star Q.tape).norm_le
  have hδ := (Complex.abs_re_le_norm _).trans (hnorm.trans (by simpa only [one_mul] using he))
  have hket : (stateAt (zeroTapeString Q.tape)).read (zeroTapeProjection Q.tape) = 1 := by
    let a := zeroTapeString Q.tape
    rw [show (stateAt a).read (zeroTapeProjection Q.tape) =
      ev (ket a) (zeroTapeProjection Q.tape) from pureRead _ _ _]
    rw [projectionEv (zeroTapeProjection_star Q.tape)]
    have hv : zeroTapeProjection Q.tape (ket a) = ket a := by
      change ⟪ket a, ket a⟫_ℂ • ket a = _
      rw [ket_inner, ite_eq_left rfl, one_smul]
    rw [hv, show ‖ket a‖ = 1 from (EuclideanSpace.basisFun Q.tape.String ℂ).norm_eq_one a]
    norm_num
  rw [Complex.sub_re, hket, Complex.one_re, abs_le] at hδ
  change 1 - e ≤ _
  rw [← V.armedBlank]
  linarith only [hδ.1]

/-- The actual blank on any literal cut has small entropy under the single
stopped all-zero test. The dimension comes from the final charged tape. -/
theorem armedBlank_cut_entropy_of_zeroBorn (V : Run Q r) (S : Q.tape.Part) {e : ℝ}
    (he : 0 < e) (hhalf : e ≤ 1 / 2) (hborn : ArmedBlankZeroBorn V e) :
    ∃ t, V.read.d.size V.read.blank S t ∧
      0 ≤ t ∧ t ≤ binaryEntropy e + e * Real.log (centralFinalCutLabels V S).card := by
  let L := centralFinalCutLabels V S
  let K := V.occupiedRead.coords
  let I := occupiedIso K L
  let a := cut S (zeroTapeString Q.tape)
  have ha : a ∈ L := by
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp [a, cutNumber, Canonical.BodyLaunch.cut, zeroTapeString]
  let j : ↥L := ⟨a, ha⟩
  let z : (Register ↥L).E := ket j
  have hz : ‖z‖ = 1 := (EuclideanSpace.basisFun ↥L ℂ).norm_eq_one j
  obtain ⟨σ, hσ⟩ := channelState (V.read.d.split S).left V.read.blank
  have hm : Reduced (V.read.d.read S) V.read.blank σ := fun T => (hσ T).symm
  obtain ⟨τ, hτ⟩ := occupied_compress K L (centralFinalCutLabels_blank V S) hm
  have hI : I z = K.layout S (ket a) := by
    change K.layout S (labelInclusion L (ket j)) = _
    rw [labelInclusion, labelIso_ket]
    rfl
  have hcut : occupiedEffect K S {a} = V.read.d.read S (outer (I z) (I z)) := by
    unfold occupiedEffect occupiedProjection
    rw [Finset.sum_singleton, hI]
    congr 1
    change isometry (K.layout S).symm.toLinearIsometry (outer (ket a) (ket a)) = _
    have heq := isometry_outer_image (K.layout S).symm.toLinearIsometry (K.layout S (ket a))
    change isometry _ (outer ((K.layout S).symm (K.layout S (ket a)))
      ((K.layout S).symm (K.layout S (ket a)))) = _ at heq
    rwa [LinearIsometryEquiv.symm_apply_apply] at heq
  have hprob :
      (V.read.blank.read (occupiedEffect K S {a})).re = (τ.read (outer z z)).re := by
    rw [hcut, ← hm, hτ, isometry_outer_image]
  have hborn' : 1 - e ≤ (V.read.blank.read (zeroTapeProjection Q.tape)).re := by
    rw [V.armedBlank]
    exact hborn
  have hleak := entropy_small_leak τ z hz he hhalf
    ((hborn'.trans (zero_cut_read_mono K S V.read.blank)).trans_eq hprob)
  change entropy τ ≤ binaryEntropy e + e * Real.log
    (Module.finrank ℂ (EuclideanSpace ℂ ↥L) : ℝ) at hleak
  rw [finrank_euclideanSpace, Fintype.card_coe] at hleak
  exact ⟨entropy τ, ⟨σ, hm, (EntropyRead_isometry I hτ _).mpr (finiteEntropy τ)⟩,
    ENNReal.toReal_nonneg, hleak⟩

/-- Uniform normalized blank budget for all dates on the charged run. -/
theorem armedBlank_all_cut_entropy_of_zeroBorn (V : Run Q r) {e M₀ : ℝ}
    (he : 0 < e) (hhalf : e ≤ 1 / 2) (hborn : ArmedBlankZeroBorn V e)
    (U : Refinement) (hU : Q.uniform U) (hcharge : V.charge ε)
    (hR : 1 ≤ R) (hε : ε ≤ 1 / 8) (hM : 0 ≤ M₀)
    (hstart : massLevel d R Q.start / R ≤ M₀) (S : Q.tape.Part) :
    ∃ t, V.read.d.size V.read.blank S t ∧ 0 ≤ t ∧
      t / R ^ 2 ≤ (binaryEntropy e + e *
        (((U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) +
          2 * Real.log 2) * R ^ (9 / 4 : ℝ))) / R ^ 2 := by
  obtain ⟨t, ht, h₀, hb⟩ := armedBlank_cut_entropy_of_zeroBorn V S he hhalf hborn
  have hrank := centralFinalCutLabels_log_rank V S U hU hcharge hR hε hM hstart
  exact ⟨t, ht, h₀, div_le_div_of_nonneg_right
    (hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrank he.le))) (sq_nonneg R)⟩

/-- Allocate the normalized blank term separately from the raw Page error.
Both clauses use the same actual final state and cut entropy. -/
theorem allCuts_of_raw_and_armedBlank (V : Run Q r) {raw blank tol : ℝ}
    (hdate : |V.read.last - Canonical.BH.extinction B.pair F i| ≤ tol)
    (hbudget : raw + blank ≤ tol)
    (hraw : ∀ ρ : State Letters, ∃ ν, Reduced V.read.record.pull ρ ν ∧
      ∀ y ∈ Icc 0 V.read.last, ∃ s, V.read.d.size ν (Q.tape.through y) s ∧
        |s / R ^ 2 - Canonical.BH.Page.curve B.pair F i y| ≤ raw)
    (hblank : ∀ S : Q.tape.Part, ∃ t, V.read.d.size V.read.blank S t ∧
      0 ≤ t ∧ t / R ^ 2 ≤ blank) :
    Canonical.BH.Page.allCuts B.pair F i V.read R tol := by
  refine ⟨hdate, fun ρ => ?_⟩
  obtain ⟨ν, hν, hcuts⟩ := hraw ρ
  refine ⟨ν, hν, fun y hy => ?_⟩
  obtain ⟨s, hs, herr⟩ := hcuts y hy
  obtain ⟨t, ht, h₀, hbt⟩ := hblank (Q.tape.through y)
  have hscaled : 0 ≤ t / R ^ 2 := div_nonneg h₀ (sq_nonneg R)
  have hrawtol : raw ≤ tol := by linarith only [hscaled, hbt, hbudget]
  refine ⟨s, t, hs, ht, herr.trans hrawtol, ?_⟩
  rw [sub_div, sub_right_comm]
  exact ((abs_sub _ _).trans (add_le_add herr
    (by rwa [abs_of_nonneg hscaled]))).trans hbudget

end QG.Scalar.Records
