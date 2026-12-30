import QG.Scalar.BlackHoles.Evaporation.Observations.KineticRead
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Witness.Processing
import QG.Boson.Coordinates
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Passive Fock restriction to the span of the supplied orthonormal bank. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Boson QG.Recognition QG.Witness
open QG.Canonical.KineticCut QG.Scalar.Microscopic
open QG.Scalar.Records (swapLegs)
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum pairSumLeft pairSumRight)

variable {c : Constants} {x : Realized c} (e : BankMode x)

private theorem bankProject_valid (f : Amp) : Amplitude (e.P f) :=
  amplitudeSum _ fun i _ => amplitude_smul _ (e.orth.1 i)

private theorem bankProject_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    e.P (f + g) = e.P f + e.P g := by
  unfold BankMode.P
  simp_rw [pair_add_right hf hg (e.orth.1 _), add_smul, Finset.sum_add_distrib]

private theorem bankProject_smul (z : ℂ) (f : Amp) : e.P (z • f) = z • e.P f := by
  unfold BankMode.P
  simp_rw [pair_smul_right, mul_smul, Finset.smul_sum]

private theorem bankProject_zero : e.P 0 = 0 := by
  simpa using bankProject_smul e 0 (0 : Amp)

private theorem bankProject_coefficient {f : Amp} (i : Fin e.n) :
    pairAmp (e.f i) (e.P f) = pairAmp (e.f i) f := by
  unfold BankMode.P
  rw [pairSumRight _ (fun j _ => amplitude_smul _ (e.orth.1 j)) (e.orth.1 i)]
  simp_rw [pair_smul_right, e.orth.2]
  simp

private theorem bankProject_idem (f : Amp) : e.P (e.P f) = e.P f := by
  change (∑ i, pairAmp (e.f i) (e.P f) • e.f i) = _
  simp_rw [bankProject_coefficient e]
  rfl

private theorem bankProject_symmetric {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (e.P f) g = pairAmp f (e.P g) := by
  unfold BankMode.P
  rw [pairSumLeft _ (fun i _ => amplitude_smul _ (e.orth.1 i)) hg,
    pairSumRight _ (fun i _ => amplitude_smul _ (e.orth.1 i)) hf]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_smul_left, pair_smul_right, pair_conj (e.f i) f, mul_comm]

/-- Orthogonal projection onto the span of the actual bank axes. -/
def bankWaveProjection : WaveProjection where
  keep := e.P
  valid f _ := bankProject_valid e f
  symmetric _ _ := bankProject_symmetric e
  idempotent f g _ _ := congrArg (pairAmp f) (bankProject_idem e g)

variable {W : Hilbert} (J : Split x.H x.H W)

private abbrev bankLift : Iso x.H W := splitLift x.F J (bankWaveProjection e)

private theorem bankRestrict_weyl (f : Amp) (hf : Amplitude f) :
    (process J.left (bankLift e J)).pull (unitaryOp (x.F.D f)) =
      Real.exp (-(normAmp (f - e.P f))^2 / 2) • unitaryOp (x.F.D (e.P f)) := by
  apply ContinuousLinearMap.ext_on x.F.total
  rintro _ ⟨g, hg, rfl⟩
  have hPg := bankProject_valid e g
  have hPf := bankProject_valid e f
  have hRg := (bankWaveProjection e).valid_reject hg
  have hRRg : (bankWaveProjection e).reject ((bankWaveProjection e).reject g) =
      (bankWaveProjection e).reject g := by
    change (g - e.P g) - e.P (g - e.P g) = g - e.P g
    have hp : e.P (g - e.P g) = 0 := by
      rw [sub_eq_add_neg, bankProject_add e hg (amplitude_neg hPg),
        ← neg_one_smul ℂ (e.P g), bankProject_smul, bankProject_idem, neg_one_smul, add_neg_cancel]
    rw [hp, sub_zero]
  have hmerge : (bankWaveProjection e).merge (f + e.P g) ((bankWaveProjection e).reject g) =
      e.P f + g := by
    rw [WaveProjection.merge, hRRg]
    change e.P (f + e.P g) + (g - e.P g) = e.P f + g
    rw [bankProject_add e hf hPg, bankProject_idem]
    abel
  have hscalar : -pairAmp f f / 2 - pairAmp f (e.P g) =
      -(↑(normAmp (f - e.P f) ^ 2) : ℂ) / 2 + (-pairAmp (e.P f) (e.P f) / 2 - pairAmp (e.P f) g) := by
    have hp := (bankWaveProjection e).split_pair hf hf
    change pairAmp (e.P f) (e.P f) + pairAmp (f - e.P f) (f - e.P f) = pairAmp f f at hp
    rw [pair_norm_sq (amplitude_sub hf hPf), ← Complex.ofReal_pow] at hp
    rw [← hp, ← bankProject_symmetric e hf hg]
    ring
  change mergeLift x.F J (bankWaveProjection e)
      (J.left.pull (unitaryOp (x.F.D f)) (bankLift e J (x.F.expVec g))) = _
  rw [splitLift_expVec x.F J (bankWaveProjection e) hg, J.first]
  change mergeLift x.F J (bankWaveProjection e)
      (J.pair (x.F.D f (x.F.expVec (e.P g))) (x.F.expVec ((bankWaveProjection e).reject g))) = _
  rw [x.F.ordinary f (e.P g) hf hPg]
  change mergeLift x.F J (bankWaveProjection e)
      (pairWith J (x.F.expVec ((bankWaveProjection e).reject g))
        (Complex.exp (-pairAmp f f / 2 - pairAmp f (e.P g)) • x.F.expVec (f + e.P g))) = _
  rw [map_smul, map_smul]
  change Complex.exp (-pairAmp f f / 2 - pairAmp f (e.P g)) •
    mergeLift x.F J (bankWaveProjection e)
      (J.pair (x.F.expVec (f + e.P g)) (x.F.expVec ((bankWaveProjection e).reject g))) =
    Real.exp (-(normAmp (f - e.P f))^2 / 2) • x.F.D (e.P f) (x.F.expVec g)
  rw [mergeLift_expVec x.F J (bankWaveProjection e) (amplitude_add hf hPg) hRg, hmerge,
    x.F.ordinary (e.P f) g hPf hg, hscalar, Complex.exp_add]
  have hs : (Real.exp (-(normAmp (f - e.P f)) ^ 2 / 2) : ℂ) =
      Complex.exp (-(↑(normAmp (f - e.P f) ^ 2) : ℂ) / 2) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← hs, smul_smul]
  rfl

private theorem bankRestrict_vacuum (U : Op x.H) :
    ev x.o ((process J.left (bankLift e J)).pull U) = ev x.o U := by
  unfold ev
  change ⟪x.o, sandwich (bankLift e J).toContinuousLinearMap (J.left.pull U) x.o⟫_ℂ = _
  rw [sandwichEntry]
  have hv : bankLift e J x.o = J.pair x.o x.o := by
    rw [show x.o = x.F.o from x.Q.vacuum, Fock.o, splitLift_expVec x.F J _ zero_amplitude]
    change J.pair (x.F.expVec (e.P 0)) (x.F.expVec (0 - e.P 0)) = _
    rw [bankProject_zero, sub_zero]
  change ⟪bankLift e J x.o, J.left.pull U (bankLift e J x.o)⟫_ℂ = _
  rw [hv, J.first, J.inner]
  have hn : ⟪x.o, x.o⟫_ℂ = 1 := by
    rw [show x.o = x.F.o from x.Q.vacuum, vacuum_unit]
  rw [hn, mul_one]

/-- Use the actual Fock representation on both output factors, retain the
bank factor and trace the rejected complement. -/
def passiveBankRestriction : Restriction e where
  map := process J.left (bankLift e J)
  weyl := bankRestrict_weyl e J
  vacuum := bankRestrict_vacuum e J

private def numberSector (x : Realized c) (n : ℕ) : Op x.H :=
  x.F.number.P {(n : ℝ)}

private theorem numberWave_ext {u v : x.H.E} (same : ∀ n, x.F.wave n u =ᵐ[volume] x.F.wave n v) :
    u = v := by
  apply ext_inner_left ℂ
  intro w
  apply (x.F.inner w u).unique
  exact (x.F.inner w v).congr_fun fun n => sectorInner_congr EventuallyEq.rfl (same n)

private theorem numberSector_sum (v : x.H.E) : HasSum (fun n => numberSector x n v) v := by
  have hd : Pairwise (fun m n : ℕ => Disjoint ({(m : ℝ)} : Set ℝ) {(n : ℝ)}) := by
    intro m n hmn
    exact Set.disjoint_singleton.mpr fun h => hmn (Nat.cast_injective h)
  let D : Set ℝ := ⋃ n : ℕ, ({(n : ℝ)} : Set ℝ)
  have hD : MeasurableSet D := MeasurableSet.iUnion fun _ => measurableSet_singleton _
  have hv : x.F.number.P D v = v := by
    apply numberWave_ext
    intro n
    have hn : (n : ℝ) ∈ D := Set.mem_iUnion.mpr ⟨n, rfl⟩
    filter_upwards [x.F.count D hD n v] with k hk
    rw [ite_eq_left hn] at hk
    exact hk
  have hs : HasSum (fun n => numberSector x n v) (x.F.number.P D v) :=
    x.F.number.add _ (fun _ => measurableSet_singleton _) hd v
  rw [hv] at hs
  exact hs

private theorem numberSector_after (v : x.H.E) (n : ℕ) {D : Set ℝ} (hD : MeasurableSet D) :
    numberSector x n (x.F.number.P D v) =
      if (n : ℝ) ∈ D then numberSector x n v else 0 := by
  change (x.F.number.P {(n : ℝ)} * x.F.number.P D) v =
    if (n : ℝ) ∈ D then x.F.number.P {(n : ℝ)} v else 0
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) hD]
  by_cases hn : (n : ℝ) ∈ D
  · rw [ite_eq_left hn, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hn)]
  · have hempty : ({(n : ℝ)} : Set ℝ) ∩ D = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hn)
    have hPempty : x.F.number.P ∅ = 0 := by
      rw [← boundedInd x.F.number MeasurableSet.empty, indEmpty]
      exact norm_eq_zero.mp (le_antisymm
        (boundedNorm x.F.number (bbConst 0) le_rfl (fun _ => by simp)) (norm_nonneg _))
    rw [ite_eq_right hn, hempty, hPempty, zero_apply]

private theorem numberSector_exp_smul (n : ℕ) (z : ℂ) {f : Amp} (hf : Amplitude f) :
    numberSector x n (x.F.expVec (z • f)) = z ^ n • numberSector x n (x.F.expVec f) := by
  apply numberWave_ext
  intro m
  let F : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hs := F.wave_smul m (z ^ n) (numberSector x n (x.F.expVec f))
  filter_upwards [hs, x.F.count {(n : ℝ)} (measurableSet_singleton _) m (x.F.expVec (z • f)),
    x.F.count {(n : ℝ)} (measurableSet_singleton _) m (x.F.expVec f),
    x.F.exponential _ (amplitude_smul z hf) m, x.F.exponential _ hf m] with k hm hl hr he hf'
  change x.F.wave m (z ^ n • numberSector x n (x.F.expVec f)) k =
    z ^ n • x.F.wave m (numberSector x n (x.F.expVec f)) k at hm
  rw [hm]
  change x.F.wave m (x.F.number.P {(n : ℝ)} (x.F.expVec (z • f))) k = _
  rw [hl]
  change _ = z ^ n • x.F.wave m (x.F.number.P {(n : ℝ)} (x.F.expVec f)) k
  rw [hr, he, hf', exponential_scale]
  by_cases hmn : m = n <;> simp [hmn]

private theorem numberSector_inner_scale (n : ℕ) (u : x.H.E) (z : ℂ) {f : Amp} (hf : Amplitude f) :
    ⟪numberSector x n u, x.F.expVec (z • f)⟫_ℂ =
      z ^ n * ⟪numberSector x n u, x.F.expVec f⟫_ℂ := by
  have hself : (numberSector x n).adjoint = numberSector x n :=
    (x.F.number.symm _ (measurableSet_singleton _)).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hself, numberSector_exp_smul n z hf,
    inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, hself]

/-- The coherent splitting sends source degree n only to pairs whose
degrees sum to n. This uses the number projections of the actual Fock law. -/
private theorem split_number_inner_zero {f : Amp} (hf : Amplitude f) (u v : x.H.E)
    {n p q : ℕ} (hne : n ≠ p + q) :
    ⟪J.pair (numberSector x p u) (numberSector x q v),
      bankLift e J (numberSector x n (x.F.expVec f))⟫_ℂ = 0 := by
  let y := J.pair (numberSector x p u) (numberSector x q v)
  let L : x.H.E →L[ℂ] ℂ := (innerSL ℂ y).comp (bankLift e J).toContinuousLinearMap
  let a (k : ℕ) := L (numberSector x k (x.F.expVec f))
  let b (k : ℕ) := if k = p + q then L (x.F.expVec f) else 0
  have hval (z : ℂ) : L (x.F.expVec (z • f)) = L (x.F.expVec f) * z ^ (p + q) := by
    change ⟪y, bankLift e J (x.F.expVec (z • f))⟫_ℂ = ⟪y, bankLift e J (x.F.expVec f)⟫_ℂ * _
    rw [splitLift_expVec x.F J _ (amplitude_smul z hf), splitLift_expVec x.F J _ hf]
    have hr : (bankWaveProjection e).reject (z • f) = z • (bankWaveProjection e).reject f := by
      change z • f - e.P (z • f) = z • (f - e.P f)
      rw [bankProject_smul, smul_sub]
    change ⟪y, J.pair (x.F.expVec (e.P (z • f)))
        (x.F.expVec ((bankWaveProjection e).reject (z • f)))⟫_ℂ = _
    rw [bankProject_smul, hr]
    change _ = ⟪y, J.pair (x.F.expVec (e.P f))
      (x.F.expVec ((bankWaveProjection e).reject f))⟫_ℂ * _
    unfold y
    rw [J.inner, J.inner, numberSector_inner_scale p u z (bankProject_valid e f),
      numberSector_inner_scale q v z ((bankWaveProjection e).valid_reject hf), pow_add]
    ring
  have ha (z : ℂ) : HasSum (fun k => a k * z ^ k) (L (x.F.expVec f) * z ^ (p + q)) := by
    rw [← hval z]
    apply (L.hasSum (numberSector_sum (x.F.expVec (z • f)))).congr_fun
    intro k
    rw [numberSector_exp_smul k z hf, map_smul]
    simp [a, mul_comm]
  have hb (z : ℂ) : HasSum (fun k => b k * z ^ k) (L (x.F.expVec f) * z ^ (p + q)) := by
    apply (hasSum_ite_eq (p + q) (L (x.F.expVec f) * z ^ (p + q))).congr_fun
    intro k
    by_cases hk : k = p + q <;> simp [b, hk]
  have hab (z : ℂ) : HasSum (fun k => (a k - b k) * z ^ k) 0 := by
    simpa only [sub_self, sub_mul] using (ha z).sub (hb z)
  simpa [a, b, L, y, hne] using power_coeff_zero hab n

private theorem split_cap_pair_zero {f : Amp} (hf : Amplitude f) (cap : ℕ) (u v : x.H.E)
    {p : ℕ} (hp : cap < p) (q : ℕ) :
    ⟪J.pair (numberSector x p u) (numberSector x q v),
      bankLift e J (x.F.number.P (Set.Icc 0 (cap : ℝ)) (x.F.expVec f))⟫_ℂ = 0 := by
  let L : x.H.E →L[ℂ] ℂ :=
    (innerSL ℂ (J.pair (numberSector x p u) (numberSector x q v))).comp
      (bankLift e J).toContinuousLinearMap
  apply (L.hasSum (numberSector_sum _)).unique
  refine hasSum_zero.congr_fun fun n => ?_
  change L (numberSector x n (x.F.number.P (Set.Icc 0 (cap : ℝ)) (x.F.expVec f))) = 0
  rw [numberSector_after _ _ measurableSet_Icc]
  by_cases hn : (n : ℝ) ∈ Set.Icc 0 (cap : ℝ)
  · rw [ite_eq_left hn]
    have hnc : n ≤ cap := Nat.cast_le.mp hn.2
    exact (split_number_inner_zero e J hf u v (n := n) (p := p) (q := q) (by omega))
  · rw [ite_eq_right hn, map_zero]

private theorem split_cap_overflow_zero (cap : ℕ) (v : x.H.E) :
    J.left.pull (x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ)
      (bankLift e J (x.F.number.P (Set.Icc 0 (cap : ℝ)) v)) = 0 := by
  let A := x.F.number.P (Set.Icc 0 (cap : ℝ))
  let B := x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ
  suffices (J.left.pull B).comp ((bankLift e J).toContinuousLinearMap.comp A) = 0 from
    DFunLike.congr_fun this v
  apply ContinuousLinearMap.ext_on x.F.total
  rintro _ ⟨f, hf, rfl⟩
  let w := bankLift e J (A (x.F.expVec f))
  have hzero (u v : x.H.E) (q : ℕ) : ⟪w, J.pair (B u) (numberSector x q v)⟫_ℂ = 0 := by
    let L := (innerSL ℂ w).comp (pairWith J (numberSector x q v))
    apply (L.hasSum (numberSector_sum (B u))).unique
    refine hasSum_zero.congr_fun fun p => ?_
    change ⟪w, J.pair (numberSector x p (B u)) (numberSector x q v)⟫_ℂ = 0
    dsimp only [B]
    rw [numberSector_after _ _ measurableSet_Icc.compl]
    by_cases hp : (p : ℝ) ∈ (Set.Icc 0 (cap : ℝ))ᶜ
    · rw [ite_eq_left hp, ← inner_conj_symm w (J.pair (numberSector x p u) (numberSector x q v))]
      have hpc : cap < p := lt_of_not_ge fun h => hp ⟨Nat.cast_nonneg p, Nat.cast_le.mpr h⟩
      rw [split_cap_pair_zero e J hf cap u v hpc q, map_zero]
    · rw [ite_eq_right hp]
      change ⟪w, pairWith J (numberSector x q v) 0⟫_ℂ = 0
      rw [map_zero, inner_zero_right]
  have hpair (u v : x.H.E) : ⟪w, J.pair (B u) v⟫_ℂ = 0 := by
    let L := (innerSL ℂ w).comp (pairWith (swapLegs J) (B u))
    apply (L.hasSum (numberSector_sum v)).unique
    exact hasSum_zero.congr_fun fun q => hzero u v q
  apply eqByTotal (pairTotal J)
  rintro ⟨u, v⟩
  change ⟪J.pair u v, J.left.pull B w⟫_ℂ = ⟪J.pair u v, 0⟫_ℂ
  have hB : B.adjoint = B := (x.F.number.symm _ measurableSet_Icc.compl).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_left, ← pullAdjoint J.left.toOperation, hB,
    J.first, ← inner_conj_symm (J.pair (B u) v) w, hpair, map_zero, inner_zero_right]

/-- Passive restriction cannot put particles above the input cap. The same
operator identity holds for every cap on the original Fock number. -/
theorem passiveBankRestriction_respectsCap (cap : ℕ) :
    KineticRestrictionRespectsCap (passiveBankRestriction e J) cap := by
  let A := x.F.number.P (Set.Icc 0 (cap : ℝ))
  let B := x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ
  have hA : A.adjoint = A := (x.F.number.symm _ measurableSet_Icc).star_eq
  have hB : B.adjoint = B := (x.F.number.symm _ measurableSet_Icc.compl).star_eq
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, A (sandwich (bankLift e J).toContinuousLinearMap (J.left.pull B) v)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hA, sandwichEntry,
    ← ContinuousLinearMap.adjoint_inner_left, ← pullAdjoint J.left.toOperation, hB]
  change ⟪J.left.pull (x.F.number.P (Set.Icc 0 (cap : ℝ))ᶜ)
      (bankLift e J (x.F.number.P (Set.Icc 0 (cap : ℝ)) u)), bankLift e J v⟫_ℂ = ⟪u, 0⟫_ℂ
  rw [split_cap_overflow_zero e J cap u, inner_zero_left, inner_zero_right]

/-- A finite orthonormal bank admits a passive restriction satisfying the
prescribed Weyl law and every number cap. -/
theorem passiveBankRestriction_exists :
    ∃ L : Restriction e, ∀ cap : ℕ, KineticRestrictionRespectsCap L cap := by
  obtain ⟨W, ⟨J⟩⟩ := hasSplit x.H x.H
  exact ⟨passiveBankRestriction e J, passiveBankRestriction_respectsCap e J⟩

end QG.Scalar.Evaporation
