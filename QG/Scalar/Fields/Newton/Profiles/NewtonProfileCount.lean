import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSpectral
import QG.Scalar.Integration.Calibration.RegisteredInsertedCount

/-! Number support of the comoving Newton profile polynomials. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Hilbert}

private theorem count_cut_mono (N : Spectrum H) {a b : ℝ} (hab : a ≤ b) {v : H.E}
    (hv : N.P (Iic a) v = v) : N.P (Iic b) v = v := by
  calc
    _ = N.P (Iic b) (N.P (Iic a) v) := congrArg _ hv.symm
    _ = v := by
      change (N.P (Iic b) * N.P (Iic a)) v = v
      rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_right.mpr (Iic_subset_Iic.mpr hab), hv]

private theorem count_cut_iff_tail_zero (N : Spectrum H) (a : ℝ) (v : H.E) :
    N.P (Iic a) v = v ↔ N.P (Ioi a) v = 0 := by
  have hInd : ind (Iic a) + ind (Iic a)ᶜ = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ≤ a
    · simp [ind, he, not_lt.mpr he]
    · simp [ind, he, lt_of_not_ge he]
  have h : v = N.P (Iic a) v + N.P (Ioi a) v := by
    rw [← compl_Iic, ← boundedInd N measurableSet_Iic, ← boundedInd N measurableSet_Iic.compl,
      ← boundedAdd N (indBB measurableSet_Iic) (indBB measurableSet_Iic.compl) v, hInd, boundedOne]
  constructor
  · intro hv
    rw [hv] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · intro hv
    simpa only [hv, add_zero] using h.symm

variable {S : Sectors H} {c : Constants} {L B t u : ℝ} {f : Amp}

/-- The additive graph acts by a multiplier on each number sector. -/
private theorem profile_additive_count (T : NewtonProfileInsertion S c L B t f)
    (a : ℝ) (v : movingEnergyCore (S.fock c.hbar).energy)
    (hv : (S.fock c.hbar).number.P (Iic a) v.1 = v.1) :
    (S.fock c.hbar).number.P (Iic a) (T.additive v).1 = (T.additive v).1 := by
  let F := S.fock c.hbar
  let A := newtonChargeComoving c L B t
  have hGraph := (A.spectral_graph S freqMeas _ _).mp (T.additive_graph v)
  apply S.ext
  intro n
  have hInput := F.count (Iic a) measurableSet_Iic n v.1
  rw [hv] at hInput
  filter_upwards [F.count (Iic a) measurableSet_Iic n (T.additive v).1, hInput, hGraph n]
    with k hCut hInput hGraph
  change S.wave n (F.number.P (Iic a) (T.additive v).1) k =
    (if (n : ℝ) ∈ Iic a then S.wave n (T.additive v).1 k else 0) at hCut
  change S.wave n v.1 k = (if (n : ℝ) ∈ Iic a then S.wave n v.1 k else 0) at hInput
  rw [hCut]
  by_cases hn : (n : ℝ) ∈ Iic a
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn] at hInput ⊢
    rw [hGraph, hInput, smul_zero]

/-- The linear Stone graph can increase the number edge by one. -/
private theorem profile_linear_count (T : NewtonProfileInsertion S c L B t f)
    (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (a : ℝ) (v : movingEnergyCore (S.fock c.hbar).energy)
    (hv : (S.fock c.hbar).number.P (Iic a) v.1 = v.1) :
    (S.fock c.hbar).number.P (Iic (a+1)) (T.linear v).1 = (T.linear v).1 := by
  let F := S.fock c.hbar
  let w := newtonChargeWeight c L B t
  let g := Complex.I • weightAmp w f
  have hw := newtonChargeWeight_measurable c L B t
  have hCap := newtonChargeWeight_abs_le_cap c L B t
  have hg : Amplitude g :=
    amplitude_smul _ (weightAmp_of_bound hf hw (sq_nonneg (L*t)) hCap)
  have hgW : Amplitude (weightAmp (labelWeight 1) g) := by
    have hEq : weightAmp (labelWeight 1) g =
        Complex.I • weightAmp w (weightAmp (labelWeight 1) f) := by
      funext k i
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEq]
    exact amplitude_smul _ (weightAmp_of_bound (hfW 1) hw (sq_nonneg (L*t)) hCap)
  have hvTail : F.number.P (Ioi (a+1-1)) v.1 = 0 := by
    rw [add_sub_cancel_right]
    exact (count_cut_iff_tail_zero F.number a v.1).mp hv
  have hZero : Graph T.X.operator (F.number.P (Ioi (a+1-1)) v.1) 0 := by
    rw [hvTail]
    exact ⟨T.X.operator.domain.zero_mem, T.X.operator.map_zero⟩
  have hEnergy : Graph (F.energy.power 1) v.1 (movingCorePower F.energy 1 v) := by
    simpa only [Nat.cast_one] using movingCorePower_graph F.energy 1 v
  apply (count_cut_iff_tail_zero F.number (a+1) (T.linear v).1).mpr
  simpa only [map_zero] using QG.Scalar.Integration.ordinaryStone_project_strictCountTail S c.quantum 0 hg hgW
    T.stone (a+1) hEnergy (T.linear_graph v) hZero

private theorem profile_insertion_count (T : NewtonProfileInsertion S c L B t f)
    (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (ε a : ℝ) (v : movingEnergyCore (S.fock c.hbar).energy)
    (hv : (S.fock c.hbar).number.P (Iic a) v.1 = v.1) :
    let K := (ε : ℂ) • T.linear + (ε : ℂ)^2 • T.additive
    (S.fock c.hbar).number.P (Iic (a+1)) (K v).1 = (K v).1 := by
  let N := (S.fock c.hbar).number
  have hLinear := profile_linear_count T hf hfW a v hv
  have hAdditive := count_cut_mono N (show a ≤ a+1 by linarith) (profile_additive_count T a v hv)
  change N.P (Iic (a+1)) ((ε : ℂ) • (T.linear v).1 + (ε : ℂ)^2 • (T.additive v).1) = _
  rw [map_add, map_smul, map_smul, hLinear, hAdditive]
  rfl

private theorem profile_polynomial_count {E : Spectrum H} (N : Spectrum H)
    (χ : ℝ → ℝ) (x : ℝ) (n : ℕ) (K : Module.End ℂ (movingEnergyCore E))
    (hK : ∀ (a : ℝ) (v : movingEnergyCore E), N.P (Iic a) v.1 = v.1 →
      N.P (Iic (a+1)) (K v).1 = (K v).1)
    (a : ℝ) (v : movingEnergyCore E) (hv : N.P (Iic a) v.1 = v.1) :
    N.P (Iic (a+(n : ℝ))) (newtonProfilePolynomial χ x n K v).1 =
      (newtonProfilePolynomial χ x n K v).1 := by
  have hPower (i : ℕ) : N.P (Iic (a+(i : ℝ))) ((K^i) v).1 = ((K^i) v).1 := by
    induction i with
    | zero => simpa only [Nat.cast_zero, add_zero, pow_zero, Module.End.one_apply] using hv
    | succ i ih =>
        rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
        exact hK _ _ ih
  change N.P (Iic (a+(n : ℝ))) ((movingEnergyCore E).subtype (newtonProfilePolynomial χ x n K v)) =
    (movingEnergyCore E).subtype (newtonProfilePolynomial χ x n K v)
  simp only [newtonProfilePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hEdge : a+(i : ℝ) ≤ a+(n : ℝ) := add_le_add_right (Nat.cast_le.mpr hin) a
  have hTerm := count_cut_mono N hEdge (hPower i)
  change N.P (Iic (a+(n : ℝ))) ((movingEnergyCore E).subtype ((K^i) v)) =
    (movingEnergyCore E).subtype ((K^i) v) at hTerm
  rw [hTerm]

/-- Each of the two degree-eleven polynomials raises the sharp number
edge by at most eleven. The ordered pair therefore has edge `a+22`
on every incident vector of the common energy domain. -/
theorem newton_profile_pair_count
    (T : NewtonProfileInsertion S c L B t f) (V : NewtonProfileInsertion S c L B u f)
    (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (χ ψ : ℝ → ℝ) (x y ε a : ℝ) (v : movingEnergyCore (S.fock c.hbar).energy)
    (hv : (S.fock c.hbar).number.P (Iic a) v.1 = v.1) :
    let P := newtonProfilePair χ ψ x y ε T.additive T.linear V.additive V.linear
    (S.fock c.hbar).number.P (Iic (a+22)) (P v).1 = (P v).1 := by
  let N := (S.fock c.hbar).number
  let K := (ε : ℂ) • T.linear + (ε : ℂ)^2 • T.additive
  let J := (ε : ℂ) • V.linear + (ε : ℂ)^2 • V.additive
  have hRight := profile_polynomial_count N ψ y 11 J (profile_insertion_count V hf hfW ε) a v hv
  have hLeft := profile_polynomial_count N χ x 11 K (profile_insertion_count T hf hfW ε)
    (a+11) (newtonProfilePolynomial ψ y 11 J v) hRight
  let out := newtonProfilePolynomial χ x 11 K (newtonProfilePolynomial ψ y 11 J v)
  change N.P (Iic (a+22)) out.1 = out.1
  simpa only [Nat.cast_ofNat, show a+11+11 = a+22 by ring] using hLeft

end QG.Scalar.Fields
