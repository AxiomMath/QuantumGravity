import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingSpectator
import QG.Scalar.Laboratory.Communication.Controllers.ShiftStrand
import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! The columnwise remainder operator commutes with each ordinary momentum line. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι}

private theorem ordinaryVacantStrand_hasSum
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (D : Ordinary A) {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (i : ι) (b : ι → ℕ) (hb : b i = 0) (v : D.rem.E) (t : ℝ) :
    HasSum (fun n : ℕ => coherentCoefficient (-t) n • D.V (changeNumber b i n) v)
      (x.F.D (t • A.p i) (D.V b v)) := by
  obtain ⟨U, hU⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  have hStrand : ladderAt A.toColumns (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (A.q i)) (w.Φ (A.p i)) i := by
    intro a u
    exact A.numbers i a u
  have hSum := physical_strand_shift_hasSum σ S β hx w A.skew A.toColumns hStrand
    b (U v) hb (-t)
  simp only [neg_neg, ← hU, (hJ i t (D.V b v)).2] at hSum
  have hMapped := hSum.mapL J.symm.toLinearIsometry.toContinuousLinearMap
  simpa only [map_smul, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, J.symm_apply_apply] using hMapped

/-- Applying one operator in the remainder of every ordinary column commutes
with the momentum displacement on any mode and at any real parameter. -/
theorem workingSpectator_commute_momentumLine
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (D : Ordinary A) {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (R : Op D.rem) (i : ι) (t : ℝ) :
    Commute (workingSpectator D.toColumns R) (unitaryOp (x.F.D (t • A.p i))) := by
  let W := workingSpectator D.toColumns R
  let U (s : ℝ) := x.F.D (s • A.p i)
  have hVacant (b : ι → ℕ) (hb : b i = 0) (v : D.rem.E) (s : ℝ) :
      W (U s (D.V b v)) = U s (D.V b (R v)) := by
    have hSum := ordinaryVacantStrand_hasSum σ S β hx D hJ i b hb v s
    have hOther := ordinaryVacantStrand_hasSum σ S β hx D hJ i b hb (R v) s
    have hMapped := hSum.mapL W
    simp only [map_smul, W, workingSpectator_apply] at hMapped
    exact hMapped.unique hOther
  have hD : x.F.D = S.displacement := by unfold Realized.F; rw [hx]; rfl
  have hAdd (s r : ℝ) (v : x.H.E) : U s (U r v) = U (s + r) v := by
    simp only [U, hD]
    exact Fields.ordinary_line S (A.skew.1 i).2 s r v
  let B := W * unitaryOp (U t) - unitaryOp (U t) * W
  have hVacantOrbit (b : ι → ℕ) (hb : b i = 0) (v : D.rem.E) (s : ℝ) :
      B (U s (D.V b v)) = 0 := by
    change W (U t (U s (D.V b v))) - U t (W (U s (D.V b v))) = 0
    rw [hAdd, hVacant b hb v, hVacant b hb v, hAdd, sub_self]
  have hGraph {v z : x.H.E} (hz : Graph (w.freeΦ (A.p i)).operator v z)
      (hv : ∀ s, B (U s v) = 0) (s : ℝ) : B (U s z) = 0 := by
    let M := B.comp (unitaryOp (U s))
    have hStone := (w.ordinary _ (A.skew.1 i).2).2 v z
    have hDeriv := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hStone.mpr hz)
    change HasDerivAt (fun r => B (U s (U r v))) (M (Complex.I • z)) 0 at hDeriv
    have hZero : (fun r => B (U s (U r v))) = fun _ => (0 : x.H.E) :=
      funext fun r => (congrArg B (hAdd s r v)).trans (hv (s + r))
    rw [hZero, map_smul] at hDeriv
    have h := hDeriv.unique (hasDerivAt_const (0 : ℝ) (0 : x.H.E))
    exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hStrand (b : ι → ℕ) (v : D.rem.E) (n : ℕ) :
      ∀ s, B (U s (D.V (changeNumber b i n) v)) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hVacantOrbit _ (Function.update_self i 0 b) v
      | succ n =>
        intro s
        have h := hGraph (D.ladder i (changeNumber b i n) v).2
          (ih n (Nat.lt_succ_self n)) s
        simp only [changeNumber, Function.update_self, Function.update_idem] at h
        have hLower := ih (n - 1) (by omega) s
        let M := B.comp (unitaryOp (U s))
        change M ((Complex.I / Real.sqrt 2) •
          (Real.sqrt ((n : ℝ) + 1) • D.V (changeNumber b i (n + 1)) v -
            Real.sqrt (n : ℝ) • D.V (changeNumber b i (n - 1)) v)) = 0 at h
        have hLower' : M (D.V (changeNumber b i (n - 1)) v) = 0 := hLower
        simp only [← Complex.coe_smul, map_smul, map_sub, hLower', smul_zero, sub_zero, smul_smul] at h
        have hCoeff : Complex.I / Real.sqrt 2 * (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
          mul_ne_zero (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
            (Complex.ofReal_ne_zero.mpr (by positivity))
        exact (smul_eq_zero.mp h).resolve_left hCoeff
  have hIdentity (v : x.H.E) : U 0 v = v := by
    apply (U 0).injective
    simpa only [zero_add] using hAdd 0 0 v
  apply Recognition.onTotal (QG.Scalar.Laboratory.labColumnTotal D.toColumns)
  rintro ⟨b, v⟩
  have h := hStrand b v (b i) 0
  rw [hIdentity, changeNumber, Function.update_eq_self] at h
  exact sub_eq_zero.mp h

end QG.Scalar.Measurements.Laboratory
