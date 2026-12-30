import QG.Scalar.Measurements.Stations.Ward.StationWardList

/-! Summation of scalar and polar Ward skew bounds over a finite angular list. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G : Profile}

theorem StationCapField.wardSkewSum {W : Profile} (Y : StationCapField C W)
    (T : StationCapField C G) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    {s l r K : ℝ} (hs : s < l) (hr : 0 < r) (hK : 0 < K)
    (ordinary : ∀ j ∈ S,
      let I := stationWardInitial (stationCapMass u (order true j)) (fun _ : Unit => T.scalar j) b
      0 ≤ I ∧ (stationWaveAdvancedForm 0 b (Y.scalar j) (T.scalar j))^2 ≤
        K * I * stationWardValueNormSq (fun _ : Unit => Y.scalar j) s l r)
    (polar : ∀ m ∈ P,
      let I := stationWardInitial (stationCapMass u m.1.val) (fun i q => T.polar m q i) b
      0 ≤ I ∧ (stationPolarAdvancedForm b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
        (Y.polar m) (T.polar m))^2 ≤
        K * I * stationWardValueNormSq (fun i q => Y.polar m q i) s l r) :
    (Y.form T S P)^2 ≤ K * T.wardInitial S P b * Y.wardValueNormSq S P s l r := by
  have valueNonneg {ι : Type} [Fintype ι] (Z : ι → ℝ × ℝ → ℝ) :
      0 ≤ stationWardValueNormSq Z s l r :=
    intervalIntegral.integral_nonneg_of_forall hs.le fun t =>
      intervalIntegral.integral_nonneg_of_forall hr.le fun x =>
        Finset.sum_nonneg fun i _ => sq_nonneg (Z i (t,x))
  let I : ModeIndex ⊕ StationPolarIndex → ℝ := Sum.elim
    (fun j => stationWardInitial (stationCapMass u (order true j)) (fun _ : Unit => T.scalar j) b)
    (fun m => stationWardInitial (stationCapMass u m.1.val) (fun i q => T.polar m q i) b)
  let V : ModeIndex ⊕ StationPolarIndex → ℝ := Sum.elim
    (fun j => stationWardValueNormSq (fun _ : Unit => Y.scalar j) s l r)
    (fun m => stationWardValueNormSq (fun i q => Y.polar m q i) s l r)
  let Q : ModeIndex ⊕ StationPolarIndex → ℝ := Sum.elim
    (fun j => stationWaveAdvancedForm 0 b (Y.scalar j) (T.scalar j))
    (fun m => stationPolarAdvancedForm b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
      (Y.polar m) (T.polar m))
  have hMode (k : ModeIndex ⊕ StationPolarIndex) (hk : k ∈ S.disjSum P) :
      0 ≤ I k ∧ (Q k)^2 ≤ K * I k * V k := by
    rcases k with j | m
    · exact ordinary j (Finset.inl_mem_disjSum.mp hk)
    · exact polar m (Finset.inr_mem_disjSum.mp hk)
  have hValue (k : ModeIndex ⊕ StationPolarIndex) : 0 ≤ V k := by
    rcases k with j | m
    · exact valueNonneg (fun _ : Unit => Y.scalar j)
    · exact valueNonneg (fun i q => Y.polar m q i)
  have hSum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (S.disjSum P)
    (fun k hk => mul_nonneg hK.le (hMode k hk).1) (fun k _ => hValue k) (fun k hk => (hMode k hk).2)
  rw [← Finset.mul_sum] at hSum
  simpa only [Finset.sum_disjSum, I, V, Q, Sum.elim_inl, Sum.elim_inr, StationCapField.form,
    StationCapField.wardInitial, StationCapField.wardValueNormSq] using hSum

end QG.Scalar.Measurements.Stations
