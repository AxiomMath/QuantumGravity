import QG.Scalar.Fields.Newton.Profiles.NewtonColourCarrierPrice
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Uniform operator representation of the carrier subtraction on finite columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The carrier subtraction is the restriction of one bounded operator.
Its price depends on the mixed-count remainder at the removed carrier's count. -/
theorem broad_carrier_tail (c : Constants) (D : ℝ) (P : Op completedHilbert)
    (hP : NewtonColourMask c P) (k : ℕ) (A : ℕ → Op completedHilbert)
    (hSym : ∀ n m (u v : completedHilbert.E), finiteCount (base c) n u → finiteCount (base c) m v →
      ⟪A n u, v⟫_ℂ = ⟪u, A m v⟫_ℂ)
    (S : Op completedHilbert) (hS : IsSelfAdjoint S) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
    let N (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let T (n : ℕ) := Q * A n * Q - S * N n
    Q * S * Q = S →
      (∀ v, finiteCount (base c) k ((1-P : Op completedHilbert) (Q v))) →
      ∀ {a : ℝ}, ‖T k‖ ≤ a → ∃ U : Op completedHilbert, ‖U‖ ≤ 4*a ∧
        ∀ n v, finiteCount (base c) n v → (P*T n*P-T n) v = U v := by
  intro Q N T hCut hLow a ha
  let R : Op completedHilbert := 1-P
  let B := R * Q
  let C := T k * B
  let U := -(C + C.adjoint * P)
  have hPQ : Commute P Q := hP.energy measurableSet_Iic
  have hRQ : Commute R Q := (Commute.one_left Q).sub_left hPQ
  have hNQ (n : ℕ) : Commute (N n) Q := number_energy_commute (base c) n D
  have hQQ : Q * Q = Q := by
    change (base c).F.energy.P (Iic D) * (base c).F.energy.P (Iic D) = Q
    rw [← (base c).F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hNN (n : ℕ) : N n * N n = N n := by
    change (base c).F.number.P (Iic (n : ℝ)) * (base c).F.number.P (Iic (n : ℝ)) = N n
    rw [← (base c).F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hQS : Q * S = S := calc
    _ = Q * (Q * S * Q) := by rw [hCut]
    _ = (Q * Q) * S * Q := by simp only [mul_assoc]
    _ = _ := by rw [hQQ, hCut]
  have hSQ : S * Q = S := calc
    _ = (Q * S * Q) * Q := by rw [hCut]
    _ = Q * S * (Q * Q) := mul_assoc _ _ _
    _ = _ := by rw [hQQ, hCut]
  have hLeft (n : ℕ) : Q * T n = T n := by
    dsimp only [T]
    rw [mul_sub, ← mul_assoc Q (Q * A n) Q, ← mul_assoc Q Q (A n), hQQ,
      ← mul_assoc Q S (N n), hQS]
  have hRight (n : ℕ) : T n * Q = T n := by
    dsimp only [T]
    rw [sub_mul, mul_assoc (Q * A n) Q Q, hQQ, mul_assoc S (N n) Q, (hNQ n).eq,
      ← mul_assoc S Q (N n), hSQ]
  have hQAdj : Q.adjoint = Q := ((base c).F.energy.symm _ measurableSet_Iic).adjoint_eq
  have hBAdj : B.adjoint = B := by
    have hRStar : star R = R := by dsimp only [R]; rw [star_sub, star_one, hP.self.star_eq]
    change star (R * Q) = R * Q
    rw [star_mul, show star Q = Q from hQAdj, hRStar]
    exact hRQ.eq.symm
  have hMoveQ (u v : completedHilbert.E) : ⟪u, Q v⟫_ℂ = ⟪Q u, v⟫_ℂ := by
    simpa only [hQAdj] using (Q.adjoint_inner_left v u).symm
  have hMoveS (u v : completedHilbert.E) : ⟪u, S v⟫_ℂ = ⟪S u, v⟫_ℂ := by
    simpa only [hS.adjoint_eq] using (S.adjoint_inner_left v u).symm
  have hQCount {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
      finiteCount (base c) n (Q v) :=
    (DFunLike.congr_fun (hNQ n).eq v).trans (congrArg Q hv)
  have hBCount {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
      finiteCount (base c) n (B v) := by
    have h₁ : N n (Q v) = Q v := hQCount hv
    have h₂ : N n (P (Q v)) = P (Q v) := hP.count (hQCount hv)
    change N n (Q v - P (Q v)) = Q v - P (Q v)
    rw [map_sub, h₁, h₂]
  have hMixed (n m : ℕ) (u v : completedHilbert.E)
      (hu : finiteCount (base c) n u) (hv : finiteCount (base c) m v) :
      ⟪T n u, v⟫_ℂ = ⟪u, T m v⟫_ℂ := by
    change ⟪Q (A n (Q u)) - S (N n u), v⟫_ℂ = ⟪u, Q (A m (Q v)) - S (N m v)⟫_ℂ
    rw [show N n u = u from hu, show N m v = v from hv, inner_sub_left, inner_sub_right,
      ← hMoveQ (A n (Q u)) v, hMoveQ u (A m (Q v)), hMoveS u v,
      hSym n m (Q u) (Q v) (hQCount hu) (hQCount hv)]
  have hSplit (n : ℕ) : P*T n*P-T n = -(T n*B+B*T n*P) := by
    have hTR : T n * B = T n * R := by
      change T n * (R * Q) = T n * R
      rw [hRQ.eq, ← mul_assoc, hRight n]
    have hRT : B * T n = R * T n := by
      change (R * Q) * T n = R * T n
      rw [mul_assoc, hLeft n]
    rw [hTR, hRT]
    simp only [R, mul_sub, sub_mul, mul_one, one_mul]
    abel
  have hNormB : ‖B‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have hQv : ‖Q v‖ ≤ ‖v‖ :=
      (fromSpectral (base c).F.energy).toEvents.contract measurableSet_Iic v
    change ‖Q v - P (Q v)‖ ≤ 2 * ‖v‖
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hQv ((hP.contract _).trans hQv))
  have hNormP : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa only [one_mul] using hP.contract v
  have hNormC : ‖C‖ ≤ 2*a := calc
    _ ≤ ‖T k‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ a * 2 := mul_le_mul ha hNormB (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = _ := mul_comm _ _
  refine ⟨U, ?_, ?_⟩
  · dsimp only [U]
    rw [norm_neg]
    calc
      _ ≤ ‖C‖ + ‖C.adjoint * P‖ := norm_add_le _ _
      _ ≤ ‖C‖ + ‖C.adjoint‖ * ‖P‖ := add_le_add le_rfl (norm_mul_le C.adjoint P)
      _ ≤ 2*a + (2*a)*1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact add_le_add hNormC
          (mul_le_mul hNormC hNormP (norm_nonneg _) ((norm_nonneg _).trans hNormC))
      _ = _ := by ring
  · intro n v hv
    let z := (P*T n*P-T n) v
    have hTest (m : ℕ) (u : completedHilbert.E) (hu : finiteCount (base c) m u) :
        ⟪u, z⟫_ℂ = ⟪u, U v⟫_ℂ := by
      have hFirst : ⟪u, T n (B v)⟫_ℂ = ⟪u, C v⟫_ℂ :=
        (hMixed m n u (B v) hu (hBCount hv)).symm.trans (hMixed m k u (B v) hu (hLow v))
      have hSecond : ⟪u, B (T n (P v))⟫_ℂ = ⟪u, C.adjoint (P v)⟫_ℂ := calc
        _ = ⟪B u, T n (P v)⟫_ℂ := by
          simpa only [hBAdj] using (B.adjoint_inner_left (T n (P v)) u).symm
        _ = ⟪C u, P v⟫_ℂ := (hMixed k n (B u) (P v) (hLow u) (hP.count hv)).symm
        _ = _ := (C.adjoint_inner_right u (P v)).symm
      dsimp only [z]
      rw [hSplit]
      change ⟪u, -(T n (B v) + B (T n (P v)))⟫_ℂ = ⟪u, -(C v + C.adjoint (P v))⟫_ℂ
      simp only [inner_neg_right, inner_add_right, hFirst, hSecond]
    change z = U v
    apply ext_inner_left ℂ
    intro u
    have hLim : Tendsto (fun m => N m u) atTop (𝓝 u) :=
      spectrum_Iic_tendsto (base c).F.number u
    have hProj (m : ℕ) : finiteCount (base c) m (N m u) :=
      DFunLike.congr_fun (hNN m) u
    exact tendsto_nhds_unique (hLim.inner (tendsto_const_nhds (x := z)))
      ((hLim.inner (tendsto_const_nhds (x := U v))).congr
        fun m => (hTest m (N m u) (hProj m)).symm)

end QG.Scalar.Dynamics.Radiation
