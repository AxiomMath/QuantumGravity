import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Integration.Splitting.RegisteredSplittingShell
import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix
import QG.Scalar.Scattering.Products.FieldGroupFlight

/-! Operator-norm sums of literal physical colour shells on fixed input counts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice
open private poleDyad_log_le poleDyad_summable from QG.Scalar.Scattering.Products.PoleDyadTail

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- Any subset of masked physical colour shells sums in operator norm after
the input count projection. The sums retain mixed symmetry, the one-step count
bound, and signed radial motion. -/
theorem newton_colour_local_sum {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1 / 4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (D : ℝ) (hD : 0 ≤ D)
    (B : ℕ → Op completedHilbert) (hB : ∀ i, NewtonColourMask c (B i))
    (keep : ℕ → Prop) [DecidablePred keep] (U : ℕ → Op completedHilbert) :
    let r (i : ℕ) := (2 : ℝ) ^ (w.d + i)
    let ℓ (i : ℕ) := wickVertexDyadicStageLength (w.J i)
    (∀ i u v, ⟪u, U i v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r i) (ℓ i)
      (w.I i) completedSectors (w.cap i) (w.F i) D u v) →
    let A (i : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
      (w.C₁ / r i) (w.C₂ / (r i) ^ 2) (U i + (U i).adjoint)
    let P (m : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    ∃ K : ℕ → Op completedHilbert,
      (∀ m : ℕ, HasSum (fun i => if keep i then B i * A i * B i * P m else 0) (K m)) ∧
      (∀ n m (u v : completedHilbert.E), finiteCount (base c) n u → finiteCount (base c) m v →
        ⟪K n u, v⟫_ℂ = ⟪u, K m v⟫_ℂ) ∧
      (∀ m (v : completedHilbert.E), finiteCount (base c) m v →
        finiteCount (base c) (m + 1) (K m v)) ∧
      (∀ m (M : RadialMotion),
        Function.Commute (Complex.I • K m : Op completedHilbert) (M.act (base c))) := by
  intro r ℓ hU A P
  let S (i : ℕ) : Op completedHilbert := B i * A i * B i
  let T (m i : ℕ) : Op completedHilbert := if keep i then S i * P m else 0
  let K (m : ℕ) : Op completedHilbert := ∑' i, T m i
  have hKeep (m i : ℕ) (hi : keep i) (u : completedHilbert.E) :
      T m i u = S i (P m u) :=
    congrArg (fun L : Op completedHilbert => L u) (ite_eq_left hi)
  have hOmit (m i : ℕ) (hi : ¬ keep i) (u : completedHilbert.E) : T m i u = 0 :=
    congrArg (fun L : Op completedHilbert => L u) (ite_eq_right hi)
  have hCountIff (m : ℕ) (u : completedHilbert.E) :
      u ∈ orderedLow completedSectors m ↔ finiteCount (base c) m u :=
    field_count_iff (x := base c) (n := m) completedSectors rfl (v := u)
  have hℓ (i : ℕ) : 1 ≤ ℓ i ∧ ℓ i ≤ 3 + Real.log (1 + r i) :=
    colour_length (w.stage i).1 (w.stage i).2
  have hr (i : ℕ) : 0 < r i := pow_pos (by norm_num) _
  have hSum (m : ℕ) : HasSum (T m) (K m) := by
    obtain ⟨Q, hQ, hPrice⟩ := datedColour_price C c R hρ hρ₀ hρ₁ m
    let F (k : ℕ) := Q * ((4 + (k : ℝ)) ^ 120 * ((2 : ℝ)⁻¹) ^ k)
    have hF : Summable F := (poleDyad_summable 120 (by norm_num) (by norm_num)).mul_left Q
    have hTail : Summable (fun i : ℕ => F (i + w.d)) :=
      (summable_nat_add_iff (f := F) w.d).mpr hF
    apply (Summable.of_norm_bounded hTail fun i => ?_).hasSum
    have hBound : Q * ℓ i ^ 120 / r i ≤ F (i + w.d) := by
      have h := pow_le_pow_left₀ (zero_le_one.trans (hℓ i).1)
        ((hℓ i).2.trans (poleDyad_log_le (w.d + i))) 120
      calc
        _ ≤ Q * (4 + ((w.d + i : ℕ) : ℝ)) ^ 120 / r i :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hQ) (hr i).le
        _ = _ := by simp only [F, r, inv_pow, Nat.add_comm w.d i, div_eq_mul_inv, mul_assoc]
    apply le_trans _ hBound
    have hNonneg : 0 ≤ Q * ℓ i ^ 120 / r i :=
      div_nonneg (mul_nonneg hQ (pow_nonneg (zero_le_one.trans (hℓ i).1) _)) (hr i).le
    by_cases hi : keep i
    · simp only [T, ite_eq_left hi]
      apply ContinuousLinearMap.opNorm_le_bound _ hNonneg
      intro u
      have hFix : finiteCount (base c) m (P m u) := by
        let E : Spectrum completedHilbert := (base c).F.number
        have hIdem : P m * P m = P m := by
          change E.P (Iic (m : ℝ)) * E.P (Iic (m : ℝ)) = E.P (Iic (m : ℝ))
          rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
        exact congrArg (fun L : Op completedHilbert => L u) hIdem
      have hApplied : ‖A i (B i (P m u))‖ ≤ Q * ℓ i ^ 120 / r i * ‖B i (P m u)‖ :=
        hPrice (hr i) (hℓ i).1 (w.I i) (w.meets i) (w.covers i) completedSectors hD
          (w.cap i) (w.F i) (w.bounded i) (w.cutoff i) (U i) (hU i)
          (w.C₁ / r i) (w.C₂ / (r i) ^ 2) (B i (P m u))
          ((hCountIff m (B i (P m u))).mpr ((hB i).count hFix))
      calc
        ‖(S i * P m) u‖ ≤ ‖A i (B i (P m u))‖ := (hB i).contract _
        _ ≤ Q * ℓ i ^ 120 / r i * ‖B i (P m u)‖ := hApplied
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hB i).contract (P m u) |>.trans
          ((fromSpectral (base c).F.number).toEvents.contract measurableSet_Iic u)) hNonneg
    · simpa only [T, ite_eq_right hi, norm_zero] using hNonneg
  have hEval (m : ℕ) (v : completedHilbert.E) :
      HasSum (fun i => T m i v) (K m v) :=
    (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum (hSum m)
  have hSelf (i : ℕ) : IsSelfAdjoint (S i) := by
    have hRaw : IsSelfAdjoint (A i) := by
      change IsSelfAdjoint (w.datedShell completedSectors U i)
      apply wickVertexDyadic_projectedShell_selfAdjoint
      change star (U i + star (U i)) = U i + star (U i)
      rw [star_add, star_star, add_comm]
    change star (B i * A i * B i) = B i * A i * B i
    simp only [star_mul, (hB i).self.star_eq, hRaw.star_eq, mul_assoc]
  refine ⟨K, hSum, ?_, ?_, ?_⟩
  · intro n m u v hu hv
    change P n u = u at hu
    change P m v = v at hv
    have hTerm (i : ℕ) : ⟪T n i u, v⟫_ℂ = ⟪u, T m i v⟫_ℂ := by
      by_cases hi : keep i
      · rw [hKeep n i hi u, hKeep m i hi v, hu, hv]
        simpa only [(hSelf i).adjoint_eq] using (S i).adjoint_inner_left v u
      · rw [hOmit n i hi u, hOmit m i hi v, inner_zero_left, inner_zero_right]
    have hLeft := (hEval n u).tendsto_sum_nat.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
    have hRight := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (hEval m v).tendsto_sum_nat
    apply tendsto_nhds_unique hLeft
    refine hRight.congr fun k => ?_
    rw [inner_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ => (hTerm i).symm
  · intro m v hv
    have hFix : P m v = v := hv
    have hStep (i : ℕ) : finiteCount (base c) (m + 1) (T m i v) := by
      by_cases hi : keep i
      · rw [hKeep m i hi v, hFix]
        have hInput := (hCountIff m (B i v)).mpr ((hB i).count hv)
        have hMiddle := (hCountIff (m + 1) (A i (B i v))).mp
          (datedColour_count C c R ρ (r i) (ℓ i) (w.I i) completedSectors (w.cap i)
            (w.F i) D (w.C₁ / r i) (w.C₂ / (r i) ^ 2) (U i) (hU i) hInput)
        exact (hB i).count hMiddle
      · rw [hOmit m i hi v]
        change P (m + 1) 0 = 0
        exact map_zero _
    change P (m + 1) (K m v) = K m v
    exact ((P (m + 1)).hasSum (hEval m v)).unique
      ((hEval m v).congr_fun fun i => hStep i)
  · intro m M v
    let f : completedHilbert.E → completedHilbert.E := M.act (base c)
    have hNumber : P m (f v) = f (P m v) :=
      M.number_commute (x := base c) measurableSet_Iic v
    have hTerm (i : ℕ) :
        Complex.I • T m i (f v) = f (Complex.I • T m i v) := by
      by_cases hi : keep i
      · rw [hKeep m i hi (f v), hKeep m i hi v, hNumber]
        have hMask (u : completedHilbert.E) : B i (f u) = f (B i u) := (hB i).motion M u
        have hMotion (u : completedHilbert.E) :
            Complex.I • A i (f u) = f (Complex.I • A i u) :=
          QG.Scalar.Integration.RegisteredSplitting.projected_motion C c R ρ (r i) (ℓ i) (w.I i) (w.cap i)
            (w.F i) D (w.C₁ / r i) (w.C₂ / (r i) ^ 2) (U i) (hU i) M u
        change Complex.I • B i (A i (B i (f (P m v)))) = f (Complex.I • B i (A i (B i (P m v))))
        simp only [← (B i).map_smul]
        rw [hMask (P m v), hMotion, hMask]
      · have hZero : f 0 = 0 :=
          (M.realAction_apply (base c) 0).symm.trans (map_zero _)
        rw [hOmit m i hi (f v), hOmit m i hi v, smul_zero, hZero]
    have hWeighted (u : completedHilbert.E) :
        Tendsto (fun k : ℕ => Complex.I • ∑ i ∈ Finset.range k, T m i u) atTop
          (𝓝 (Complex.I • K m u)) :=
      tendsto_const_nhds.smul (hEval m u).tendsto_sum_nat
    have hf : Continuous f := M.continuous_act (base c)
    change Complex.I • K m (f v) = f (Complex.I • K m v)
    apply tendsto_nhds_unique (hWeighted (f v))
    refine (hf.continuousAt.tendsto.comp (hWeighted v)).congr fun k => ?_
    change f (Complex.I • ∑ i ∈ Finset.range k, T m i v) =
      Complex.I • ∑ i ∈ Finset.range k, T m i (f v)
    simp only [Finset.smul_sum]
    rw [show f (∑ i ∈ Finset.range k, Complex.I • T m i v) =
      ∑ i ∈ Finset.range k, f (Complex.I • T m i v) from M.act_sum (base c) _ _]
    exact Finset.sum_congr rfl fun i _ => (hTerm i).symm

end QG.Scalar.Fields
