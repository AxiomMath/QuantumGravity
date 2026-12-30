import QG.Scalar.Scattering.PairComparison.PairShiftScalar
import QG.Scalar.Scattering.PairComparison.PairShiftFlow

/-! Finite-count entries of the bounded scalar pair shift. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private pairShiftScalar_spectator pairShiftScalar_entry
  from QG.Scalar.Scattering.PairComparison.PairShiftScalar
open private hardShift_cartesian_congr hardShift_symmetricSector_congr
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private lowerClock_shiftGated_integral from QG.Scalar.Scattering.Shifts.HardShiftGatedPairing
open private spectator_ae_of_wave_eq from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private liftSectors spectator_smul from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private skewExponential_deriv_zero from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow

variable {c : Constants} {x : Realized c} {B : ℝ}

/-- The scalar pair shift and its adjoint, tested through occupation `N`. -/
def pairShiftEntry (x : Realized c) {B : ℝ} (d : HardShift.Data c B)
    (N : ℕ) (u v : x.H.E) (z : ℂ) : Prop :=
  let P := LowerClock.cut x B N
  let f := fun a b => LowerClock.shiftPair d (pairShiftScalar a) b
  let ok := fun (a : Sector 2) (b : Sector 3) =>
    HardShift.Domain d (pairShiftScalar a) ∧ SymmetricSector (cartesian c b)
  let raising (a b : x.H.E) := ∑ n ∈ Finset.range (N-2), RadialForms.lifted x f n a b
  (∀ n ∈ Finset.range (N-2), RadialForms.Sections x f ok n (P u) (P v) ∧
    RadialForms.Sections x f ok n (P v) (P u)) ∧
  z = raising (P u) (P v) - conj (raising (P v) (P u))

private theorem pairShiftEntry_sections (hB : 0 < B) (hb : B ≤ c.mass/2)
    (N n : ℕ) (u v : x.H.E) :
    let P := LowerClock.cut x B N
    let d := hardShiftData c hB hb
    RadialForms.Sections x (fun a b => LowerClock.shiftPair d (pairShiftScalar a) b)
      (fun a b => HardShift.Domain d (pairShiftScalar a) ∧ SymmetricSector (cartesian c b))
      n (P u) (P v) := by
  intro P d b
  refine ⟨?_, ?_⟩
  · filter_upwards [pairShiftScalar_spectator x b (P u),
      lowerClock_shiftDomain hB hb n (pairShiftProject x b (P u)) (P v) b] with k hk hdom
    exact ⟨hardShiftData_domain c hB hb
      (hardShift_symmetricSector_congr (hardShift_cartesian_congr c hk) hdom.1.1), hdom.2⟩
  · have hi := (lowerClock_shiftGated_integral hB hb N n (pairShiftProject x b u) v b).1
    rw [← pairShiftProject_cut x b B N u] at hi
    exact hi.congr (pairShiftScalar_entry x d b (P u) (P v))

private theorem pairShiftEntry_lift_congr (d : HardShift.Data c B) (n : ℕ)
    {u u' v v' : x.H.E}
    (hu : x.F.wave (2+n) u =ᵐ[volume] x.F.wave (2+n) u')
    (hv : x.F.wave (3+n) v =ᵐ[volume] x.F.wave (3+n) v') :
    RadialForms.lifted x (fun a b => LowerClock.shiftPair d (pairShiftScalar a) b) n u v =
      RadialForms.lifted x (fun a b => LowerClock.shiftPair d (pairShiftScalar a) b) n u' v' := by
  unfold RadialForms.lifted
  apply congrArg ((RadialForms.coefficient 2 3 n : ℂ) * ·)
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
  filter_upwards [spectator_ae_of_wave_eq (r := 2) hu b,
    spectator_ae_of_wave_eq (r := 3) hv b] with k huk hvk
  refine lowerClock_shiftPair_congr d (huk.mono fun _ hq => ?_) hvk
  exact congrArg (fun f : Spins 2 → ℂ => fun s => if allScalar s then f s else 0) hq

private theorem pairShiftEntry_block_cut (hB : 0 < B) (hb : B ≤ c.mass/2)
    {N n : ℕ} (hn : n+3 ≤ N) (u v : x.H.E) :
    pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v =
      RadialForms.lifted x (fun a b => LowerClock.shiftPair (hardShiftData c hB hb)
        (pairShiftScalar a) b) n (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  have hw (m : ℕ) (h₂ : 2 ≤ m) (hm : m ≤ n+3) (w : x.H.E) :
      x.F.wave m (LowerClock.cut x B (n+3) w) =ᵐ[volume]
        x.F.wave m (LowerClock.cut x B N w) := by
    filter_upwards [LowerClock.cut_wave x B (n+3) m w, LowerClock.cut_wave x B N m w]
      with k hk hk'
    rw [hk,hk']
    simp [Finset.mem_Icc, h₂, hm, hm.trans hn]
  exact (pairShiftBlock_scalar x hB hb n u v).2.trans
    (pairShiftEntry_lift_congr _ n (hw _ (by omega) (by omega) u) (hw _ (by omega) (by omega) v))

private theorem pairShiftEntry_lift_zero (d : HardShift.Data c B) (n : ℕ) (u : x.H.E) :
    RadialForms.lifted x (fun a b => LowerClock.shiftPair d (pairShiftScalar a) b)
      n u (0 : x.H.E) = 0 := by
  have he (b : Spins n) :
      ∀ᵐ k : Shell n ∂volume, spectator (r := 3) x (0 : x.H.E) k b =ᵐ[volume] (0 : Sector 3) := by
    filter_upwards [spectator_smul (r := 3) (0 : ℂ) (0 : x.H.E) b] with k hk
    simpa only [zero_smul] using hk
  have hz (b : Spins n) :
      (∫ k, LowerClock.shiftPair d (pairShiftScalar (spectator x u k b))
        (spectator (r := 3) x 0 k b)) = 0 := by
    rw [← integral_zero (μ := (volume : Measure (Shell n))) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [he b] with k hk
    rw [lowerClock_shiftPair_congr d EventuallyEq.rfl hk]
    simp [LowerClock.shiftPair, sectorInner, cartesian]
  unfold RadialForms.lifted
  simp only [hz, Finset.sum_const_zero, mul_zero]

private theorem pairShiftEntry_block_zero (hB : 0 < B) (hb : B ≤ c.mass/2)
    {N n : ℕ} (hn : N < 3+n) (u v : x.H.E) (hv : finiteCount x N v) :
    pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v = 0 := by
  have hw : x.F.wave (3+n) (LowerClock.cut x B (n+3) v) =ᵐ[volume] x.F.wave (3+n) 0 := by
    have hz := Fields.wave_zero (liftSectors x) (3+n)
    filter_upwards [LowerClock.cut_wave x B (n+3) (3+n) v,
      (finiteCount_iff N v).mp hv _ hn, hz] with k hk hvk hzero
    change x.F.wave (3+n) (0 : x.H.E) k = 0 at hzero
    rw [hk, hvk, hzero]
    split_ifs <;> rfl
  exact (pairShiftBlock_scalar x hB hb n u v).2.trans
    ((pairShiftEntry_lift_congr _ n EventuallyEq.rfl hw).trans
      (pairShiftEntry_lift_zero _ n _))

private theorem pairShiftEntry_raising (hB : 0 < B) (hb : B ≤ c.mass/2)
    (R : Op x.H) (he : ∀ u v, ⟪v,R u⟫_ℂ =
      ∑' n, pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v)
    {N : ℕ} (u v : x.H.E) (hv : finiteCount x N v) :
    ⟪v,R u⟫_ℂ = ∑ n ∈ Finset.range (N-2),
      RadialForms.lifted x (fun a b => LowerClock.shiftPair (hardShiftData c hB hb)
        (pairShiftScalar a) b) n (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  rw [he, tsum_eq_sum (s := Finset.range (N-2))]
  · refine Finset.sum_congr rfl fun n hn => pairShiftEntry_block_cut hB hb ?_ u v
    have := Finset.mem_range.mp hn
    omega
  · intro n hn
    apply pairShiftEntry_block_zero hB hb _ u v hv
    rw [Finset.mem_range] at hn
    omega

theorem pairShiftFlow_entries (hB : 0 < B) (hb : B ≤ c.mass/2)
    (R : Op x.H) (he : ∀ u v, ⟪v,R u⟫_ℂ =
      ∑' n, pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v)
    (hX : (R-R.adjoint).adjoint = -(R-R.adjoint)) :
    (pairShiftFlow (R-R.adjoint) hX).entries (pairShiftEntry x (hardShiftData c hB hb)) := by
  intro N D u v y _ _ hu hv hy
  simp only [pairShiftFlow_apply] at hy
  rw [hy.unique (skewExponential_deriv_zero (R-R.adjoint) u)]
  refine ⟨fun n _ => ⟨pairShiftEntry_sections hB hb N n u v,
    pairShiftEntry_sections hB hb N n v u⟩, ?_⟩
  simp only [sub_apply, inner_sub_right, adjoint_inner_right]
  rw [← inner_conj_symm (R v) u,
    pairShiftEntry_raising hB hb R he u v hv, pairShiftEntry_raising hB hb R he v u hu]

end QG.Scalar.Scattering
