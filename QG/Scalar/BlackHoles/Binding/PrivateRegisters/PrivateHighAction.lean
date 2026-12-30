import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivatePhase
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRows
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRecoil

/-! Exchange with the physical high factor on all the occupied rows.
Keep the entire two-register space through the signed recoil. -/

noncomputable section

open QG.ScalarModel QG.Spectral QG.Recognition QG.Canonical.Exchange
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Binding.PrivateHighAction

open PrivateTaylor (Moment ball phaseOp monomial)
open PrivateRows (Full rowAddress rowIso)
open ReceiptPulsePath (negativePart negativePart_projection)
open QG.Scalar.Records (ket_inner)
open private basisIso basisIso_ket orthonormalPairs from QG.Canonical.BlackHoles.Exchange
open private ball_measurable momentum_measurable from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor

variable {c : Constants} {x : Realized c} {N d : ℕ} {K : Hilbert}
    (J : Split x.H (Dits d) K)

private def insert (Z : Iso (Dits N) x.H) : Iso (Register (Fin N × Fin d)) K :=
  basisIso (fun q : Fin N × Fin d => J.pair (Z (ket q.1)) (ket q.2))
    (orthonormalPairs J ((EuclideanSpace.basisFun (Fin N) ℂ).orthonormal.comp_linearIsometry Z)
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal)

/-- Put the actual high digits and the input on the two sides of the
split, restricted to one complete address row. -/
def row (Z : Iso (Dits N) x.H) (σ : Fin 8) {β : ℕ} (h : Full N d σ β) :
    Iso (ExchangeRegister d) K :=
  (insert J Z).comp (rowIso σ h)

theorem row_ket (Z : Iso (Dits N) x.H) (σ : Fin 8) {β : ℕ} (h : Full N d σ β) (q r : Fin d) :
    row J Z σ h (ket (q,r)) = J.pair (Z (ket (rowAddress σ h q))) (ket r) := by
  change insert J Z (rowIso σ h (ket (q,r))) = _
  rw [PrivateRows.rowIso_ket]
  exact basisIso_ket _ _ _

private theorem zero_moment (x : Realized c) (L : ℝ) (k : ℕ) :
    monomial x L (⟨0,Fin.elim0⟩ : Moment k) = RowMomentum.cut x (ball L) := by
  have hb := momentum_measurable c (ball_measurable L)
  change x.F.charge.bounded _ = x.F.charge.P (PrivateTaylor.momentum c ⁻¹' ball L)
  rw [← boundedInd x.F.charge hb]
  congr 1

private theorem row_ext {Z : Iso (Dits N) x.H} {σ : Fin 8} {β : ℕ} {h : Full N d σ β}
    (A B : Op K) (W : Unitary (ExchangeRegister d) (ExchangeRegister d))
    (hket : ∀ q r, A (row J Z σ h (ket (q,r))) = B (row J Z σ h (W (ket (q,r))))) :
    ∀ v, A (row J Z σ h v) = B (row J Z σ h (W v)) := by
  let V := (row J Z σ h).toContinuousLinearMap
  suffices A.comp V = B.comp (V.comp W.toLinearIsometry.toContinuousLinearMap) from
    fun v => DFunLike.congr_fun this v
  apply onTotal (basisTotal (EuclideanSpace.basisFun (Fin d × Fin d) ℂ).toHilbertBasis)
  rintro ⟨q,r⟩
  rw [OrthonormalBasis.coe_toHilbertBasis]
  exact hket q r

private theorem row_fixed {Z : Iso (Dits N) x.H} {σ : Fin 8} {β : ℕ} {h : Full N d σ β}
    {L : ℝ} (hz : ∀ v, RowMomentum.cut x (ball L) (Z v) = Z v) :
    ∀ v, J.left.pull (RowMomentum.cut x (ball L)) (row J Z σ h v) = row J Z σ h v := by
  refine row_ext J (h := h) _ 1 (LinearIsometryEquiv.refl _ _) ?_
  intro q r
  change J.left.pull (RowMomentum.cut x (ball L)) (row J Z σ h (ket (q,r))) = row J Z σ h (ket (q,r))
  rw [row_ket, J.first, hz]

section Lift

variable {ι : Type} {sz ord : ι → ℕ} {lim : ι → ℝ}
    (Z : ∀ i, Iso (Dits (sz i)) x.H) (σ : ι → Fin 8)

local notation "T[" i "]" => monomial x (lim i) (k := ord i)

/-- A single high involution exchanges every complete row, and acts
in exactly the same way on each Cartesian momentum moment. -/
theorem lift (M : ∀ i, Moment (ord i) → Moment (ord i) → ℂ)
    (hz : ∀ i v, RowMomentum.cut x (ball (lim i)) (Z i v) = Z i v)
    (across : ∀ i j, i ≠ j → ∀ a b q r,
      ⟪T[i] a (Z i (ket q)), T[j] b (Z j (ket r))⟫_ℂ = 0)
    (within : ∀ i a b v u,
      ⟪T[i] a (Z i v), T[i] b (Z i u)⟫_ℂ = M i a b * ⟪v,u⟫_ℂ) :
    ∃ U : Unitary K K, Function.Involutive U ∧
      (∀ v : K.E, (∀ i a q j, ⟪J.pair (T[i] a (Z i (ket q))) (ket j), v⟫_ℂ = 0) → U v = v) ∧
      ∀ (i : ι) (β : ℕ) (h : Full (sz i) d (σ i) β),
        let V := row J (Z i) (σ i) h
        (∀ v, U (V v) = V (PrivateLogical.swap d v)) ∧
        ∀ a v, U (J.left.pull (T[i] a) (V v)) = J.left.pull (T[i] a) (V (PrivateLogical.swap d v)) := by
  have hw (i : ι) (a b : Moment (ord i)) (q r : Fin (sz i)) :
      ⟪T[i] a (Z i (ket q)), T[i] b (Z i (ket r))⟫_ℂ = if q = r then M i a b else 0 := by
    rw [within, ket_inner]
    split <;> simp
  obtain ⟨U,hU,hact,hfix⟩ := PrivateRecoil.exists_unitary J sz
    (fun i => Moment (ord i)) (fun i a q => T[i] a (Z i (ket q))) M across hw
    (fun i => PrivateRows.permutation (sz i) d (σ i)) (fun i => PrivateRows.permutation_involutive _ _ _)
  refine ⟨U,hU,hfix,?_⟩
  intro i β h V
  have hrow (a : Moment (ord i)) : ∀ v, U (J.left.pull (T[i] a) (V v)) =
      J.left.pull (T[i] a) (V (PrivateLogical.swap d v)) := by
    refine row_ext J (Z := Z i) (h := h)
      ((unitaryOp U).comp (J.left.pull (T[i] a))) (J.left.pull (T[i] a)) (PrivateLogical.swap d) ?_
    intro q r
    change U (J.left.pull (T[i] a) (V (ket (q,r)))) =
      J.left.pull (T[i] a) (V (PrivateLogical.swap d (ket (q,r))))
    dsimp only [V]
    rw [PrivateLogical.swap_ket, row_ket, row_ket, J.first, J.first,
      hact i a (rowAddress (σ i) h q) r, PrivateRows.permutation_row]
  refine ⟨fun v => ?_,hrow⟩
  have hzero := hrow ⟨0,Fin.elim0⟩ v
  dsimp only [V] at hzero
  rwa [zero_moment, row_fixed J (hz i), row_fixed J (hz i)] at hzero

end Lift

variable {L : ℝ} {k : ℕ}

local notation "T" => monomial x L (k := k)
local notation "Q" => RowMomentum.cut x (ball L)

/-- The positive generator on the joint physical carrier. -/
def generator (U : Unitary K K) : Op K := Real.pi • negativePart U

theorem bounds {U : Unitary K K} (hU : Function.Involutive U) :
    0 ≤ generator U ∧ IsSelfAdjoint (generator U) ∧ ‖generator U‖ ≤ Real.pi := by
  have hp := negativePart_projection U hU
  have h : 0 ≤ generator U := smul_nonneg Real.pi_pos.le hp.nonneg
  refine ⟨h, IsSelfAdjoint.of_nonneg h, ?_⟩
  rw [generator, norm_smul, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  exact mul_le_of_le_one_right Real.pi_pos.le hp.norm_le

/-- Both signs of the recoil give the same joint error on a complete
row. The operator estimate already includes an entangled input. -/
theorem recoil {Z : Iso (Dits N) x.H} {σ : Fin 8} {β : ℕ} (h : Full N d σ β)
    (U : Unitary K K) (hz : ∀ v, Q (Z v) = Z v)
    (hrow : ∀ v, U (row J Z σ h v) = row J Z σ h (PrivateLogical.swap d v))
    (hmom : ∀ a v, U (J.left.pull (T a) (row J Z σ h v)) =
      J.left.pull (T a) (row J Z σ h (PrivateLogical.swap d v)))
    (positive : Bool) (X : Space3) (hL : 0 ≤ L) (hsmall : ‖X‖ * L ≤ 1/2)
    (v : (ExchangeRegister d).E) :
    let R := J.left.pull (phaseOp x positive X)
    let V := row J Z σ h
    ‖generator U (R (V v)) - R (V (PrivateLogical.generator d v))‖ ≤
      2 * Real.pi * (‖X‖ * L)^(k+1) * ‖v‖ := by
  intro R V
  have hv (u) : J.left.pull Q (V u) = V u := row_fixed J hz u
  have hc := PrivatePhase.phase_commutator x J L positive X k U (V v) hL hsmall (hv v)
    (by dsimp only [V]; rw [hrow]; exact hv _) (fun a => by dsimp only [V]; rw [hmom,hrow])
  rw [V.norm_map] at hc
  have he : generator U (R (V v)) - R (V (PrivateLogical.generator d v)) =
      (Real.pi : ℂ) • ((1/2 : ℂ) • (R (U (V v)) - U (R (V v)))) := by
    have hs : U (V v) = V (PrivateLogical.swap d v) := hrow v
    simp only [generator, PrivateLogical.generator, negativePart, ← Complex.coe_smul,
      smul_apply, sub_apply, one_apply_eq_self, map_smul, map_sub]
    change _ - _ = (Real.pi : ℂ) • ((1 / 2 : ℂ) • (R (U (V v)) - U (R (V v))))
    rw [hs, ← smul_sub, ← smul_sub, sub_sub_sub_cancel_left]
    rfl
  rw [he, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    norm_div, norm_one, Complex.norm_ofNat, norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1/2))
    Real.pi_pos.le).trans_eq (by ring)

end QG.Scalar.Binding.PrivateHighAction
