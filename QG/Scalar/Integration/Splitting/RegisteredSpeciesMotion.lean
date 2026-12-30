import QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion
import QG.Scalar.Scattering.Radial.RadialMotionUpper
import QG.Scalar.Scattering.Radial.RadialMotionSpectator
import QG.Scalar.Scattering.RadialRegistration

/-! The signed two-species generator respects the original radial motions. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSpeciesMotion

open ScalarModel ScalarModel.BH QG.Scalar.Binding Boson Boson.Removal Fields Recognition Scattering
open RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open private adjoint_commute from QG.Scalar.Scattering.Radial.RadialMotionUpper
open private spinMatrix spinMatrix_gram jac_shell character_total_add
  from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

set_option autoImplicit false

private theorem commute_real_smul {c : Constants} {x : Realized c} (M : RadialMotion)
    {T : Op x.H} (hT : Function.Commute T (M.act x)) (a : ℝ) :
    Function.Commute (a • T : Op x.H) (M.act x) := by
  intro v
  change a • T (M.act x v) = M.act x (a • T v)
  rw [hT v, ← M.realAction_apply x (a • T v), map_smul, M.realAction_apply]

private theorem commute_finset_sum {ι : Type*} {c : Constants} {x : Realized c}
    (M : RadialMotion) (s : Finset ι) (T : ι → Op x.H)
    (hT : ∀ i ∈ s, Function.Commute (T i) (M.act x)) :
    Function.Commute (∑ i ∈ s, T i : Op x.H) (M.act x) := by
  intro v
  simp only [_root_.sum_apply, M.act_sum]
  exact Finset.sum_congr rfl fun i hi => hT i hi v

/-- The two factors of (i) turn the adjoint difference into a real
multiple, so the signed Hamiltonian also commutes with the antiunitary mate. -/
theorem signed_hamiltonian_of_transfers
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (M : RadialMotion)
    (hPair : Function.Commute (pairFockTransfer D c (completedSectors.fock c.hbar) a B) (M.act (base c)))
    (hScalar : Function.Commute (ScalarConversion.stageFockTransfer c (completedSectors.fock c.hbar) ha B)
      (M.act (base c))) :
    Function.Commute (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B : Op completedHilbert)
      (M.act (base c)) := by
  let P := pairFockTransfer D c (completedSectors.fock c.hbar) a B
  let C := ScalarConversion.stageFockTransfer c (completedSectors.fock c.hbar) ha B
  let T : Op (base c).H := stageFockTransfer D c (completedSectors.fock c.hbar) ha B
  have hT : Function.Commute T (M.act (base c)) := by
    intro v
    change P (M.act (base c) v) + C (M.act (base c) v) =
      M.act (base c) (P v + C v)
    exact congrArg₂ (· + ·) (hPair v) (hScalar v) |>.trans
      (M.act_add (base c) (P v) (C v)).symm
  have hAdj := adjoint_commute M (x := base c) hT
  have hDiff : Function.Commute (T - T.adjoint : Op (base c).H) (M.act (base c)) := by
    intro v
    change T (M.act (base c) v) - T.adjoint (M.act (base c) v) =
      M.act (base c) (T v - T.adjoint v)
    rw [hT v, hAdj v, M.act_sub]
  have hSign : (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B : Op completedHilbert) =
      (-(c.hbar * Real.pi / 2) : ℝ) • (T - T.adjoint) := by
    change Complex.I • (((c.hbar * Real.pi / 2 : ℝ) : ℂ) • (Complex.I • (T - T.adjoint))) = _
    rw [smul_smul, smul_smul, mul_comm Complex.I ((c.hbar * Real.pi / 2 : ℝ) : ℂ),
      mul_assoc, Complex.I_mul_I, mul_neg, mul_one]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact congrArg (fun z : ℂ => z • (T - T.adjoint)) (Complex.ofReal_neg _).symm
  rw [hSign]
  exact commute_real_smul M hDiff _

/-- Each species uses the same finite count cutoff as in the installed
Hamiltonian. The transfer commutations follow by summing the rows. -/
theorem signed_hamiltonian_of_rows
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (M : RadialMotion)
    (hTT : ∀ n, Function.Commute (pairFockRow D c (completedSectors.fock c.hbar) a B n) (M.act (base c)))
    (hScalar : ∀ n, Function.Commute (ScalarConversion.stageFockRow c (completedSectors.fock c.hbar) ha B n)
      (M.act (base c))) :
    Function.Commute (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B : Op completedHilbert)
      (M.act (base c)) :=
  signed_hamiltonian_of_transfers D c ha B M
    (commute_finset_sum (x := base c) M (Finset.range ⌊B ^ 4⌋₊)
      (pairFockRow D c (completedSectors.fock c.hbar) a B) fun n _ => hTT n)
    (commute_finset_sum (x := base c) M (Finset.range ⌊B ^ 4⌋₊)
      (ScalarConversion.stageFockRow c (completedSectors.fock c.hbar) ha B) fun n _ => hScalar n)

/-- The labelled motion law tested at the moved Cartesian momentum. The
spin matrix and spatial character use the same physical momenta as the Fock action. -/
def ModeRead (M : RadialMotion) (c : Constants) {d : ℕ}
    (u u' : Lp ℂ 2 (dm d)) : Prop :=
  ∀ᵐ k : Shell d ∂volume, ∀ a : Spins d,
    u' (M.shell d k, a) =
      ∑ b : Spins d, spinMatrix M c (c.hbar • k) a b * M.scalar (u (k, b))

/-- The covariance premise on a staged active transfer before spectators or Bose screening. -/
def TransferMotion (M : RadialMotion) (c : Constants) {r s : ℕ}
    (A : Lp ℂ 2 (dm r) →L[ℂ] Lp ℂ 2 (dm s)) : Prop :=
  ∀ ⦃u u'⦄, ModeRead M c u u' → ModeRead M c (A u) (A u')

private theorem onSector_spin (M : RadialMotion) (c : Constants) {d : ℕ}
    (u : Sector d) (k : Shell d) (a : Spins d) :
    M.onSector c u (M.shell d k) a =
      ∑ b, spinMatrix M c k a b * M.scalar (u k b) := by
  cases M with
  | sign =>
    rw [show RadialMotion.sign.shell d k = k from rfl]
    simp [RadialMotion.onSector, spinMatrix, RadialMotion.scalar, ite_mul]
  | mate =>
    rw [show RadialMotion.mate.shell d k = -k from rfl]
    simp [RadialMotion.onSector, spinMatrix, RadialMotion.scalar, ite_mul]
  | spatial y =>
    rw [show (RadialMotion.spatial y).shell d k = k from rfl]
    simp [RadialMotion.onSector, spinMatrix, RadialMotion.scalar, ite_mul]
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    have hBack : vacancyShellIsometry R.symm d (vacancyShellIsometry R d k) = k := by
      funext i
      simp [vacancyShellIsometry_apply]
    change QG.Scalar.Binding.BindingSourceRotation.spinMix R
        (u (vacancyShellIsometry R.symm d (vacancyShellIsometry R d k))) a =
      ∑ b, QG.Scalar.Binding.BindingSourceRotation.spinWeight R a b * u k b
    rw [hBack]
    rfl

private theorem fock_wave_motion {c : Constants} (x : Realized c) (M : RadialMotion)
    (d : ℕ) (v : x.H.E) :
    ∀ᵐ k : Shell d ∂volume, ∀ a : Spins d,
      x.F.wave d (M.act x v) (M.shell d k) a =
        ∑ b, spinMatrix M c (c.hbar • k) a b * M.scalar (x.F.wave d v k b) := by
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell d)) c.quantum.ne'
  filter_upwards [hScale.ae ((M.shell_preserving d).quasiMeasurePreserving.ae
    (M.invariant_wave x d v)), hScale.ae (ae_shell_leg_ne_zero d)] with k hk hLegs
  intro a
  have he := congrFun hk a
  change invariant c (x.F.wave d (M.act x v)) (M.shell d (c.hbar • k)) a =
    M.onSector c (invariant c (x.F.wave d v)) (M.shell d (c.hbar • k)) a at he
  rw [onSector_spin] at he
  have hJ : (jac c (c.hbar • k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hLegs).ne'
  apply mul_left_cancel₀ hJ
  change (jac c (M.shell d (c.hbar • k)) : ℂ) *
    x.F.wave d (M.act x v) (c.hbar⁻¹ • M.shell d (c.hbar • k)) a = _ at he
  rw [jac_shell M, map_smul, inv_smul_smul₀ c.quantum.ne'] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [invariant, inv_smul_smul₀ c.quantum.ne', map_mul, M.scalar_real]
  ring

private theorem hardFockColumn_modeRead {c : Constants} (x : Realized c) (M : RadialMotion)
    (d : ℕ) (v : x.H.E) :
    ModeRead M c (hardFockColumn x.F d v) (hardFockColumn x.F d (M.act x v)) := by
  have hColumn (u : x.H.E) : ∀ᵐ p : Shell d ∂volume, ∀ a : Spins d,
      hardFockColumn x.F d u (p, a) = x.F.wave d u p a :=
    (Measure.ae_ae_of_ae_prod (hardFockColumn_ae x.F d u)).mono fun _ h => ae_count_iff.mp h
  filter_upwards [hColumn v, (M.shell_preserving d).quasiMeasurePreserving.ae
    (hColumn (M.act x v)), fock_wave_motion x M d v] with k h v' hMotion
  intro a
  rw [v' a, hMotion a]
  exact Finset.sum_congr rfl fun b _ => congrArg (fun z => spinMatrix M c (c.hbar • k) a b * M.scalar z)
    (h b).symm

private theorem spin_inner {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0)
    (u v : ι → V) :
    (∑ a, ⟪∑ b, W a b • u b, ∑ b, W a b • v b⟫_ℂ) = ∑ b, ⟪u b, v b⟫_ℂ := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ j, ∑ i, (conj (W a i) * W a j) * ⟪u i, v j⟫_ℂ := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, ∑ i, (∑ a, conj (W a i) * W a j) * ⟪u i, v j⟫_ℂ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
    _ = ∑ i, ∑ j, (∑ a, conj (W a i) * W a j) * ⟪u i, v j⟫_ℂ := Finset.sum_comm
    _ = _ := by simp [hW, ite_mul]

private theorem modeRead_inner (M : RadialMotion) (c : Constants) {d : ℕ}
    {u u' v v' : Lp ℂ 2 (dm d)} (hu : ModeRead M c u u') (hv : ModeRead M c v v') :
    ⟪u', v'⟫_ℂ = M.scalar ⟪u, v⟫_ℂ := by
  have hInner (f g : Lp ℂ 2 (dm d)) :
      ⟪f, g⟫_ℂ = ∫ k : Shell d, ∑ a : Spins d, ⟪f (k,a), g (k,a)⟫_ℂ := by
    rw [L2.inner_def]
    have hfg := L2.integrable_inner (𝕜 := ℂ) f g
    change Integrable (fun z : Modes d => ⟪f z, g z⟫_ℂ)
      ((volume : Measure (Shell d)).prod (count : Measure (Spins d))) at hfg
    change (∫ z : Modes d, ⟪f z, g z⟫_ℂ ∂
      ((volume : Measure (Shell d)).prod (count : Measure (Spins d)))) = _
    rw [integral_prod _ hfg]
    simp only [integral_count]
  rw [hInner, hInner, M.scalar_integral, ← (M.shell_preserving d).integral_comp
    (M.shell d).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hu, hv] with k hk hl
  simp only [hk, hl]
  rw [show (∑ a, ⟪∑ b, spinMatrix M c (c.hbar • k) a b * M.scalar (u (k,b)),
      ∑ b, spinMatrix M c (c.hbar • k) a b * M.scalar (v (k,b))⟫_ℂ) =
      ∑ b, ⟪M.scalar (u (k,b)), M.scalar (v (k,b))⟫_ℂ from
    spin_inner _ (spinMatrix_gram M c (c.hbar • k)) _ _]
  simp only [_root_.map_sum, RCLike.inner_apply', map_mul, M.scalar_conj]

private theorem hardFockCollision_commute {c : Constants} (x : Realized c)
    (M : RadialMotion) {r s : ℕ}
    (A : Lp ℂ 2 (dm r) →L[ℂ] Lp ℂ 2 (dm s)) (hA : TransferMotion M c A) :
    Function.Commute (hardFockCollision x.F A) (M.act x) := by
  intro v
  apply ext_inner_left ℂ
  intro u
  obtain ⟨u, rfl⟩ := M.act_surjective x u
  rw [M.inner_act]
  have h := modeRead_inner M c (hardFockColumn_modeRead x M s u)
    (hA (hardFockColumn_modeRead x M r v))
  simpa only [hardFockCollision, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right] using h

/-- Covariance on the labelled spectator transfers passes through the
physical Fock columns and their outgoing Bose screening. -/
theorem signed_hamiltonian_of_spectator_transfers
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (M : RadialMotion)
    (hTT : ∀ n, TransferMotion M c (pairSpectatorTransfer D c a B n))
    (hScalar : ∀ n, TransferMotion M c (ScalarConversion.stageSpectatorTransfer c ha B n)) :
    Function.Commute (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B :
      Op completedHilbert) (M.act (base c)) :=
  signed_hamiltonian_of_rows D c ha B M
    (fun n => commute_real_smul M (hardFockCollision_commute (base c) M _ (hTT n)) _)
    (fun n => commute_real_smul M (hardFockCollision_commute (base c) M _ (hScalar n)) _)

/-- A physical row can also be checked by a weak active pairing. Its
matrix-element formula carries the Bose coefficient in `lifted`. -/
theorem row_commute_of_active_pairing {c : Constants} {x : Realized c}
    (M : RadialMotion) {r s n : ℕ} {A : Op x.H}
    {b : Canonical.RadialForms.Pairing r s} {ok : Sector r → Sector s → Prop}
    (hMotion : M.PairInvariant c b ok)
    (hSections : ∀ u v, Canonical.RadialForms.Sections x b ok n u v)
    (hRow : ∀ u v, ⟪v, A u⟫_ℂ = Canonical.RadialForms.lifted x b n u v) :
    Function.Commute A (M.act x) := by
  intro u
  apply ext_inner_left ℂ
  intro v
  obtain ⟨v, rfl⟩ := M.act_surjective x v
  rw [M.inner_act, hRow, hRow]
  exact M.lifted_motion hMotion (hSections u v) (hSections (M.act x u) (M.act x v))

/-- Active weak laws for the pair and triple transfers suffice on every
spectator count, given the corresponding section and row readings. -/
theorem signed_hamiltonian_of_active_pairings
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (M : RadialMotion)
    {tt : Canonical.RadialForms.Pairing 1 2} {scalar : Canonical.RadialForms.Pairing 1 3}
    {ttOK : Sector 1 → Sector 2 → Prop} {scalarOK : Sector 1 → Sector 3 → Prop}
    (hTT : M.PairInvariant c tt ttOK) (hScalar : M.PairInvariant c scalar scalarOK)
    (hTTSections : ∀ n u v, Canonical.RadialForms.Sections (base c) tt ttOK n u v)
    (hScalarSections : ∀ n u v, Canonical.RadialForms.Sections (base c) scalar scalarOK n u v)
    (hTTRow : ∀ n (u v : (base c).H.E),
      ⟪v, pairFockRow D c (completedSectors.fock c.hbar) a B n u⟫_ℂ =
        Canonical.RadialForms.lifted (base c) tt n u v)
    (hScalarRow : ∀ n (u v : (base c).H.E),
      ⟪v, ScalarConversion.stageFockRow c (completedSectors.fock c.hbar) ha B n u⟫_ℂ =
        Canonical.RadialForms.lifted (base c) scalar n u v) :
    Function.Commute (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B :
      Op completedHilbert) (M.act (base c)) :=
  signed_hamiltonian_of_rows D c ha B M
    (fun n => row_commute_of_active_pairing M hTT (hTTSections n) (hTTRow n))
    (fun n => row_commute_of_active_pairing M hScalar (hScalarSections n) (hScalarRow n))

end QG.Scalar.Integration.RegisteredSpeciesMotion
