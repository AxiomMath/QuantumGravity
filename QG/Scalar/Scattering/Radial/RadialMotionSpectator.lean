import QG.Scalar.Scattering.Radial.RadialMotionGeometry
import QG.Scalar.Scattering.Radial.RadialTransformMotionWave
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostLift
import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! A motion acts on an active section by the active action together
with a finite unitary mixing of the spectator labels. Use this mixing
inside the two diagonal integrals, so cross sections need no independent
readability assumptions. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding BindingSourceRotation Recognition Canonical.RadialForms
open private spinWeight_gram from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private spectator_append from QG.Scalar.Scattering.PhaseSpace.CollisionBoostLift
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {r s n : ℕ}

private def spinMatrix (S : RadialMotion) (c : Constants) (k : Shell n)
    (a b : Spins n) : ℂ :=
  match S with
  | .sign => if a = b then RowSign.weight a else 0
  | .mate => if a = b then 1 else 0
  | .spatial y => if a = b then character c.hbar (0,y) (total k) else 0
  | .rotate A hA => spinWeight (vacancyLorentzRotation A hA).val a b

private theorem gram_diagonal (d : Spins n → ℂ) (hd : ∀ a, ‖d a‖ = 1) (i j : Spins n) :
    (∑ a, conj (if a = i then d a else 0) * (if a = j then d a else 0)) =
      if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp only [ite_true, mul_comm (conj (d i)), Complex.mul_conj', hd, Complex.ofReal_one, one_pow]
    · simp [h]
  · intro a _ ha
    simp [ha]
  · simp

private theorem spinMatrix_gram (S : RadialMotion) (c : Constants) (k : Shell n)
    (i j : Spins n) :
    (∑ a, conj (S.spinMatrix c k a i) * S.spinMatrix c k a j) =
      if i = j then 1 else 0 := by
  cases S with
  | sign =>
    refine gram_diagonal RowSign.weight (fun a => ?_) i j
    unfold RowSign.weight
    rw [norm_prod]
    exact Finset.prod_eq_one fun b _ => by split <;> simp
  | mate => exact gram_diagonal (fun _ => 1) (fun _ => norm_one) i j
  | spatial y =>
    refine gram_diagonal (fun _ => character c.hbar (0,y) (total k)) (fun _ => ?_) i j
    rw [character, mul_comm, Complex.norm_exp_ofReal_mul_I]
  | rotate A hA =>
    simpa only [spinMatrix, BindingInternalRotation.spatial_rotationMatrix] using
      spinWeight_gram (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)) i j

private theorem character_total_add (c : Constants) (y : Space3) (p k : Four) :
    character c.hbar (0,y) (p + k) =
      character c.hbar (0,y) p * character c.hbar (0,y) k := by
  simp only [character, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, inner_add_right,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  congr 1
  ring

private theorem spinMix_append (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (u : Spins (r+n) → ℂ) (i : Spins r) (a : Spins n) :
    spinMix R u (Fin.append i a) =
      ∑ b : Spins n, spinWeight R a b *
        spinMix R (fun j : Spins r => u (Fin.append j b)) i := by
  let f (l : Spins (r+n)) := spinWeight R (Fin.append i a) l * u l
  have h : (∑ l, f l) = ∑ j : Spins r, ∑ b : Spins n, f (Fin.append j b) :=
    ((Fin.appendEquiv r n).sum_comp f).symm.trans
      (Fintype.sum_prod_type (fun t : Spins r × Spins n => f (Fin.append t.1 t.2)))
  change (∑ l, f l) = _
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [spinMix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f,spinWeight,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  ring

private theorem onSector_append (S : RadialMotion) (c : Constants)
    (u : Sector (r+n)) (p : Shell r) (k : Shell n) (i : Spins r) (a : Spins n) :
    S.onSector c u (Fin.append p (S.shell n k)) (Fin.append i a) =
      ∑ b, S.spinMatrix c k a b *
        S.onSector c (fun (q : Shell r) j => u (Fin.append q k) (Fin.append j b)) p i := by
  cases S with
  | sign =>
    rw [show sign.shell n k = k from rfl]
    simp [onSector, spinMatrix, ite_mul, RowSign.weight, Fin.prod_univ_add]
    ring
  | mate =>
    have he : -(Fin.append p (mate.shell n k)) = Fin.append (-p) k := by
      change -(Fin.append p (-k)) = _
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t <;> simp
    simp [onSector, he, spinMatrix, ite_mul]
  | spatial y =>
    rw [show (spatial y).shell n k = k from rfl]
    simp [onSector, spinMatrix, ite_mul, total_append, character_total_add]
    ring
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    have he : vacancyShellIsometry R.symm (r+n) (Fin.append p (vacancyShellIsometry R n k)) =
        Fin.append (vacancyShellIsometry R.symm r p) k := by
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t <;> simp
    change spinMix R (u (vacancyShellIsometry R.symm (r+n)
      (Fin.append p (vacancyShellIsometry R n k)))) (Fin.append i a) = _
    rw [he]
    exact spinMix_append R _ i a

private theorem onSector_real (S : RadialMotion) (c : Constants) (u : Sector r)
    (d : ℝ) (p : Shell r) (i : Spins r) :
    S.onSector c (fun q j => (d : ℂ) * u q j) p i = d * S.onSector c u p i := by
  cases S <;> simp only [onSector, map_mul, Complex.conj_ofReal, spinMix, Finset.mul_sum]
  · ring
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

private theorem jac_shell (S : RadialMotion) (c : Constants) (k : Shell n) :
    jac c (S.shell n k) = jac c k := by
  simp only [jac, shell, vacancyShellIsometry_apply, LinearIsometryEquiv.norm_map]

variable {c : Constants} {x : Realized c}

private theorem spectator_matrix (S : RadialMotion) (x : Realized c)
    (r n : ℕ) (u : x.H.E) :
    ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n,
      spectator (r := r) x (S.act x u) (S.shell n k) a =ᵐ[volume]
        ∑ b, S.spinMatrix c (c.hbar • k) a b • S.onSector c (spectator x u k b) := by
  have hw := Measure.ae_ae_of_ae_prod ((append_swap_volume_preserving r n).quasiMeasurePreserving.ae
    (S.invariant_wave x (r+n) u))
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne'
  filter_upwards [hs.ae ((S.shell_preserving n).quasiMeasurePreserving.ae hw),
    hs.ae (ae_shell_leg_ne_zero n)] with k hk hk0
  have hJ : (jac c (c.hbar • k) : ℂ) ≠ 0 := by
    exact_mod_cast (jac_pos_of_legs c hk0).ne'
  intro a
  filter_upwards [hk] with p hp
  funext i
  have he := congrFun hp (Fin.append i a)
  change invariant c (x.F.wave (r+n) (S.act x u))
    (Fin.append p (S.shell n (c.hbar • k))) (Fin.append i a) =
    S.onSector c (invariant c (x.F.wave (r+n) u))
      (Fin.append p (S.shell n (c.hbar • k))) (Fin.append i a) at he
  rw [spectator_append, S.jac_shell, onSector_append, map_smul, inv_smul_smul₀ c.quantum.ne'] at he
  apply mul_left_cancel₀ hJ
  rw [he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hf : (fun (q : Shell r) j =>
      invariant c (x.F.wave (r+n) u) (Fin.append q (c.hbar • k)) (Fin.append j b)) =
      fun q j => (jac c (c.hbar • k) : ℂ) * spectator x u k b q j := by
    funext q j
    rw [spectator_append, inv_smul_smul₀ c.quantum.ne']
  rw [hf, onSector_real]
  ring

/-- The weak section test implies equivariance at every spectator count.
Both sides are integrated on the original Cartesian shell. -/
theorem lifted_motion (S : RadialMotion) {b : Pairing r s} {ok : Sector r → Sector s → Prop}
    (h : S.PairInvariant c b ok) {u v : x.H.E} (hu : Sections x b ok n u v)
    (hv : Sections x b ok n (S.act x u) (S.act x v)) :
    lifted x b n (S.act x u) (S.act x v) = S.scalar (lifted x b n u v) := by
  have hord (m : ℕ) (w : x.H.E) : ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n,
      Ordered (cartesian c (spectator (r := m) x w k a)) :=
    ae_all_iff.mpr (spectator_cartesian_ordered m n w)
  have hP := S.shell_preserving n
  rw [Canonical.RadialForms.lifted, Canonical.RadialForms.lifted, map_mul, S.scalar_real,
    ← integral_finsetSum _ (fun a _ => (hv a).2),
    ← integral_finsetSum _ (fun a _ => (hu a).2),
    S.scalar_integral, ← hP.integral_comp (S.shell n).toHomeomorph.measurableEmbedding]
  congr 1
  apply integral_congr_ae
  filter_upwards [S.spectator_matrix x r n u, S.spectator_matrix x s n v,
    hord r u, hord s v, hP.quasiMeasurePreserving.ae (hord r (S.act x u)),
    hP.quasiMeasurePreserving.ae (hord s (S.act x v)),
    ae_all_iff.mpr (fun a => (hu a).1),
    hP.quasiMeasurePreserving.ae (ae_all_iff.mpr (fun a => (hv a).1))]
    with k he hf hou hov hou' hov' ha ha'
  exact h _ (S.spinMatrix_gram c (c.hbar • k)) _ _ _ _ hou hov hou' hov' ha ha' he hf

end QG.Scalar.Scattering.RadialMotion
