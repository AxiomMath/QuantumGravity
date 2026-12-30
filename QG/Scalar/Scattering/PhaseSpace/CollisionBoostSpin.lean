import QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

/-! The spin algebra for a signed Wick matrix element. The active
indices are transported in the kernel, and the common spectator indices
are paired in their original screened Hilbert space. -/

noncomputable section
open scoped ComplexConjugate Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

variable {r s n : ℕ}

def boostSpin (L : Lorentz) (p : Shell r) (i a : Spins r) : ℂ :=
  ∏ l, componentTransport L.L (p l) (i l) (a l)

/-- Pullback of the outgoing and incoming indices of a kernel. -/
def KernelBoostAt (M : KernelRS r s) (L : Lorentz) (p : Shell r) (q : Shell s) : Prop :=
  ∀ i j, M p q i j = ∑ a, ∑ b, conj (boostSpin L q j b) *
    M (momentumMap L ∘ p) (momentumMap L ∘ q) a b * boostSpin L p i a

/-- The spin sum in a contraction at a given pair of momenta. -/
def spinBracket (M : Spins r → Spins s → ℂ) (u : Spins r → ℂ) (v : Spins s → ℂ) :=
  ∑ i, ∑ j, conj (v j) * M i j * u i

theorem KernelBoostAt.bracket {M : KernelRS r s} {L : Lorentz} {p : Shell r} {q : Shell s}
    (h : KernelBoostAt M L p q) (u : Spins r → ℂ) (v : Spins s → ℂ) :
    spinBracket (M (momentumMap L ∘ p) (momentumMap L ∘ q)) (transport L.L p u)
      (transport L.L q v) = spinBracket (M p q) u v := by
  let N := M (momentumMap L ∘ p) (momentumMap L ∘ q)
  let W (i : Spins r) (j : Spins s) (a : Spins r) (b : Spins s) :=
    conj (v j) * (conj (boostSpin L q j b) * N a b * boostSpin L p i a) * u i
  have hexpand (a : Spins r) (b : Spins s) :
      conj (transport L.L q v b) * N a b * transport L.L p u a = ∑ i, ∑ j, W i j a b := by
    change conj (∑ j, boostSpin L q j b * v j) * N a b * (∑ i, boostSpin L p i a * u i) = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold W
    ring
  change (∑ a, ∑ b, conj (transport L.L q v b) * N a b * transport L.L p u a) = _
  simp_rw [hexpand]
  rw [show (∑ a, ∑ b, ∑ i, ∑ j, W i j a b) = ∑ i, ∑ j, ∑ a, ∑ b, W i j a b from by
    have he := Finset.sum_comm (s := (Finset.univ : Finset (Spins r × Spins s)))
      (t := (Finset.univ : Finset (Spins r × Spins s)))
      (f := fun ab ij => W ij.1 ij.2 ab.1 ab.2)
    simpa only [Fintype.sum_prod_type] using he]
  unfold spinBracket
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]
  simp only [Finset.mul_sum, Finset.sum_mul, W, N]

private theorem transport_append (L : Lorentz) (p : Shell r) (k : Shell n)
    (u : Spins (r+n) → ℂ) (i : Spins r) (l : Spins n) :
    transport L.L (Fin.append p k) u (Fin.append i l) =
      transport L.L p (fun a => transport L.L k (fun b => u (Fin.append a b)) l) i := by
  let f (j : Spins (r+n)) := (∏ t, componentTransport L.L (Fin.append p k t)
    (j t) (Fin.append i l t)) * u j
  have he : (∑ j, f j) = ∑ a : Spins r, ∑ b : Spins n, f (Fin.append a b) :=
    ((Fin.appendEquiv r n).sum_comp f).symm.trans
      (Fintype.sum_prod_type (fun ab : Spins r × Spins n => f (Fin.append ab.1 ab.2)))
  change (∑ j, f j) = _
  rw [he]
  simp only [f, Fin.prod_univ_add, Fin.append_left, Fin.append_right, transport,
    Finset.mul_sum, mul_assoc]

private theorem spectator_screen {p : Shell r} {k : Shell n}
    {u : Spins (r+n) → ℂ} (hu : SpinScreened (Fin.append p k) u) (i : Spins r) :
    SpinScreened k (fun l => u (Fin.append i l)) := by
  intro l b
  have he (a : Component) :
      Fin.append i (Function.update b l a) =
        Function.update (Fin.append i b) (Fin.natAdd r l) a := by
    funext t
    refine Fin.addCases (fun j => ?_) (fun j => ?_) t
    · have h : Fin.castAdd n j ≠ Fin.natAdd r l := by
        intro h
        have he' := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at he'
        omega
      simp [Function.update_of_ne, h]
    · by_cases h : j = l
      · subst j
        simp
      · simp [Function.update_of_ne, h]
  simp_rw [he]
  simpa only [Fin.append_right] using hu (Fin.natAdd r l) (Fin.append i b)

def spectatorBracket (M : Spins r → Spins s → ℂ) (n : ℕ)
    (u : Spins (r+n) → ℂ) (v : Spins (s+n) → ℂ) :=
  ∑ l : Spins n, spinBracket M (fun i => u (Fin.append i l)) (fun j => v (Fin.append j l))

theorem KernelBoostAt.spectator {M : KernelRS r s} {L : Lorentz} {p : Shell r} {q : Shell s}
    (h : KernelBoostAt M L p q) {k : Shell n} (hk : ∀ i, k i ≠ 0)
    {u : Spins (r+n) → ℂ} (v : Spins (s+n) → ℂ) (hu : SpinScreened (Fin.append p k) u) :
    spectatorBracket (M (momentumMap L ∘ p) (momentumMap L ∘ q)) n
      (transport L.L (Fin.append p k) u) (transport L.L (Fin.append q k) v) =
      spectatorBracket (M p q) n u v := by
  unfold spectatorBracket
  simp_rw [transport_append, h.bracket]
  unfold spinBracket
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Spins n)))
    (t := (Finset.univ : Finset (Spins r))) (f := fun l i =>
      ∑ j, conj (v (Fin.append j l)) * M p q i j * u (Fin.append i l))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Spins n)))
    (t := (Finset.univ : Finset (Spins s))) (f := fun l j =>
      conj (v (Fin.append j l)) * M p q i j * u (Fin.append i l))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpair := transport_lorentz_pair L hk (fun l => v (Fin.append j l)) (spectator_screen hu i)
  simpa only [Finset.mul_sum, mul_left_comm (M p q i j), mul_assoc] using
    congrArg (fun z : ℂ => M p q i j * z) hpair

end QG.Scalar.Scattering
