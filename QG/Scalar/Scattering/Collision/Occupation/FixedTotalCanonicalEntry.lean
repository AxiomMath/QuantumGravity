import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalPairing

/-! Conversion of the canonical Cartesian spectator entries into the
invariant fixed-total variables. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private appendMomentum appendMomentum_zero appendMomentum_snoc measurable_appendMomentum
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

private theorem active_appendMomentum (a n : ℕ) (p : Shell (2+a)) (k : Shell n) :
    spectatorActiveShell a n (appendMomentum a n p k) = p := by
  induction n with
  | zero => rw [appendMomentum_zero, spectatorActiveShell]
  | succ n ih =>
    rw [← Fin.snoc_init_self k, appendMomentum_snoc, spectatorActiveShell_snoc]
    exact ih (Fin.init k)

private theorem jac_appendMomentum (c : Constants) (a n : ℕ) (p : Shell (2+a)) (k : Shell n) :
    jac c (appendMomentum a n p k) = jac c p * jac c k := by
  unfold jac appendMomentum
  let e := finCongr (Nat.add_assoc 2 a n).symm
  change (∏ i, Real.sqrt ((2 * Real.pi)^3 * 2 * ‖Fin.append p k (e i)‖ / c.hbar^3)) = _
  rw [Fintype.prod_equiv e _ (fun j => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖Fin.append p k j‖ / c.hbar^3))
    (fun _ => rfl), Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem appendMomentum_smul (s : ℝ) (a n : ℕ) (p : Shell (2+a)) (k : Shell n) :
    s • appendMomentum a n p k = appendMomentum a n (s • p) (s • k) := by
  funext i
  exact Fin.addCases (motive := fun j => s • Fin.append p k j = Fin.append (s • p) (s • k) j)
    (fun _ => by simp) (fun _ => by simp) (Fin.cast (Nat.add_assoc 2 a n).symm i)

/-- The Cartesian wave evaluated with the active legs made invariant and
with the spectators still in Fourier coordinates. -/
def activeInvariantWave (c : Constants) (a n : ℕ) (u : ∀ m, Sector (2+m))
    (p : Shell (2+a)) (k : Shell n) (i : Spins (2+a)) (l : Spins n) : ℂ :=
  jac c p * u (a+n) (appendMomentum a n (c.hbar⁻¹ • p) k) (appendSpins a n i l)

private theorem invariant_appendMomentum (c : Constants) (a n : ℕ) (u : ∀ m, Sector (2+m))
    (p : Shell (2+a)) (k : Shell n) (i : Spins (2+a)) (l : Spins n) :
    invariant c (u (a+n)) (appendMomentum a n p k) (appendSpins a n i l) =
      (jac c k : ℂ) * activeInvariantWave c a n u p (c.hbar⁻¹ • k) i l := by
  unfold invariant activeInvariantWave
  rw [jac_appendMomentum, Complex.ofReal_mul, appendMomentum_smul]
  ring

/-- The canonical spectator wave and the reindexed wave agree at every
active and spectator momentum and spin. -/
theorem activeInvariantWave_fock {c : Constants} (x : Realized c) (a n : ℕ) (u : x.H.E)
    (p : Shell (2+a)) (k : Shell n) (i : Spins (2+a)) (l : Spins n) :
    activeInvariantWave c a n (fun m => x.F.wave (2+m) u) p k i l = spectator x u k l p i := by
  unfold activeInvariantWave spectator invariant appendMomentum appendSpins
  congr 1
  have hcast (m : ℕ) (h : m = (2+a)+n) :
      x.F.wave m u (Fin.append (c.hbar⁻¹ • p) k ∘ Fin.cast h) (Fin.append i l ∘ Fin.cast h) =
        x.F.wave ((2+a)+n) u (Fin.append (c.hbar⁻¹ • p) k) (Fin.append i l) := by
    subst m
    rfl
  exact hcast _ (Nat.add_assoc 2 a n).symm

/-- After pulling the invariant kernel entry back to independent active and
physical spectator momenta, the full wave Jacobians contribute exactly the
squared spectator Jacobian. -/
theorem fixedTotalEntry_appendSharedSpectators (c : Constants) (M : BlockLaw) (a b n : ℕ)
    (u v : ∀ m, Sector (2+m)) (i : Spins (2+a)) (j : Spins (2+b))
    (z : Shell (2+a) × Shell (2+b)) (k : Shell n) :
    fixedTotalEntry M a b n (fun m => invariant c (u m)) (fun m => invariant c (v m)) i j
        (appendSharedSpectators a b n (z,k)) =
      (jac c k ^ 2 : ℝ) * (∑ l : Spins n,
        conj (activeInvariantWave c b n v z.2 (c.hbar⁻¹ • k) j l) * M (2+a) (2+b) z.1 z.2 i j *
          activeInvariantWave c a n u z.1 (c.hbar⁻¹ • k) i l) := by
  simp only [fixedTotalEntry, appendSharedSpectators, active_appendMomentum, invariant_appendMomentum,
    map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Eliminate the spectator Jacobian in a global integral of a lifted
kernel entry. The active conserving measure is the same on both sides. -/
theorem physicalSpectatorMeasure_cartesian
    {c : Constants} {x : Realized c} (p : Packets x) (a b n : ℕ)
    {F : SpectatorShells a b n → ℂ} (hF : Measurable F)
    {G : (Shell (2+a) × Shell (2+b)) × Shell n → ℂ} (hG : Measurable G)
    (hFG : ∀ z k, F (appendSharedSpectators a b n (z,k)) =
      (jac c k ^ 2 : ℝ) * G (z,c.hbar⁻¹ • k)) :
    (Integrable F (physicalSpectatorMeasure p a b n) ↔
      Integrable G ((p.measure (2+a) (2+b)).prod volume)) ∧
    (∫ z, F z ∂physicalSpectatorMeasure p a b n) =
      ∫ z, G z ∂(p.measure (2+a) (2+b)).prod volume := by
  let μ := p.measure (2+a) (2+b)
  let : SigmaFinite μ := conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  let ν := spectatorMomentumMeasure n
  let w (k : Shell n) := ENNReal.ofReal (jac c k ^ 2)
  let S (k : Shell n) := c.hbar • k
  let S' (k : Shell n) := c.hbar⁻¹ • k
  let A := appendSharedSpectators a b n
  let G' (z : (Shell (2+a) × Shell (2+b)) × Shell n) := G (z.1,S' z.2)
  let w' (z : (Shell (2+a) × Shell (2+b)) × Shell n) := w z.2
  have hw : Measurable w := by unfold w jac; fun_prop
  have hw' : Measurable w' := hw.comp measurable_snd
  have hwf : ∀ᵐ z ∂μ.prod ν, w' z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hS : Measurable S := measurable_const_smul _
  have hS' : Measurable S' := measurable_const_smul _
  have hcomp : Measurable G' :=
    hG.comp (measurable_fst.prodMk (hS'.comp measurable_snd))
  have hmap : (μ.prod ν).withDensity w' = (μ.prod volume).map (Prod.map id S) := by
    change (μ.prod ν).withDensity (fun z => w z.2) = _
    rw [← prod_withDensity_right hw, ← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id]
    exact congrArg (μ.prod ·) (spectatorMomentumMeasure_withDensity_jac_sq c n)
  have h1 : F ∘ A =ᵐ[μ.prod ν] fun z => (w' z).toReal • G' z :=
    Eventually.of_forall fun z => by
      change F (A z) = (ENNReal.ofReal (jac c z.2 ^ 2)).toReal • G' z
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
      exact hFG z.1 z.2
  have h2 : G' ∘ Prod.map id S =ᵐ[μ.prod volume] G := Eventually.of_forall fun z => by
    simp [G', S', S, smul_smul, c.quantum.ne']
  have hA := (measurable_appendSharedSpectators a b n).aemeasurable (μ := μ.prod ν)
  have hSmap := (measurable_id.prodMap hS).aemeasurable (μ := μ.prod volume)
  constructor
  · calc
      _ ↔ Integrable (F ∘ A) (μ.prod ν) := integrable_map_measure hF.aestronglyMeasurable hA
      _ ↔ Integrable (fun z => (w' z).toReal • G' z) (μ.prod ν) := integrable_congr h1
      _ ↔ Integrable G' ((μ.prod ν).withDensity w') :=
        (integrable_withDensity_iff_integrable_smul' hw' hwf).symm
      _ ↔ Integrable (G' ∘ Prod.map id S) (μ.prod volume) := by
        rw [hmap]
        exact integrable_map_measure hcomp.aestronglyMeasurable hSmap
      _ ↔ _ := integrable_congr h2
  · calc
      _ = ∫ z, (F ∘ A) z ∂μ.prod ν := integral_map hA hF.aestronglyMeasurable
      _ = ∫ z, (w' z).toReal • G' z ∂μ.prod ν := integral_congr_ae h1
      _ = ∫ z, G' z ∂(μ.prod ν).withDensity w' :=
        (integral_withDensity_eq_integral_toReal_smul hw' hwf _).symm
      _ = ∫ z, (G' ∘ Prod.map id S) z ∂μ.prod volume := by
        rw [hmap]
        exact integral_map hSmap hcomp.aestronglyMeasurable
      _ = _ := integral_congr_ae h2

private theorem measurable_activeInvariantWave (c : Constants) (a n : ℕ) (u : ∀ m, Sector (2+m))
    (hu : ∀ i, Measurable (fun p => u (a+n) p i))
    (i : Spins (2+a)) (l : Spins n) :
    Measurable (fun z : Shell (2+a) × Shell n => activeInvariantWave c a n u z.1 z.2 i l) := by
  have hj : Measurable (fun p : Shell (2+a) => (jac c p : ℂ)) := by unfold jac; fun_prop
  exact (hj.comp measurable_fst).mul ((hu _).comp
    (measurable_appendMomentum a n ((measurable_const_smul _).comp measurable_fst) measurable_snd))

private theorem measurable_invariant_wave (c : Constants) {m : ℕ} (u : Sector m)
    (hu : ∀ i, Measurable (fun p => u p i)) (i : Spins m) :
    Measurable (fun p => invariant c u p i) := by
  have hj : Measurable (fun p : Shell m => (jac c p : ℂ)) := by unfold jac; fun_prop
  exact hj.mul ((hu i).comp (measurable_const_smul _))

/-- One spin entry of the canonical lift, with only the active legs
invariant. The spectator momentum remains Cartesian. -/
def cartesianSpectatorEntry {c : Constants} (x : Realized c) (M : BlockLaw) (a b n : ℕ)
    (u v : x.H.E) (i : Spins (2+a)) (j : Spins (2+b)) (l : Spins n)
    (z : (Shell (2+a) × Shell (2+b)) × Shell n) : ℂ :=
  conj (spectator x v z.2 l z.1.2 j) * M (2+a) (2+b) z.1.1 z.1.2 i j * spectator x u z.2 l z.1.1 i

set_option maxHeartbeats 500000 in
/-- The physical global lift of a single block, with all its shared
spectators, is the integral of the corresponding fixed-total lift. This
identity applies to measurable canonical wave representatives and absolutely
integrable spin entries. -/
theorem lifted_eq_integral_fixedTotalLifted {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (a b n : ℕ) (u v : x.H.E)
    (hM : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hu : ∀ i, Measurable (fun z => x.F.wave (2+(a+n)) u z i))
    (hv : ∀ j, Measurable (fun z => x.F.wave (2+(b+n)) v z j))
    (hC : ∀ i j l, Integrable (cartesianSpectatorEntry x M a b n u v i j l)
      ((p.measure (2+a) (2+b)).prod volume)) :
    lifted p M (2+a) (2+b) n u v = (conservingNormalization.toReal : ℂ) *
      (∫ P : Four, fixedTotalLifted M P a b n
        (fun m => invariant c (x.F.wave (2+m) u)) (fun m => invariant c (x.F.wave (2+m) v))) := by
  let U (m : ℕ) := invariant c (x.F.wave (2+m) u)
  let V (m : ℕ) := invariant c (x.F.wave (2+m) v)
  let C := cartesianSpectatorEntry x M a b n u v
  have hU : ∀ i, Measurable (fun q => U (a+n) q i) := measurable_invariant_wave c _ hu
  have hV : ∀ i, Measurable (fun q => V (b+n) q i) := measurable_invariant_wave c _ hv
  have hF (i j) : Measurable (fixedTotalEntry M a b n U V i j) := by
    unfold fixedTotalEntry
    apply Finset.measurable_sum
    intro l _
    exact ((Complex.continuous_conj.measurable.comp ((hV _).comp measurable_snd)).mul
      ((hM i j).comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
        ((measurable_spectatorActiveShell b n).comp measurable_snd)))).mul ((hU _).comp measurable_fst)
  have hG (i j) : Measurable (fun z => ∑ l, C i j l z) := by
    apply Finset.measurable_sum
    intro l _
    let Z := (Shell (2+a) × Shell (2+b)) × Shell n
    have hW (a : ℕ) (w : x.H.E) (i : Spins (2+a))
        (hw : ∀ r, Measurable (fun z => x.F.wave (2+(a+n)) w z r)) :
        Measurable (fun z : Shell (2+a) × Shell n => spectator x w z.2 l z.1 i) := by
      simpa only [activeInvariantWave_fock] using
        (measurable_activeInvariantWave c a n (fun m => x.F.wave (2+m) w) hw i l)
    have hPL : Measurable (fun z : Z => (z.1.1,z.2)) := measurable_fst.fst.prodMk measurable_snd
    have hPR : Measurable (fun z : Z => (z.1.2,z.2)) := measurable_fst.snd.prodMk measurable_snd
    have hL : Measurable (fun z : Z => spectator x u z.2 l z.1.1 i) := by
      change Measurable ((fun q : Shell (2+a) × Shell n => spectator x u q.2 l q.1 i) ∘
        (fun z : Z => (z.1.1,z.2)))
      exact (hW a u i hu).comp hPL
    have hR : Measurable (fun z : Z => spectator x v z.2 l z.1.2 j) := by
      change Measurable ((fun q : Shell (2+b) × Shell n => spectator x v q.2 l q.1 j) ∘
        (fun z : Z => (z.1.2,z.2)))
      exact (hW b v j hv).comp hPR
    have hK : Measurable (fun z : Z => M (2+a) (2+b) z.1.1 z.1.2 i j) := (hM i j).comp measurable_fst
    change Measurable (fun z : Z =>
      conj (spectator x v z.2 l z.1.2 j) * M (2+a) (2+b) z.1.1 z.1.2 i j * spectator x u z.2 l z.1.1 i)
    exact ((Complex.continuous_conj.measurable.comp hR).mul hK).mul hL
  have he (i j) := physicalSpectatorMeasure_cartesian p a b n (hF i j) (hG i j)
    (fun z k => by simpa only [C, cartesianSpectatorEntry, activeInvariantWave_fock] using
      (fixedTotalEntry_appendSharedSpectators c M a b n
        (fun m => x.F.wave (2+m) u) (fun m => x.F.wave (2+m) v) i j z k))
  let : SigmaFinite (p.measure (2+a) (2+b)) := conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  have hsum (l) : Integrable (fun z => ∑ i, ∑ j, C i j l z)
      ((p.measure (2+a) (2+b)).prod volume) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hC i j l))
  have hnest (l) : (∫ k, ∫ z, contraction (M (2+a) (2+b))
      (spectator x u k l) (spectator x v k l) z ∂p.measure (2+a) (2+b)) =
      ∑ i, ∑ j, ∫ z, C i j l z ∂(p.measure (2+a) (2+b)).prod volume := by
    change (∫ k, ∫ z, ∑ i, ∑ j, C i j l (z,k) ∂p.measure (2+a) (2+b)) = _
    rw [← integral_prod_symm _ (hsum l),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hC i j l))]
    simp_rw [integral_finsetSum _ (fun j _ => hC _ j l)]
    rfl
  have hcart (i j) : (∫ z, fixedTotalEntry M a b n U V i j z ∂physicalSpectatorMeasure p a b n) =
      ∑ l, ∫ z, C i j l z ∂(p.measure (2+a) (2+b)).prod volume :=
    (he i j).2.trans (integral_finsetSum _ (fun l _ => hC i j l))
  have hs : (∑ i, ∑ j, ∫ z, fixedTotalEntry M a b n U V i j z ∂physicalSpectatorMeasure p a b n) =
      ∑ l : Spins n, ∫ k, ∫ z, contraction (M (2+a) (2+b))
        (spectator x u k l) (spectator x v k l) z ∂p.measure (2+a) (2+b) := by
    simp_rw [hcart, hnest]
    calc
      _ = ∑ i, ∑ l, ∑ j, ∫ z, C i j l z ∂(p.measure (2+a) (2+b)).prod volume := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hI (i j) := (he i j).1.mpr (integrable_finsetSum _ (fun l _ => hC i j l))
  rw [← integral_fixedTotalLifted p M a b n U V hM hU hV hI, hs]
  rw [lifted, ite_eq_left (by omega : 2 ≤ 2+a ∧ 2 ≤ 2+b)]
  norm_cast
  rw [Nat.add_assoc 2 a n, Nat.add_assoc 2 b n]

end QG.Scalar.Scattering
