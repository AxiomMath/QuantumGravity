import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion

/-! Active covariance passes through the Cartesian spectator disintegration. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSpeciesSpectators

open ScalarModel ScalarModel.BH QG.Scalar.Binding Boson Boson.Removal Fields Recognition Scattering
open RegisteredSpeciesMotion RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open ScalarConversion (spectatorFibres)
open QG.Scalar.Binding.BindingSourceFubini (ae_productFubini_coe)
open private spinMatrix spinMatrix_gram character_total_add
  from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private spectatorChart spectatorChart_preserving
  from QG.Scalar.Fields.Occupation.ScalarConversionFock
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private continuous_total from QG.Scalar.Scattering.PhaseSpace.PairTripleConservation

set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev ModeLp (d : ℕ) := Lp ℂ 2 (dm d)

private theorem append_eq_iff {ι : Type*} {d n : ℕ}
    {p q : Fin d → ι} {k l : Fin n → ι} :
    Fin.append p k = Fin.append q l ↔ p = q ∧ k = l := by
  change Fin.appendEquiv d n (p, k) = Fin.appendEquiv d n (q, l) ↔ _
  rw [(Fin.appendEquiv d n).injective.eq_iff, Prod.mk.injEq]

private theorem shell_append (M : RadialMotion) {d n : ℕ} (p : Shell d) (k : Shell n) :
    M.shell (d+n) (Fin.append p k) = Fin.append (M.shell d p) (M.shell n k) := by
  funext i
  refine Fin.addCases (motive := fun i => _ = _) (fun j => ?_) (fun j => ?_) i <;>
    simp only [RadialMotion.shell, vacancyShellIsometry_apply, Fin.append_left, Fin.append_right]

private theorem smul_append {d n : ℕ} (z : ℝ) (p : Shell d) (k : Shell n) :
    z • Fin.append p k = Fin.append (z • p) (z • k) := by
  funext i
  refine Fin.addCases (motive := fun i => _ = _) (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.smul_apply, Fin.append_left, Fin.append_right]

private theorem spinMatrix_append (M : RadialMotion) (c : Constants) {d n : ℕ}
    (p : Shell d) (k : Shell n) (i j : Spins d) (a b : Spins n) :
    spinMatrix M c (Fin.append p k) (Fin.append i a) (Fin.append j b) =
      spinMatrix M c p i j * spinMatrix M c k a b := by
  cases M with
  | sign =>
    by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [spinMatrix, append_eq_iff, hi, ha, RowSign.weight, Fin.prod_univ_add]
  | mate =>
    by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [spinMatrix, append_eq_iff, hi, ha]
  | spatial y =>
    by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [spinMatrix, append_eq_iff, hi, ha, total_append, character_total_add]
  | rotate A hA =>
    simp [spinMatrix, QG.Scalar.Binding.BindingSourceRotation.spinWeight, Fin.prod_univ_add]

private def modeValue (M : RadialMotion) (c : Constants) {d : ℕ}
    (u : ModeLp d) (p : Shell d) (i : Spins d) : ℂ :=
  ∑ j : Spins d, spinMatrix M c (c.hbar • p) i j * M.scalar (u (p,j))

private theorem spinMatrix_measurable (M : RadialMotion) (c : Constants) {d : ℕ}
    (i j : Spins d) : Measurable (fun p : Shell d => spinMatrix M c (c.hbar • p) i j) := by
  cases M with
  | sign => exact measurable_const
  | mate => exact measurable_const
  | rotate L hL => exact measurable_const
  | spatial y =>
    by_cases hij : i = j
    · simp only [spinMatrix, hij, ite_true]
      have hχ : Continuous (fun k : Four => character c.hbar (0,y) k) := by
        unfold character
        fun_prop
      have ht : Continuous (total (n := d)) := continuous_total d
      have hs : Continuous (fun p : Shell d => c.hbar • p) := continuous_const_smul c.hbar
      exact (hχ.comp (ht.comp hs)).measurable
    · simp only [spinMatrix, hij, ite_false, measurable_const]

private theorem modeValue_measurable (M : RadialMotion) (c : Constants) {d : ℕ}
    (u : ModeLp d) (i : Spins d) : Measurable (fun p : Shell d => modeValue M c u p i) := by
  have hscalar : Measurable (M.scalar : ℂ → ℂ) := by
    cases M
    all_goals first | exact measurable_id | exact Complex.continuous_conj.measurable
  exact Finset.measurable_sum _ fun j _ =>
    (spinMatrix_measurable M c i j).mul
      (hscalar.comp ((Lp.stronglyMeasurable u).measurable.comp (measurable_id.prodMk measurable_const)))

private theorem spectatorFibres_ae {d n : ℕ} (u : ModeLp (d+n)) :
    ∀ᵐ x ∂dm n, ∀ᵐ y ∂dm d, spectatorFibres d n u x y = u (Removal.join y x) := by
  let e := spectatorChart d n
  let h := spectatorChart_preserving d n
  let U := trialLpReindex e h u
  have hU : ⇑U =ᵐ[(dm n).prod (dm d)] fun z => u (Removal.join z.2 z.1) := by
    have hr := Lp.coeFn_compMeasurePreserving u h
    filter_upwards [hr] with z hz
    change U z = u (joinEquiv d n z.swap) at hz
    rw [joinEquiv_apply] at hz
    exact hz
  filter_upwards [ae_productFubini_coe U, Measure.ae_ae_of_ae_prod hU] with x hx hy
  exact hx.trans hy

private theorem ae_dm_to_shell {d : ℕ} {P : Modes d → Prop}
    (h : ∀ᵐ z ∂dm d, P z) : ∀ᵐ k : Shell d ∂volume, ∀ a : Spins d, P (k,a) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ hk => ae_count_iff.mp hk

private theorem spectatorFibres_shell {d n : ℕ} (u : ModeLp (d+n)) :
    ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n, ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d,
      spectatorFibres d n u (k,a) (p,i) = u (Removal.join (p,i) (k,a)) :=
  (ae_dm_to_shell (spectatorFibres_ae u)).mono fun _ hk a => ae_dm_to_shell (hk a)

private theorem modeValue_append (M : RadialMotion) (c : Constants) {d n : ℕ}
    (u : ModeLp (d+n)) (p : Shell d) (k : Shell n) (i : Spins d) (a : Spins n) :
    modeValue M c u (Fin.append p k) (Fin.append i a) =
      ∑ b : Spins n, spinMatrix M c (c.hbar • k) a b *
        (∑ j : Spins d, spinMatrix M c (c.hbar • p) i j *
          M.scalar (u (Removal.join (p,j) (k,b)))) := by
  let f (l : Spins (d+n)) := spinMatrix M c (c.hbar • Fin.append p k) (Fin.append i a) l *
    M.scalar (u (Fin.append p k,l))
  have h : (∑ l, f l) = ∑ j : Spins d, ∑ b : Spins n, f (Fin.append j b) :=
    ((Fin.appendEquiv d n).sum_comp f).symm.trans
      (Fintype.sum_prod_type (fun z : Spins d × Spins n => f (Fin.append z.1 z.2)))
  change (∑ l, f l) = _
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f, smul_append, spinMatrix_append, Removal.join]
  ring

private theorem modeRead_join_iff (M : RadialMotion) (c : Constants) {d n : ℕ}
    (u u' : ModeLp (d+n)) :
    ModeRead M c u u' ↔
      ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n, ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d,
        u' (Removal.join (M.shell d p,i) (M.shell n k,a)) =
          ∑ b : Spins n, spinMatrix M c (c.hbar • k) a b *
            (∑ j : Spins d, spinMatrix M c (c.hbar • p) i j *
              M.scalar (u (Removal.join (p,j) (k,b)))) := by
  let P (q : Shell (d+n)) := ∀ l : Spins (d+n),
    u' (M.shell (d+n) q,l) = modeValue M c u q l
  have hP : MeasurableSet {q | P q} := by
    simp only [P, ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_eq_fun
      ((Lp.stronglyMeasurable u').measurable.comp
        ((M.shell (d+n)).continuous.measurable.prodMk measurable_const))
      (modeValue_measurable M c u l)
  have hPres := append_swap_volume_preserving d n
  have hInj : Function.Injective (fun z : Shell n × Shell d => Fin.append z.2 z.1) := by
    intro x y h
    exact Prod.ext (append_eq_iff.mp h).2 (append_eq_iff.mp h).1
  have hEmb := hPres.measurable.measurableEmbedding hInj
  change (∀ᵐ q : Shell (d+n) ∂volume, P q) ↔ _
  have hPS : MeasurableSet {z : Shell n × Shell d | P (Fin.append z.2 z.1)} :=
    hP.preimage hPres.measurable
  rw [← hPres.map_eq, hEmb.ae_map_iff, Measure.ae_prod_iff_ae_ae hPS]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro k
  rw [← ae_all_iff]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro p
  have eq (i : Spins d) (a : Spins n) :
      (u' (M.shell (d+n) (Fin.append p k), Fin.append i a) =
          modeValue M c u (Fin.append p k) (Fin.append i a)) ↔
        (u' (Removal.join (M.shell d p,i) (M.shell n k,a)) =
          ∑ b : Spins n, spinMatrix M c (c.hbar • k) a b *
            (∑ j : Spins d, spinMatrix M c (c.hbar • p) i j *
              M.scalar (u (Removal.join (p,j) (k,b))))) := by
    rw [shell_append, modeValue_append]
    rfl
  constructor
  · intro hp a i
    exact (eq i a).mp (hp (Fin.append i a))
  · intro hp l
    obtain ⟨⟨i,a⟩,rfl⟩ := (Fin.appendEquiv d n).surjective l
    exact (eq i a).mpr (hp a i)

private def FibreModeRead (M : RadialMotion) (c : Constants) {d n : ℕ}
    (u u' : ModeLp (d+n)) : Prop :=
  ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n, ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d,
    spectatorFibres d n u' (M.shell n k,a) (M.shell d p,i) =
      ∑ b : Spins n, spinMatrix M c (c.hbar • k) a b *
        modeValue M c (spectatorFibres d n u (k,b)) p i

private theorem modeRead_fibres_iff (M : RadialMotion) (c : Constants) {d n : ℕ}
    (u u' : ModeLp (d+n)) :
    ModeRead M c u u' ↔ FibreModeRead (d := d) (n := n) M c u u' := by
  rw [modeRead_join_iff, FibreModeRead]
  apply Filter.eventually_congr
  filter_upwards [spectatorFibres_shell (d := d) (n := n) u,
    (M.shell_preserving n).quasiMeasurePreserving.ae
      (spectatorFibres_shell (d := d) (n := n) u')] with k hk hk'
  apply forall_congr'
  intro a
  apply Filter.eventually_congr
  filter_upwards [ae_all_iff.mpr hk, (M.shell_preserving d).quasiMeasurePreserving.ae (hk' a)]
    with p hp hp'
  apply forall_congr'
  intro i
  simp only [hp' i, modeValue, hp]

private theorem ae_eval_mix {ι : Type*} [Fintype ι] {d : ℕ}
    (z : ι → ℂ) (u : ι → ModeLp d) :
    ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d,
      (∑ b, z b • u b : ModeLp d) (p,i) = ∑ b, z b * u b (p,i) := by
  refine ae_dm_to_shell (P := fun x : Modes d => (∑ b, z b • u b : ModeLp d) x =
    ∑ b, z b * u b x) ?_
  apply (Lp.coeFn_fun_finsetSum Finset.univ (fun b => z b • u b)).trans
  filter_upwards [ae_all_iff.mpr (fun b => Lp.coeFn_smul (z b) (u b))] with x hx
  exact Finset.sum_congr rfl fun b _ => hx b

private theorem lp_eq_at_moved_shell (M : RadialMotion) {d : ℕ} {u v : ModeLp d}
    (h : ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d,
      u (M.shell d p,i) = v (M.shell d p,i)) : u = v := by
  let e : Shell d ≃ᵐ Shell d :=
    { toEquiv := (M.shell d).toEquiv
      measurable_toFun := (M.shell d).continuous.measurable
      measurable_invFun := (M.shell d).symm.continuous.measurable }
  have h' := ((M.shell_preserving d).symm e).quasiMeasurePreserving.ae h
  have hEq : ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d, u (p,i) = v (p,i) := by
    filter_upwards [h'] with p hp i
    have hi := hp i
    change u (e (e.symm p),i) = v (e (e.symm p),i) at hi
    simpa only [e.apply_symm_apply] using hi
  apply Lp.ext
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable u).measurable (Lp.stronglyMeasurable v).measurable)).mpr
      (hEq.mono fun _ hp => ae_count_iff.mpr hp)

private def MixedRead (M : RadialMotion) (c : Constants) {ι : Type*} [Fintype ι] {d : ℕ}
    (W : ι → ι → ℂ) (u v : ι → ModeLp d) : Prop :=
  ∀ a, ∀ᵐ p : Shell d ∂volume, ∀ i : Spins d,
    v a (M.shell d p,i) = ∑ b, W a b * modeValue M c (u b) p i

private theorem mixedRead_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    (M : RadialMotion) (c : Constants) (A : ModeLp r →L[ℂ] ModeLp s)
    (hA : TransferMotion M c A) (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0)
    (u v : ι → ModeLp r) (h : MixedRead M c W u v) :
    MixedRead M c W (fun b => A (u b)) (fun a => A (v a)) := by
  let w (b : ι) : ModeLp r := ∑ a, conj (W a b) • v a
  have hRead (b : ι) : ModeRead M c (u b) (w b) := by
    have hv := (M.shell_preserving r).quasiMeasurePreserving.ae
      (ae_eval_mix (fun a => conj (W a b)) v)
    filter_upwards [hv, ae_all_iff.mpr h] with p hp hh i
    change w b (M.shell r p,i) = modeValue M c (u b) p i
    rw [hp i]
    simp only [fun a => hh a i]
    calc
      _ = ∑ j, (∑ a, conj (W a b) * W a j) * modeValue M c (u j) p i := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
      _ = _ := by simp [hW, ite_mul]
  have hMix (a : ι) : v a = ∑ b, W a b • w b := by
    apply lp_eq_at_moved_shell M
    have hw := (M.shell_preserving r).quasiMeasurePreserving.ae (ae_eval_mix (W a) w)
    filter_upwards [hw, h a, ae_all_iff.mpr hRead] with p hp hv hh i
    rw [hp i, hv i]
    exact Finset.sum_congr rfl fun b _ => congrArg (fun z => W a b * z) (hh b i).symm
  intro a
  have hAv : A (v a) = ∑ b, W a b • A (w b) := by
    rw [hMix a]
    simp only [_root_.map_sum, map_smul]
  have hout := (M.shell_preserving s).quasiMeasurePreserving.ae
    (ae_eval_mix (W a) (fun b => A (w b)))
  filter_upwards [hout, ae_all_iff.mpr (fun b => hA (hRead b))] with p hp hh i
  rw [hAv, hp i]
  exact Finset.sum_congr rfl fun b _ => congrArg (fun z => W a b * z) (hh b i)

/-- A bounded active map has the same radial motion law on all spectator
sectors if the lifted map applies it on the actual Cartesian fibres. -/
theorem transferMotion_of_fibre_read {r s n : ℕ} (M : RadialMotion) (c : Constants)
    (A : ModeLp r →L[ℂ] ModeLp s) (T : ModeLp (r+n) →L[ℂ] ModeLp (s+n))
    (hA : TransferMotion M c A)
    (hT : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres s n (T u) x = A (spectatorFibres r n u x)) :
    TransferMotion M c T := by
  intro u u' hu
  have hIn := (modeRead_fibres_iff M c u u').mp hu
  apply (modeRead_fibres_iff M c (T u) (T u')).mpr
  filter_upwards [hIn, ae_dm_to_shell (hT u),
    (M.shell_preserving n).quasiMeasurePreserving.ae (ae_dm_to_shell (hT u'))] with k hk h0 h1
  have h := mixedRead_transfer M c A hA (spinMatrix M c (c.hbar • k))
    (spinMatrix_gram M c (c.hbar • k))
    (fun a => spectatorFibres r n u (k,a))
    (fun a => spectatorFibres r n u' (M.shell n k,a)) hk
  intro a
  filter_upwards [h a] with p hp i
  rw [h1 a]
  simp only [h0]
  exact hp i

/-- The signed Hamiltonian needs only the two active motion laws. The
spectator sectors use the same maps, without a fresh covariance premise. -/
theorem signed_hamiltonian_of_active_transfers
    (D : ℕ → ModeLp 1 →L[ℂ] ModeLp 2) (c : Constants) {a : ℝ}
    (ha : 0 < a) (B : ℝ) (M : RadialMotion)
    (hTT : TransferMotion M c (stagePairTransfer D c a B))
    (hScalar : TransferMotion M c (ScalarConversion.stageModeTransfer c ha B)) :
    Function.Commute (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha B :
      Op completedHilbert) (M.act (base c)) :=
  signed_hamiltonian_of_spectator_transfers D c ha B M
    (fun n => transferMotion_of_fibre_read M c _ _ hTT (pairSpectatorTransfer_read D c a B n))
    (fun n => transferMotion_of_fibre_read M c _ _ hScalar
      (ScalarConversion.stageSpectatorTransfer_read c ha B n))

end QG.Scalar.Integration.RegisteredSpeciesSpectators
