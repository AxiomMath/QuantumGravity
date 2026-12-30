import QG.Scalar.Fields.Transfers.MovingDistinguishedTrialOriginal
import QG.Boson.Removal.Transfer
import QG.Boson.JointFlight

/-! Free-energy transfer of the original distinguished row with all spectators. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private movingDistinguishedJoin movingDistinguishedJoin_preserving
  from QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight

variable {d e n : ℕ}

def movingDistinguishedSoftRadius (a : MovingDistinguishedActive d) : ℝ :=
  ∑ i : Fin d, ‖a.2.1 i‖

/-- The physical free energy at one end of a row, in the original
wave numbers and with the spectator sum present. -/
def movingDistinguishedEndEnergy (h : ℝ)
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) : ℝ :=
  h * (‖p.2.1‖ + movingDistinguishedSoftRadius p.1 + ∑ j : Fin n, ‖p.2.2.1 j‖)

private theorem movingDistinguishedEndEnergy_nonneg {h : ℝ} (hh : 0 ≤ h)
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) :
    0 ≤ movingDistinguishedEndEnergy h p := by
  unfold movingDistinguishedEndEnergy movingDistinguishedSoftRadius
  positivity

private theorem movingDistinguishedEndEnergy_measurable (h : ℝ) :
    Measurable (movingDistinguishedEndEnergy (d := d) (n := n) h) := by
  refine (((measurable_snd.fst.norm).add ?_).add ?_).const_mul h
  · exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst.snd.fst).norm
  · exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd.snd.fst).norm

/-- The incoming argument is the same one used by the transfer integral.
In particular the full spectator configuration is unchanged. -/
def movingDistinguishedIncoming
    (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e) :
    MovingDistinguishedActive e × (Space3 × Modes n) :=
  (p.2,(p.1.2.1 + movingDistinguishedPhysicalTransfer 1 1 (p.1.1,p.2),p.1.2.2))

private theorem movingDistinguishedIncoming_measurable :
    Measurable (movingDistinguishedIncoming (d := d) (e := e) (n := n)) := by
  exact measurable_snd.prodMk ((measurable_fst.snd.fst.add
    ((movingDistinguishedPhysicalTransfer_measurable 1 1).comp
      (measurable_fst.fst.prodMk measurable_snd))).prodMk measurable_fst.snd.snd)

/-- The hard change is at most the actual momentum transfer. The
spectators cancel exactly in the full free-energy difference. -/
theorem movingDistinguished_end_energy_transfer {h : ℝ} (hh : 0 ≤ h)
    (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e) :
    |movingDistinguishedEndEnergy h p.1 -
      movingDistinguishedEndEnergy h (movingDistinguishedIncoming p)| ≤
      h * (‖movingDistinguishedPhysicalTransfer 1 1 (p.1.1,p.2)‖ +
        |movingDistinguishedSoftRadius p.1.1 - movingDistinguishedSoftRadius p.2|) := by
  let q := movingDistinguishedPhysicalTransfer 1 1 (p.1.1,p.2)
  let k := p.1.2.1
  have hHard : |‖k‖ - ‖k+q‖| ≤ ‖q‖ := by
    calc
      _ ≤ ‖k - (k+q)‖ := abs_norm_sub_norm_le _ _
      _ = ‖q‖ := by rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  unfold movingDistinguishedEndEnergy
  change |h * (‖k‖ + movingDistinguishedSoftRadius p.1.1 + ∑ j, ‖p.1.2.2.1 j‖) -
    h * (‖k+q‖ + movingDistinguishedSoftRadius p.2 + ∑ j, ‖p.1.2.2.1 j‖)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  rw [show ‖k‖ + movingDistinguishedSoftRadius p.1.1 + ∑ j, ‖p.1.2.2.1 j‖ -
    (‖k+q‖ + movingDistinguishedSoftRadius p.2 + ∑ j, ‖p.1.2.2.1 j‖) =
    (‖k‖ - ‖k+q‖) + (movingDistinguishedSoftRadius p.1.1 -
      movingDistinguishedSoftRadius p.2) by ring]
  exact (abs_add_le _ _).trans (add_le_add hHard le_rfl)

/-- An active annulus controls the free-energy transfer in both graph
directions, independently of the hard norm and spectator occupation. -/
theorem movingDistinguished_end_energy_annular {h : ℝ} (hh : 0 ≤ h)
    (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e)
    {A B : ℝ}
    (ha : movingDistinguishedSoftRadius p.1.1 ≤ A)
    (hb : movingDistinguishedSoftRadius p.2 ≤ B) :
    |movingDistinguishedEndEnergy h p.1 -
      movingDistinguishedEndEnergy h (movingDistinguishedIncoming p)| ≤ 2 * h * (A+B) := by
  have h₁ : 0 ≤ movingDistinguishedSoftRadius p.1.1 := by
    unfold movingDistinguishedSoftRadius
    positivity
  have h₂ : 0 ≤ movingDistinguishedSoftRadius p.2 := by
    unfold movingDistinguishedSoftRadius
    positivity
  have hQ : ‖movingDistinguishedPhysicalTransfer 1 1 (p.1.1,p.2)‖ ≤
      movingDistinguishedSoftRadius p.1.1 + movingDistinguishedSoftRadius p.2 := by
    simp only [movingDistinguishedPhysicalTransfer,div_one,one_smul,movingDistinguishedSoftRadius]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  have hAbs : |movingDistinguishedSoftRadius p.1.1 - movingDistinguishedSoftRadius p.2| ≤
      movingDistinguishedSoftRadius p.1.1 + movingDistinguishedSoftRadius p.2 := by
    rw [abs_le]
    constructor <;> linarith
  refine (movingDistinguished_end_energy_transfer hh p).trans ?_
  calc
    _ ≤ h * ((movingDistinguishedSoftRadius p.1.1 + movingDistinguishedSoftRadius p.2) +
        (movingDistinguishedSoftRadius p.1.1 + movingDistinguishedSoftRadius p.2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hQ hAbs) hh
    _ ≤ h * ((A+B)+(A+B)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) (add_le_add ha hb)) hh
    _ = _ := by ring

/-- A transfer bound gives the explicit shifted-energy price in each
direction. The same estimate holds for the adjoint row. -/
theorem movingDistinguished_end_energy_ratio {x y c t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (hc : |x-y| ≤ c) (m : ℕ) :
    ((t+x)/(t+y))^m ≤ (1+c/t)^m ∧ ((t+y)/(t+x))^m ≤ (1+c/t)^m := by
  have hc₀ : 0 ≤ c := (abs_nonneg _).trans hc
  have hx' : 0 < t+x := by linarith
  have hy' : 0 < t+y := by linarith
  have hxy := abs_le.mp hc
  have hxt : c*t ≤ c*(t+x) := mul_le_mul_of_nonneg_left (by linarith) hc₀
  have hyt : c*t ≤ c*(t+y) := mul_le_mul_of_nonneg_left (by linarith) hc₀
  constructor
  · refine pow_le_pow_left₀ (div_nonneg hx'.le hy'.le) ?_ m
    apply (div_le_iff₀ hy').mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hxy.2 ht.le]
  · refine pow_le_pow_left₀ (div_nonneg hy'.le hx'.le) ?_ m
    apply (div_le_iff₀ hx').mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hxy.1 ht.le]

private theorem movingDistinguished_join_energy (h : ℝ)
    (p : MovingDistinguishedActive d × (Space3 × Modes n)) :
    (freeTotal h (joinEquiv 1 (d+n) (movingDistinguishedJoin d n p)).1).1 =
      movingDistinguishedEndEnergy h p := by
  have hJoin : movingDistinguishedJoin d n p = ((fun _ => p.2.1,p.1.1),join p.1.2 p.2.2) := by
    change ((fun _ => p.2.1,p.1.1),joinEquiv d n (p.1.2,p.2.2)) = _
    rw [joinEquiv_apply]
  rw [hJoin,freeTotal_time,joinEquiv_apply,Fin.sum_univ_add]
  simp only [Removal.join,Fin.append_left,Fin.append_right,Fin.sum_univ_one]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,← Finset.mul_sum,
    movingDistinguishedEndEnergy,movingDistinguishedSoftRadius]
  ring

variable {H : Hilbert}

/-- Bounded functions of the actual free energy act on the removed wave
by the total energy of all of its coordinates. -/
theorem movingDistinguished_end_energy_bounded (S : Sectors H) (h : ℝ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (w s : Space3 → ℝ) (v : H.E) :
    ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      movingDistinguishedDividedWave w s
        (S.wave (1+(d+n)) ((S.fock h).energy.bounded f v)) p =
      f (movingDistinguishedEndEnergy h p) *
        movingDistinguishedDividedWave w s (S.wave (1+(d+n)) v) p := by
  let P := (movingDistinguishedJoin d n).trans (joinEquiv 1 (d+n))
  have hJ : MeasurePreserving (joinEquiv 1 (d+n)) ((dm 1).prod (dm (d+n))) (dm (1+(d+n))) := by
    simpa only [funext (joinEquiv_apply (d := 1) (n := d+n)),Function.uncurry_def] using
      join_preserving 1 (d+n)
  have hP := (hJ.comp (movingDistinguishedJoin_preserving d n)).quasiMeasurePreserving
  have hWave' : ∀ᵐ p : Modes (1+(d+n)) ∂dm (1+(d+n)),
      S.wave (1+(d+n)) ((S.fock h).energy.bounded f v) p.1 =
      f (freeTotal h p.1).1 • S.wave (1+(d+n)) v p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Sectors.energy_bounded_wave S (h := h) hf (1+(d+n)) v)
  have hWave : ∀ᵐ p : Modes (1+(d+n)) ∂dm (1+(d+n)),
      S.wave (1+(d+n)) ((S.fock h).energy.bounded f v) p.1 p.2 =
      f (freeTotal h p.1).1 • S.wave (1+(d+n)) v p.1 p.2 :=
    hWave'.mono fun p hp => congrFun hp p.2
  filter_upwards [hP.ae hWave] with p hp
  change S.wave (1+(d+n)) ((S.fock h).energy.bounded f v) (P p).1 (P p).2 =
    f (freeTotal h (P p).1).1 • S.wave (1+(d+n)) v (P p).1 (P p).2 at hp
  rw [show (freeTotal h (P p).1).1 = movingDistinguishedEndEnergy h p from
    movingDistinguished_join_energy h p] at hp
  simp only [P,MeasurableEquiv.trans_apply,smul_eq_mul] at hp
  simp only [movingDistinguishedDividedWave,movingDistinguishedSoftWave,
    movingDistinguishedCoordinates,movingDistinguishedWave,raw,← joinEquiv_apply,hp]
  ring

private theorem movingDistinguished_energy_commutes (S : Sectors H) (h : ℝ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) {w : Space3 → ℝ} (hw : Measurable w)
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) (v : H.E) :
    let E := (S.fock h).energy
    let A := (sharpAdditiveObservable w hw).spectral S
    A.bounded g (E.bounded f v) = E.bounded f (A.bounded g v) := by
  intro E A
  apply S.ext
  intro j
  filter_upwards [(sharpAdditiveObservable w hw).spectral_bounded S hg j (E.bounded f v),
    (sharpAdditiveObservable w hw).spectral_bounded S hg j v,
    Sectors.energy_bounded_wave S (h := h) hf j (A.bounded g v),Sectors.energy_bounded_wave S (h := h) hf j v] with k h₁ h₂ h₃ h₄
  dsimp only [E,A] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁,h₃,h₂,h₄,smul_smul,smul_smul,mul_comm]

private theorem MovingDistinguishedGuard.prepare_commutes (G : MovingDistinguishedGuard)
    (S : Sectors H) (h : ℝ) {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : H.E) :
    G.prepare S ((S.fock h).energy.bounded f v) =
      (S.fock h).energy.bounded f (G.prepare S v) := by
  simp only [MovingDistinguishedGuard.prepare,MovingDistinguishedGuard.softOp,
    ContinuousLinearMap.comp_apply]
  rw [movingDistinguished_energy_commutes S h hf G.softMeas G.softProfile_borel,
    movingDistinguished_energy_commutes S h hf G.hardMeas
      ⟨G.hardProfile_meas,G.hardNorm,G.hardProfile_bound⟩]

end QG.Scalar.Fields
