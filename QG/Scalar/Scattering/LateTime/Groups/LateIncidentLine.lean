import QG.Scalar.Scattering.LateTime.Groups.LateRadialLine

/-! Restrict a separated Cartesian wave to an arbitrary active list.
The fixed spectator coordinates make no contribution to its derivative.
The lower leg and mass bounds are in physical momenta. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private LateRadialLine.derivative_bound from QG.Scalar.Scattering.LateTime.Groups.LateRadialLine

variable {c : Constants} {ϑ : Cutoff} {m n : ℕ} {E μ D : ℝ}

private def lateActiveInsert (c : Constants) (r n : ℕ) : Shell r →L[ℝ] Shell (r+n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Fin.append (c.hbar⁻¹ • p) (0 : Shell n)
      map_add' := by
        intro u v
        funext a
        refine Fin.addCases (fun i => ?_) (fun j => ?_) a
        · simp [smul_add]
        · simp
      map_smul' := by
        intro b u
        funext a
        refine Fin.addCases (fun i => ?_) (fun j => ?_) a
        · simp [smul_comm c.hbar⁻¹ b]
        · simp }

private theorem late_append_active (c : Constants) {r : ℕ} (k : Shell n) (p : Shell r) :
    Fin.append (c.hbar⁻¹ • p) k =
      lateActiveInsert c r n p + Fin.append (0 : Shell r) k := by
  change _ = Fin.append (c.hbar⁻¹ • p) (0 : Shell n) + _
  funext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;> simp

private theorem late_append_floor {U : Sector (2+m+n)}
    (h : LateWaveJet c U E μ D) (hμ : μ ∈ Ioc (0 : ℝ) 1)
    {k : Shell n} {p : Shell (2+m)} (hn : U (Fin.append (c.hbar⁻¹ • p) k) ≠ 0) :
    let δ := min 1 c.hbar / 4 * μ^2
    ‖k‖ ≤ 1 ∧ (total p).1 ≤ E ∧ δ ≤ invariantMass (total p) ∧ ∀ i, δ ≤ ‖p i‖ := by
  intro δ
  obtain ⟨hnorm,hE,_⟩ := h.support _ hn
  have h₀ := hμ.1
  have hδ : δ ≤ c.hbar * (μ^2/4) := by
    rw [show δ = min 1 c.hbar * (μ^2/4) by unfold δ; ring]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  refine ⟨?_,(total_le_freeTotal_append p k).trans hE,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simpa only [Fin.append_right] using
      (norm_le_pi_norm (Fin.append (c.hbar⁻¹ • p) k) (i.natAdd (2+m))).trans hnorm
  · have hactive := h.active hn
    have hm : μ^2/4 ≤ μ := by nlinarith [hμ.2]
    refine hδ.trans ((mul_le_mul_of_nonneg_left (hm.trans hactive) c.quantum.le).trans_eq ?_)
    rw [total_smul _ (inv_nonneg.mpr c.quantum.le),
      invariantMass_smul _ (inv_nonneg.mpr c.quantum.le),mul_inv_cancel_left₀ c.quantum.ne']
  · intro i
    refine hδ.trans ((mul_le_mul_of_nonneg_left
      (h.leg h₀.le (by omega) hn (i.castAdd n)) c.quantum.le).trans_eq ?_)
    rw [Fin.append_left,Pi.smul_apply,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr c.quantum.le),mul_inv_cancel_left₀ c.quantum.ne']

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
theorem late_incident_line (c : Constants) (m n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ {ϑ : Cutoff} {v : Space3} {q : Shell (2+m)},
    total q = (1,0) →
    let p : ℝ → Shell (2+m) := fun y => shellAt q (massAt ϑ y) (momentumAt ϑ v y)
    ContDiff ℝ 1 p → (∀ y, (momentumAt ϑ v y).1 ≤ 1 → ‖deriv p y‖ ≤ C) →
    ∀ {U : Sector (2+m+n)} {E μ D : ℝ}, E ≤ 1 → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
    LateWaveJet c U E μ D → ∀ (k : Shell n) (i : Spins (2+m+n)),
    LateRadialLine ϑ k v q (min 1 c.hbar / 4 * μ^2) (K*D)
      (fun y => U (Fin.append (c.hbar⁻¹ • p y) k) i) := by
  let L := lateActiveInsert c (2+m) n
  let K := 1 + ‖L‖*C
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,zero_le_one.trans hK,?_⟩
  intro ϑ v q hq p hp hd U E μ D hE hμ hD hu k i
  let z := fun y => Fin.append (c.hbar⁻¹ • p y) k
  have he : z = fun y => L (p y) + Fin.append (0 : Shell (2+m)) k :=
    funext fun _ => late_append_active c k _
  have hz : ContDiff ℝ 1 z := by
    rw [he]
    exact (L.contDiff.comp hp).add contDiff_const
  let f := fun y => U (z y) i
  have hs : ContDiff ℝ 1 f := (hu.smooth i).comp hz
  have hbox (y) (hy : f y ≠ 0) := late_append_floor hu hμ
    (k := k) (p := p y) (fun h => hy (congrFun h i))
  refine ⟨hs,fun y hy => ?_,fun y => ⟨(hu.size _ _).trans
    (le_mul_of_one_le_left hD hK),?_⟩⟩
  · obtain ⟨hk,he',hm,hl⟩ := hbox y hy
    rw [show total (p y) = momentumAt ϑ v y from total_shellAt_momentumAt ϑ q hq v y,
      invariantMass_momentumAt] at hm
    rw [show total (p y) = momentumAt ϑ v y from total_shellAt_momentumAt ϑ q hq v y] at he'
    exact ⟨hk,he'.trans hE,hm,hl⟩
  refine LateRadialLine.derivative_bound hs (mul_nonneg (zero_le_one.trans hK) hD) ?_ y
  intro y hy
  have hP : (momentumAt ϑ v y).1 ≤ 1 := by
    rw [← total_shellAt_momentumAt ϑ q hq v y]
    exact (hbox y hy).2.1.trans hE
  have hz' : HasDerivAt z (L (deriv p y)) y := by
    rw [he]
    exact (L.hasFDerivAt.comp_hasDerivAt y
      ((hp.differentiable (by norm_num) y).hasDerivAt)).add_const _
  have hf := (((hu.smooth i).differentiable (by norm_num) (z y)).hasFDerivAt.comp_hasDerivAt y hz')
  change ‖deriv ((fun k => U k i) ∘ z) y‖ ≤ _
  rw [hf.deriv]
  refine ((fderiv ℝ (fun x => U x i) (z y)).le_opNorm _).trans ?_
  have hb := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hd y hP) (norm_nonneg _))
  exact (mul_le_mul (hu.jet _ i) hb (norm_nonneg _) hD).trans
    (by unfold K; linarith only [hD])

end QG.Scalar.Scattering
