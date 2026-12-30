import QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma
import QG.Scalar.Fields.Transfers.MovingOrderedWaitShell
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionInstall
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentCollisionCount
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentDistinguishedCount
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitIdentification

/-! The same lower occupation restriction holds at both ends of all three
terms of the installed upper trial. The extra hard cutoff is independent. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open private omega_eq_scale_legEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-- Planck units are those of `CellRegion.weightedEnergy`. -/
theorem trialOccupation_of_U (c : Constants) (F : Profiles) {j n : ℕ} (hj : 3 ≤ j)
    {a r : ℝ} (hr : 0 < r) (k : Shell n) (hU : a/8 ≤ U c F j r k) :
    a*r^2/(8*(j : ℝ)) ≤ (n : ℝ) := by
  let l (i : Fin n) := F.lambda j (omega c r (k i))
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hleg (i : Fin n) : legEnergy c (k i) * l i ^ 2 ≤ (j : ℝ)/r := by
    by_cases hzero : l i = 0
    · simp [hzero, div_nonneg hj'.le hr.le]
    · have hmem : omega c r (k i) ∈ tsupport (F.lambda j) :=
        subset_closure (show omega c r (k i) ∈ Function.support (F.lambda j) from hzero)
      have hu := (F.lambdaSupport j hj hmem).2
      rw [omega_eq_scale_legEnergy] at hu
      have hLambda := F.lambdaRange j (omega c r (k i))
      have hp : l i ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hLambda.1 hLambda.2 2
      exact (mul_le_of_le_one_right (legEnergy_nonneg c _) hp).trans
        ((le_div_iff₀ hr).2 (by simpa only [mul_comm] using hu.le))
  have hsum : a/8*r ≤ (n : ℝ)*((j : ℝ)/r) :=
    ((le_div_iff₀ hr).mp hU).trans (by
      simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hleg i)))
  have hn := (le_div_iff₀ hr).mp (show (a/8*r) ≤ (n : ℝ)*(j : ℝ)/r by
    simpa only [mul_div_assoc] using hsum)
  exact (div_le_iff₀ (by positivity : 0 < 8*(j : ℝ))).2 (by nlinarith only [hn])

/-- The exact dyad used by both the strong and the hard collision guard. -/
def trialOccupationFloor (W : Windows) (a : ℝ) (i : ℕ) : ℝ :=
  a*(scale i)^2/(8*(W.stage (scale i) : ℝ))

theorem trialOccupation_of_dyadRegion (c : Constants) (W : Windows) (F : Profiles)
    (hstage : ∀ r > (0 : ℝ), 3 ≤ W.stage r) {a start : ℝ} {i n : ℕ} {k : Shell n}
    (hk : dyadRegion c W F a start i k) : trialOccupationFloor W a i ≤ (n : ℝ) := by
  have hr : 0 < scale i := by unfold scale; positivity
  exact trialOccupation_of_U c F (hstage _ hr) hr k hk.2.2.2.2.1

/-- The defining `Windows.slow` estimate gives a linear stage bound along
the actual dyads. No bound on the initial finite prefix is required. -/
theorem trialOccupation_stage_dyad_bound (W : Windows) :
    ∀ᶠ i : ℕ in atTop, (W.stage (scale i) : ℝ) ≤ (i : ℝ)+2 := by
  have hs : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hs.eventually W.slow] with i hi
  have hr : 1 ≤ scale i := one_le_pow₀ (by norm_num)
  have hScale : 1+scale i ≤ scale (i+1) := by
    rw [show scale (i+1) = scale i * 2 by exact pow_succ _ _]
    linarith
  have hLog := Real.log_le_log (by positivity : 0 < 1+scale i) hScale
  have hLog₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLog' : Real.log (scale (i+1)) ≤ (i : ℝ)+1 := by
    unfold scale
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    exact mul_le_of_le_one_right (by positivity) hLog₂
  linarith only [hi,hLog,hLog']

/-- A row of size `O(r)` pays an absolutely summable occupation defect
when its shift price grows at most as `q^i` for a fixed `q < 2`. -/
theorem trialOccupation_summable_count_envelope (W : Windows) {a q C : ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hq₂ : q < 2)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r) (δ : ℕ → ℝ)
    (hδ : ∀ᶠ i : ℕ in atTop, |δ i| ≤ C*q^i) :
    Summable (fun i => scale i * |δ i| / (1+trialOccupationFloor W a i)) := by
  let g (i : ℕ) : ℝ := (8*C/a)*(((i : ℝ)+2)*(q/2)^i)
  have hNorm : ‖q/2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have hg : Summable g := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hNorm
    have h₀ := summable_pow_mul_geometric_of_norm_lt_one 0 hNorm
    have hsum := (h₁.add (h₀.mul_left (2 : ℝ))).mul_left (8*C/a)
    simpa only [g,add_mul,pow_one,pow_zero,one_mul,mul_assoc] using hsum
  apply hg.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [trialOccupation_stage_dyad_bound W,hδ] with i hi hd
  have hr : 0 < scale i := by unfold scale; positivity
  have hs : 0 < (W.stage (scale i) : ℝ) := by
    exact_mod_cast (show 0 < W.stage (scale i) by have := hStage _ hr; omega)
  have hb : 0 < trialOccupationFloor W a i := by unfold trialOccupationFloor; positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ scale i * |δ i| / trialOccupationFloor W a i :=
      div_le_div_of_nonneg_left (by positivity) hb (by linarith)
    _ = (8/a) * ((W.stage (scale i) : ℝ)*|δ i| / scale i) := by
      unfold trialOccupationFloor
      field_simp
    _ ≤ (8/a) * (((i : ℝ)+2)*(C*q^i) / scale i) := by gcongr
    _ = g i := by
      unfold g scale
      rw [div_pow]
      ring

private theorem lower_sandwich {H : Hilbert} {P R : Op H}
    (hP : IsSelfAdjoint P) (hR : IsSelfAdjoint R) (h : P * R = R) : R * P = R := by
  simpa only [star_mul,hP.star_eq,hR.star_eq] using congrArg star h

theorem movingOrderedWait_strongGuard_occupation_support {c : Constants} {M : UpperMesh}
    (S : Sectors H) (d : Design c M) (F : Profiles) (a start : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta)
    (hstage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r) :
    let R := movingOrderedWait_strongGuard S d F a start i zeta hzeta
    let P := (S.fock c.hbar).number.P (Ici (trialOccupationFloor d.windows a i))
    P*R = R ∧ R*P = R := by
  intro R P
  let J := Ici (trialOccupationFloor d.windows a i)
  have hLeft : P*R = R := by
    ext v : 1
    change P (R v) = R v
    apply S.ext
    intro n
    filter_upwards [(S.fock c.hbar).count J measurableSet_Ici n (R v),
      movingOrderedWait_strongGuard_wave S d F a start i zeta hzeta n v] with k hN hR
    change S.wave n (P (R v)) k = (if (n : ℝ) ∈ J then S.wave n (R v) k else 0) at hN
    change S.wave n (R v) k = _ at hR
    rw [hN]
    by_cases hk : dyadRegion c d.windows F a start i k
    · exact ite_eq_left (show (n : ℝ) ∈ J from trialOccupation_of_dyadRegion c d.windows F hstage hk)
    · simp [hR, movingOrderedWait_strongWeight, hk]
  exact ⟨hLeft,lower_sandwich ((S.fock c.hbar).number.symm J measurableSet_Ici)
    (movingOrderedWait_strongGuard_selfAdjoint S d F a start i zeta hzeta) hLeft⟩

theorem movingOrderedWait_collisionProjection_occupation_support {c : Constants} {M : UpperMesh}
    (x : Realized c) (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)
    (hstage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r) :
    let R := movingOrderedWait_collisionProjection x d F a start i
    let P := x.F.number.P (Ici (trialOccupationFloor d.windows a i))
    P*R = R ∧ R*P = R := by
  intro R P
  let J := Ici (trialOccupationFloor d.windows a i)
  have hLeft : P*R = R := by
    ext v : 1
    change P (R v) = R v
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.count J measurableSet_Ici n (R v),
      movingOrderedWait_collisionProjection_wave x d F a start i n v] with k hN hR
    change x.F.wave n (R v) k = _ at hR
    rw [hN]
    by_cases hk : k ∈ movingOrderedWait_collisionRegion d F a start i n
    · exact ite_eq_left (show (n : ℝ) ∈ J from trialOccupation_of_dyadRegion c d.windows F hstage hk.1)
    · simp [hR, hk]
  exact ⟨hLeft, lower_sandwich (x.F.number.symm J measurableSet_Ici)
    (movingOrderedWait_collisionProjection_projection x d F a start i).2 hLeft⟩

/-- The occupation cutoff acts at the literal exterior factors. No
commutation through the shifted rows or the intervening mass factors is needed. -/
theorem MovingOrderedWaitShell.interaction_occupation_support (A : MovingOrderedWaitShell H)
    (r : ℝ) (P : Op H) (hU : P*A.strongGuard = A.strongGuard ∧ A.strongGuard*P = A.strongGuard)
    (hC : P*A.hardProjection = A.hardProjection ∧ A.hardProjection*P = A.hardProjection) :
    P*A.interaction r = A.interaction r ∧ A.interaction r*P = A.interaction r := by
  constructor
  · simp only [interaction,mul_add,← mul_assoc,hU.1,hC.1]
  · simp only [interaction,add_mul,mul_assoc,hU.2,hC.2]

variable {c : Constants} {M : UpperMesh} (x : Realized c) (d : Design c M)
    (F : Profiles) (a start : ℝ) (i : ℕ) {V : Set Space3} (hV : MeasurableSet V)
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale i))
    {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
    (rows : ι → MixedCollisionRow (d.windows.stage (scale i))) (χ : ℝ → ℝ)

/-- Both literal exterior guards of the physically installed shell use
the same lower bound on the original Fock count. -/
theorem movingOrderedWait_installed_occupation_support (A : MovingOrderedWaitShell x.H)
    (ζ : ℝ → ℝ) (hζ : Measurable ζ)
    (hstage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hGuard : A.strongGuard = movingOrderedWait_strongGuard (fockCoordinates x.F) d F a start i ζ hζ) :
    let T := (movingOrderedWait_installPhysicalCollision x d F a start i hV hSoft hL ha s rows χ A).interaction (scale i)
    let P := x.F.number.P (Ici (trialOccupationFloor d.windows a i))
    P*T = T ∧ T*P = T := by
  have hG := movingOrderedWait_strongGuard_occupation_support (fockCoordinates x.F)
    d F a start i ζ hζ hstage
  dsimp only at hG
  rw [movingDistinguished_original_numberCut x.F measurableSet_Ici, ← hGuard] at hG
  exact MovingOrderedWaitShell.interaction_occupation_support _ _ _ hG
    (movingOrderedWait_collisionProjection_occupation_support x d F a start i hstage)

/-- The installed collision pays the maximum changed count difference of
its rows. The guarded ordinary width is supplied independently. -/
theorem movingOrderedWait_installed_count_transfer (A : MovingOrderedWaitShell x.H)
    (hχ : Measurable χ) {C w : ℝ} (hχC : ∀ e, |χ e| ≤ C)
    (hWidth : ∀ j ∈ s, |((rows j).m : ℝ)-(rows j).n| ≤ w)
    (hA : TrialTransferUp x.F.number
      ((A.strongGuard * A.massGate) * A.ordinary (scale i) * (A.massGate * A.strongGuard)) w) :
    TrialTransferUp x.F.number
      ((movingOrderedWait_installPhysicalCollision x d F a start i hV hSoft hL ha s rows χ A).interaction (scale i)) w := by
  rw [movingOrderedWait_installPhysicalCollision_interaction]
  exact hA.add (rareReturn_incident_collision_paired_count_transfer hV x d F a start i
    hSoft hL ha s rows hχ hχC hWidth)

section LowCap

open QG.Spectral
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight

/-- Exact free wait on the joint cap. A shell is absent if either its
lower trial energy edge or its lower occupation edge excludes the cap. -/
theorem movingOrderedWait_free_on_energy_count_cap {H : Hilbert} (S : Sectors H)
    {h a ξ : ℝ} {T : ℕ → Op H} {X : Spectrum H}
    (D : TrialShellBounds (S.fock h).energy T a ξ) (hX : X.operator = D.operator)
    (floor : ℕ → ℝ) (hCount : ∀ j, T j * (S.fock h).number.P (Ici (floor j)) = T j)
    (e b : ℝ) (hOff : ∀ j, e ≤ a*(2 : ℝ)^j/2 ∨ b ≤ floor j) :
    ∀ t v, let P := (S.fock h).number.P (Iio b) * (S.fock h).energy.P (Iio e)
      (movingOrderedFreeGroup X).U t (P v) = (movingOrderedFreeGroup (S.fock h).energy).U t (P v) := by
  let E := (S.fock h).energy
  let N := (S.fock h).number
  let Q := N.P (Iio b)
  let R := E.P (Iio e)
  let P := Q*R
  have hDiag (f : ℝ → ℂ) (hf : IsBoundedBorel f) : Commute Q (E.bounded f) := by
    ext v : 1
    apply S.ext
    intro n
    filter_upwards [(S.fock h).count (Iio b) measurableSet_Iio n (E.bounded f v),
      (S.fock h).count (Iio b) measurableSet_Iio n v,
      Sectors.energy_bounded_wave S (h := h) hf n (Q v),
      Sectors.energy_bounded_wave S (h := h) hf n v] with k h₁ h₂ h₃ h₄
    change S.wave n (Q (E.bounded f v)) k = S.wave n (E.bounded f (Q v)) k
    change S.wave n (Q (E.bounded f v)) k =
      (if (n : ℝ) ∈ Iio b then S.wave n (E.bounded f v) k else 0) at h₁
    change S.wave n (Q v) k = (if (n : ℝ) ∈ Iio b then S.wave n v k else 0) at h₂
    change S.wave n (E.bounded f (Q v)) k = _ at h₃
    change S.wave n (E.bounded f v) k = _ at h₄
    rw [h₁,h₃,h₂,h₄]
    split_ifs <;> simp
  have hQR : Commute Q R := by
    rw [show R = E.bounded (ind (Iio e)) from (boundedInd E measurableSet_Iio).symm]
    exact hDiag _ (indBB measurableSet_Iio)
  have hGraph (u w : H.E) (hu : Graph E.operator u w) : Graph E.operator (P u) (P w) := by
    have hR : Graph E.operator (R u) (R w) := by
      change Graph (E.mult freq) (R u) (R w)
      simpa only [R, boundedInd E measurableSet_Iio] using
        (boundedPreserves freqMeas (indBB (measurableSet_Iio (a := e))) hu)
    apply (S.energy_graph freqMeas _ _).mpr
    intro n
    filter_upwards [(S.energy_graph freqMeas _ _).mp hR n,
      (S.fock h).count (Iio b) measurableSet_Iio n (R u),
      (S.fock h).count (Iio b) measurableSet_Iio n (R w)] with k h₁ h₂ h₃
    change S.wave n (Q (R w)) k = freq (freeTotal h k).1 • S.wave n (Q (R u)) k
    change S.wave n (Q (R u)) k = (if (n : ℝ) ∈ Iio b then S.wave n (R u) k else 0) at h₂
    change S.wave n (Q (R w)) k = (if (n : ℝ) ∈ Iio b then S.wave n (R w) k else 0) at h₃
    rw [h₃,h₂]
    split_ifs
    · exact h₁
    · rw [smul_zero]
  have hShell (j : ℕ) : T j * P = 0 := by
    have hEmpty (A : Spectrum H) : A.P (∅ : Set ℝ) = 0 := by
      ext u : 1
      exact (lawZero _ MeasurableSet.empty u).mp measure_empty
    rcases hOff j with he | hb
    · have hD : Disjoint (trialShell a j) (Iio e) := by
        apply Set.disjoint_left.mpr
        intro u hu h₂
        exact (not_lt_of_ge (he.trans hu.1)) h₂
      have hZero : T j * R = 0 := by
        have hI : MeasurableSet (trialShell a j) := measurableSet_Icc
        calc
          T j * R = (T j * E.P (trialShell a j)) * R := by rw [(D.support j).2]
          _ = 0 := by
            rw [mul_assoc, show R = E.P (Iio e) from rfl,
              ← E.inter _ _ hI measurableSet_Iio,hD.inter_eq,hEmpty,mul_zero]
      rw [show P = R*Q from hQR.eq,← mul_assoc,hZero,zero_mul]
    · have hD : Disjoint (Ici (floor j)) (Iio b) := by
        apply Set.disjoint_left.mpr
        intro u hu h₂
        exact (not_lt_of_ge (hb.trans hu)) h₂
      have hZero : T j * Q = 0 := by
        calc
          T j * Q = (T j * N.P (Ici (floor j))) * Q := by rw [hCount j]
          _ = 0 := by
            rw [mul_assoc, show Q = N.P (Iio b) from rfl,
              ← N.inter _ _ measurableSet_Ici measurableSet_Iio,hD.inter_eq,hEmpty,mul_zero]
      rw [show P = Q*R from rfl,← mul_assoc,hZero,zero_mul]
  have hIntertwine (u w : H.E) (hu : Graph E.operator u w) : Graph X.operator (P u) (P w) := by
    have hPu := hGraph u w hu
    rw [hX]
    refine ⟨hPu.choose,?_⟩
    change E.operator ⟨P u,hPu.choose⟩ + ∑' j, T j (P u) = P w
    rw [hPu.choose_spec]
    simp only [show ∀ j, T j (P u) = 0 from fun j => DFunLike.congr_fun (hShell j) u,
      tsum_zero,add_zero]
  intro t v
  have hEq := stone_group_intertwines (movingOrderedFreeGroup_stone E)
    (movingOrderedFreeGroup_stone X) P 1
    (fun u w hu => by simpa only [one_smul] using hIntertwine u w hu) t v
  change (movingOrderedFreeGroup X).U t (P v) = _
  rw [one_mul] at hEq
  rw [← hEq]
  have hR : Commute R (E.bounded (wave t)) := by
    rw [show R = E.bounded (ind (Iio e)) from (boundedInd E measurableSet_Iio).symm]
    ext u : 1
    change E.bounded (ind (Iio e)) (E.bounded (wave t) u) =
      E.bounded (wave t) (E.bounded (ind (Iio e)) u)
    rw [boundedMul E (indBB measurableSet_Iio) (waveBB t), mul_comm (ind (Iio e)),
      boundedMul E (waveBB t) (indBB measurableSet_Iio)]
  exact DFunLike.congr_fun ((hDiag _ (waveBB t)).mul_left hR).eq v

/-- The same exact identity holds in physical time under the original
generator registration. The registration is stated on the actual
placement, while the joint cap concerns the free and trial factors. -/
theorem rareReturn_incident_registered_wait_on_energy_count_cap {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a ξ : ℝ} {T : ℕ → Op x.H} {X : Spectrum x.H}
    (D : TrialShellBounds x.F.energy T a ξ) (hX : X.operator = D.operator)
    (hRead : ∀ u : x.F.energy.operator.domain,
      let U := x.J.trans x.energyMap
      Graph x.F.energy.operator (U u) (U (D.operator u)))
    (floor : ℕ → ℝ) (hCount : ∀ j, T j * x.F.number.P (Ici (floor j)) = T j)
    (e b : ℝ) (hOff : ∀ j, e ≤ a*(2 : ℝ)^j/2 ∨ b ≤ floor j) (t : ℝ) (v : x.H.E) :
    let P := x.F.number.P (Iio b) * x.F.energy.P (Iio e)
    let U := x.J.trans x.energyMap
    U.symm (x.F.free t (U (P v))) = x.F.free t (P v) := by
  intro P U
  have hWait := rareReturn_incident_registered_wait_of_graph D hX hRead t (P v)
  have hCap (F₀ : Fock x.H c.hbar) (hEq : F₀ = S.fock c.hbar)
      (D₀ : TrialShellBounds F₀.energy T a ξ) (hX₀ : X.operator = D₀.operator)
      (hCount₀ : ∀ j, T j * F₀.number.P (Ici (floor j)) = T j) :
      let P₀ := F₀.number.P (Iio b) * F₀.energy.P (Iio e)
      (movingOrderedFreeGroup X).U (-t/c.hbar) (P₀ v) =
        (movingOrderedFreeGroup F₀.energy).U (-t/c.hbar) (P₀ v) := by
    subst F₀
    exact movingOrderedWait_free_on_energy_count_cap S D₀ hX₀ floor hCount₀ e b hOff (-t/c.hbar) v
  have hFree : (movingOrderedFreeGroup X).U (-t/c.hbar) (P v) =
      (movingOrderedFreeGroup x.F.energy).U (-t/c.hbar) (P v) := hCap x.F hF D hX hCount
  rw [hWait,hFree, movingOrderedFreeGroup_physical c.quantum,
    show -(-t/c.hbar)*c.hbar = t by field_simp [c.quantum.ne']]

end LowCap

end QG.Scalar.Fields
