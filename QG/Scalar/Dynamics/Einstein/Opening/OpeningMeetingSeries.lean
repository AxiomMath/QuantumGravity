import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingSeries
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMovingGuard

/-! Agreement of the masked Newton series on meeting dyads at the moving count allowance. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem opening_colour_profiles_meeting {Nw : ℕ} {c : Constants}
    {w : SplittingWindows Nw c} {W : Windows} {Ec δ a : ℝ}
    {B : ℕ → ℕ → Op completedHilbert}
    (hB : NewtonColourProfiles w W Ec δ a B) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ {N : ℕ} {v : completedHilbert.E}, (N : ℝ) ≤ K * openingGuardLoad c W d →
        finiteCount (base c) N v → (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 10) v = v →
        (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
          ∀ i, frequency c (k i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        ∀ i, B j i v = B j' i v := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [opening_guard_shell c 0 W hK] with d hGuard
  intro j j' hj hj' N v hN hv hFix hSoft i
  have hMeet {n : ℕ} (k : Shell n) (hn : (n : ℝ) ≤ K * openingGuardLoad c W d)
      (hE : (freeTotal c.hbar k).1 ∈ QG.Scalar.Laboratory.newtonColourBand d 10)
      (hLegs : ∀ l, frequency c (k l) ≤ (Real.sqrt (8*d/c.mass))⁻¹) :
      (newtonColourGlobal c W Ec δ a (r j) (r (w.d+i)) (w.J i)).value n k =
        (newtonColourGlobal c W Ec δ a (r j') (r (w.d+i)) (w.J i)).value n k := by
    have hOn (l : ℕ) (hl : d/8 ≤ c.mass * r l ∧ c.mass * r l ≤ 8*d) :
        (∀ b, frequency c (k b) ≤ (Real.sqrt (r l))⁻¹) ∧
          (W.stage (r l) : ℝ)^(-2/3 : ℝ) ≤ outerSmallSquare c (r l) k := by
      have hFrequency : (Real.sqrt (8*d/c.mass))⁻¹ ≤ (Real.sqrt (r l))⁻¹ := by
        apply inv_anti₀ (Real.sqrt_pos.2 (radialDyad_pos l))
        exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).2 (by simpa only [mul_comm] using hl.2))
      exact ⟨fun b => (hLegs b).trans hFrequency, (hGuard l hl k hn hE hLegs).1.2.1.le⟩
    obtain ⟨hLeg, hSquare⟩ := hOn j hj
    obtain ⟨hLeg', hSquare'⟩ := hOn j' hj'
    simp only [newtonColourGlobal, newtonColourExclusion, hSquare, hSquare', and_true,
      newtonColourCharge, hLeg, hLeg', ite_true]
  apply completedSectors.ext
  intro n
  have hCount : ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
      (n : ℝ) ≤ K * openingGuardLoad c W d := by
    by_cases h : n ≤ N
    · exact ae_of_all _ fun _ _ => (Nat.cast_le.mpr h).trans hN
    · refine ((finiteCount_iff (x := base c) N v).mp hv n (lt_of_not_ge h)).mono fun k hz hnz => ?_
      change completedSectors.wave n v k = (0 : Spins n → ℂ) at hz
      exact (hnz hz).elim
  have hEnergy := energy_wave (base c)
    (show MeasurableSet (QG.Scalar.Laboratory.newtonColourBand d 10) from measurableSet_Icc) n v
  rw [hFix] at hEnergy
  filter_upwards [hB j i n v, hB j' i n v, hCount, hEnergy, hSoft n]
    with k hLeft hRight hCount hEnergy hSoft
  rw [hLeft, hRight]
  by_cases hk : completedSectors.wave n v k = 0
  · rw [hk, smul_zero, smul_zero]
  have hE : (freeTotal c.hbar k).1 ∈ QG.Scalar.Laboratory.newtonColourBand d 10 := by
    by_contra h
    exact hk (hEnergy.trans (ite_eq_right h))
  rw [hMeet k (hCount hk) hE (hSoft hk)]

private theorem opening_meeting_term {c : Constants} {N q j₀ : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ (b : Bool) {k : ℕ}, k % 2 = (if b then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
        (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) → (r j')^(2/3:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {n : ℕ} {v : completedHilbert.E}, finiteCount (base c) n v →
        (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 3) v = v → QG.Scalar.Laboratory.newtonLocalVacuum k v = v →
      ∀ D ≥ (0 : ℝ), ∀ i,
        let T := Z.window.datedShell completedSectors (U D) i
        let y := fun j => if newtonRawKeep Z.window.d b j i then B j i (T (B j i v)) else 0
        ((n:ℝ)+1 ≤ K * openingGuardLoad c W d → y j = y j') ∧
          finiteCount (base c) (n+1) (y j) ∧
          (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 4) (y j) = y j ∧
          QG.Scalar.Laboratory.newtonLocalVacuum k (y j) = y j := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), opening_colour_profiles_meeting profiles hK,
    newton_meeting_shell Z hU] with d hd meeting shell
  intro j j' hj hj' b k hk hCap hjBound hj'Bound n v hv hBand hVac D hD i T y
  let E : Spectrum completedHilbert := (base c).F.energy
  have maskVac (l : ℕ) {u : completedHilbert.E} (hu : QG.Scalar.Laboratory.newtonLocalVacuum k u = u) :
      QG.Scalar.Laboratory.newtonLocalVacuum k (B l i u) = B l i u := by
    apply (QG.Scalar.Laboratory.newton_ray_vacuum_iff k _).mpr
    intro m
    filter_upwards [profiles l i m u, (QG.Scalar.Laboratory.newton_ray_vacuum_iff k u).mp hu m]
      with p hMask hSoft hNonzero
    apply hSoft
    intro hz
    exact hNonzero (by rw [hMask, hz, smul_zero])
  have maskBand (l : ℕ) {u : completedHilbert.E} {a : ℝ}
      (hu : E.P (QG.Scalar.Laboratory.newtonColourBand d a) u = u) :
      E.P (QG.Scalar.Laboratory.newtonColourBand d a) (B l i u) = B l i u := by
    have hMeas : MeasurableSet (QG.Scalar.Laboratory.newtonColourBand d a) := measurableSet_Icc
    exact (DFunLike.congr_fun ((masks l i).energy hMeas).eq.symm u).trans (congrArg (B l i) hu)
  have soft {u : completedHilbert.E} (hu : QG.Scalar.Laboratory.newtonLocalVacuum k u = u) :
      ∀ m, ∀ᵐ p ∂volume, completedSectors.wave m u p ≠ 0 →
        ∀ a, frequency c (p a) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
    intro m
    filter_upwards [(QG.Scalar.Laboratory.newton_ray_vacuum_iff k u).mp hu m] with p hp hNonzero a
    exact (mul_le_mul_of_nonneg_left (hp hNonzero a) (Real.sqrt_nonneg _)).trans hCap
  have widen {u : completedHilbert.E} {a : ℝ} (ha : a ≤ 10)
      (hu : E.P (QG.Scalar.Laboratory.newtonColourBand d a) u = u) : E.P (QG.Scalar.Laboratory.newtonColourBand d 10) u = u :=
    (congrArg (E.P (QG.Scalar.Laboratory.newtonColourBand d 10)) hu.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (QG.Scalar.Laboratory.newton_colour_mono hd ha) u).trans hu)
  have transfer (l : ℕ) (hl : newtonRawKeep Z.window.d b l i) :
      finiteCount (base c) (n+1) (T (B l i v)) ∧
      E.P (QG.Scalar.Laboratory.newtonColourBand d 4) (T (B l i v)) = T (B l i v) ∧
      QG.Scalar.Laboratory.newtonLocalVacuum k (T (B l i v)) = T (B l i v) := by
    have hParity : Nat.sqrt (Z.window.d + i) % 2 = k % 2 := by
      rw [hk]
      cases b <;> exact hl.1
    exact shell D hD n i k hParity (B l i v) ((masks l i).count hv)
      (maskBand l hBand) (maskVac l hVac)
  refine ⟨?_, ?_⟩
  · intro hCount
    by_cases both : newtonRawKeep Z.window.d b j i ∧ newtonRawKeep Z.window.d b j' i
    · have hInput := meeting j j' hj hj' ((le_add_of_nonneg_right zero_le_one).trans hCount)
        hv (widen (by norm_num : (3 : ℝ) ≤ 10) hBand) (soft hVac) i
      obtain ⟨hu, hEnergy, hVacuum⟩ := transfer j both.1
      have hNext : ((n+1 : ℕ) : ℝ) ≤ K * openingGuardLoad c W d := by
        simpa only [Nat.cast_add, Nat.cast_one] using hCount
      have hOutput := meeting j j' hj hj' hNext hu
        (widen (by norm_num : (4 : ℝ) ≤ 10) hEnergy) (soft hVacuum) i
      simp only [y, ite_eq_left both.1, ite_eq_left both.2]
      rw [← hInput]
      exact hOutput
    · by_cases parity : Nat.sqrt (Z.window.d + i) % 2 = b.toNat
      · have hEarlier : (2 : ℝ) ^ (Z.window.d + i) < (2 : ℝ) ^ (k*k) := by
          by_contra! h
          exact both ⟨⟨parity, hjBound.trans h⟩, ⟨parity, hj'Bound.trans h⟩⟩
        let colour : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
        have hParity : Nat.sqrt (Z.window.d + i) % 2 = colour.val := by
          change Nat.sqrt (Z.window.d + i) % 2 = k % 2
          rw [hk]
          cases b <;> exact parity
        have hZero (l : ℕ) : T (B l i v) = 0 :=
          QG.Scalar.Laboratory.newton_ray_omitted Z colour k i rfl hParity hEarlier le_rfl D (U D i)
            (hU D hD i) (maskVac l hVac)
        simp only [y, hZero, map_zero, ite_self]
      · simp only [y, newtonRawKeep, parity, false_and, ite_false]
  · by_cases hKeep : newtonRawKeep Z.window.d b j i
    · obtain ⟨hu, hEnergy, hVacuum⟩ := transfer j hKeep
      simp only [y, ite_eq_left hKeep]
      exact ⟨(masks j i).count hu, maskBand j hEnergy, maskVac j hVacuum⟩
    · simp only [y, ite_eq_right hKeep]
      exact ⟨map_zero _, map_zero _, map_zero _⟩

/-- The masked operator preserves the count, energy band and local vacuum on
every meeting dyad. Its agreement across dyads uses the moving count allowance. -/
theorem opening_meeting_transfer {c : Constants} {N q j₀ : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B)
    {H : Bool → ℕ → ℕ → Op completedHilbert}
    (masked : ∀ b j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d b j)
      (fun m => H b m j)) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ (b : Bool) {k : ℕ}, k % 2 = (if b then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
        (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) → (r j')^(2/3:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {n : ℕ} {v : completedHilbert.E}, finiteCount (base c) n v →
        (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 3) v = v → QG.Scalar.Laboratory.newtonLocalVacuum k v = v →
      ∀ {m : ℕ}, n ≤ m →
        let y := H b m j v
        ((n:ℝ)+1 ≤ K * openingGuardLoad c W d → y = H b m j' v) ∧
          finiteCount (base c) (n+1) y ∧
          (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 4) y = y ∧ QG.Scalar.Laboratory.newtonLocalVacuum k y = y := by
  filter_upwards [opening_meeting_term Z hU masks profiles hK] with d compare
  intro j j' hj hj' b k hk hCap hs hs' n v hv hBand hVac m hnm y
  let cut : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
  have hCut : cut v = v := finiteCount_mono hnm hv
  let P (l : ℕ) : Op completedHilbert := (base c).F.energy.P (Iic (l : ℝ))
  let value (u l : ℕ) := (P l * H b m u * P l) v
  let term (u l i : ℕ) :=
    if newtonRawKeep Z.window.d b u i then
      B u i (Z.window.datedShell completedSectors (U l) i (B u i v))
    else 0
  have sum (u l : ℕ) : HasSum (term u l) (value u l) := by
    have h := (masked b u).window l (Nat.cast_nonneg _) m
    unfold NewtonColourWindowSum at h
    have applied := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum h
    refine applied.congr_fun fun i => ?_
    change term u l i = (if newtonRawKeep Z.window.d b u i then
      B u i * Z.window.datedShell completedSectors (U l) i * B u i * cut else 0) v
    by_cases hi : newtonRawKeep Z.window.d b u i
    · simp only [term, ite_eq_left hi, mul_apply_eq_comp, hCut]
    · simp only [term, ite_eq_right hi, zero_apply]
  have step (l i : ℕ) := compare j j' hj hj' b hk hCap hs hs' hv hBand hVac
    l (Nat.cast_nonneg _) i
  have lim (u : ℕ) : Tendsto (value u) atTop (𝓝 (H b m u v)) := (masked b u).strong m v
  have fixed (Q : Op completedHilbert) (hQ : ∀ l i, Q (term j l i) = term j l i) :
      Q y = y := by
    apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp (lim j))
    refine (lim j).congr fun l => ?_
    exact (sum j l).unique ((Q.hasSum (sum j l)).congr_fun fun i => (hQ l i).symm)
  refine ⟨?_, fixed _ (fun l i => (step l i).2.1),
    fixed _ (fun l i => (step l i).2.2.1), fixed _ (fun l i => (step l i).2.2.2)⟩
  intro hn
  refine tendsto_nhds_unique (lim j) ((lim j').congr fun l => ?_)
  exact ((sum j l).unique ((sum j' l).congr_fun fun i => (step l i).1 hn)).symm

/-- The moving count allowance preserves agreement of the full masked
operator on every meeting dyad, together with its count and band supports. -/
theorem opening_meeting_series {c : Constants} {N q j₀ : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B)
    {H : Bool → ℕ → ℕ → Op completedHilbert}
    (masked : ∀ b j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d b j)
      (fun m => H b m j)) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ (b : Bool) {k : ℕ}, k % 2 = (if b then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
        (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) → (r j')^(2/3:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {n : ℕ} {v : completedHilbert.E}, (n:ℝ)+1 ≤ K * openingGuardLoad c W d → finiteCount (base c) n v →
        (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 3) v = v → QG.Scalar.Laboratory.newtonLocalVacuum k v = v →
      ∀ {m : ℕ}, n ≤ m →
        let y := H b m j v
        y = H b m j' v ∧ finiteCount (base c) (n+1) y ∧
          (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 4) y = y ∧ QG.Scalar.Laboratory.newtonLocalVacuum k y = y := by
  filter_upwards [opening_meeting_transfer Z hU masks profiles masked hK] with d hTransfer
  intro j j' hj hj' b k hk hCap hs hs' n v hn hv hBand hVac m hnm y
  obtain ⟨hMatch, hSupport⟩ := hTransfer j j' hj hj' b hk hCap hs hs' hv hBand hVac hnm
  exact ⟨hMatch hn, hSupport⟩

end QG.Scalar.Dynamics.Einstein
