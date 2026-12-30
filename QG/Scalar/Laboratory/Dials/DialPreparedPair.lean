import QG.Scalar.Laboratory.Dials.DialStockCompression

/-! Transfer the common stock compression to the exact spare-reset comparison. -/

noncomputable section

open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Canonical.InstalledSupply
open ContinuousLinearMap

variable {c : Constants} {x : Realized c} {r : ℕ} {w : Field x}
  {ι : Type} [Fintype ι] {G : OscFrame w ι} {D : Ordinary G}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem clockCoefficient_square_sum (C : Canonical.Timing.Circle D S ε y g t)
    (hw : 0 < C.weight r) : ∑ k : Frequency r, ‖C.initial k / (C.weight r : ℂ)‖ ^ 2 = 1 := by
  have hsq : C.weight r ^ 2 = ∑ k : Frequency r, ‖C.initial k‖ ^ 2 := by
    unfold Canonical.Timing.Circle.weight
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le, div_pow]
  rw [← Finset.sum_div, ← hsq, div_self (pow_ne_zero _ hw.ne')]

/-- The full ordinary one-quantum pulse on the untouched factor. -/
def ordinaryClockPulse (T : Columns x.H (Clock r → ℕ))
    (C : Canonical.Timing.Circle D S ε y g t) (s : Preset) : T.rem.E →L[ℂ] x.H.E :=
  ∑ k : Frequency r, (C.initial k / C.weight r) •
    (T.V (occupiedClock (s, k) false)).toContinuousLinearMap

theorem ordinaryClockPulse_norm (T : Columns x.H (Clock r → ℕ))
    (C : Canonical.Timing.Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset) (u : T.rem.E) :
    ‖ordinaryClockPulse T C s u‖ = ‖u‖ := by
  let V := fun k : Frequency r => T.V (occupiedClock (s, k) false)
  have hInj : Function.Injective (fun k : Frequency r => occupiedClock (s, k) false) := by
    intro k l h
    by_contra hn
    have hh := congrFun h ((s, k), false)
    have hne : ((s, k), false) ≠ ((s, l), false) :=
      fun h => hn (congrArg (fun a : Clock r => a.1.2) h)
    simp [occupiedClock, changeNumber, hne] at hh
  have hOrth : OrthogonalFamily ℂ (fun _ : Frequency r => T.rem.E) V :=
    fun i j hij u v => T.orthogonal _ _ (hInj.ne hij) u v
  let a : Frequency r → ℂ := fun k => C.initial k / C.weight r
  have hSum := hOrth.norm_sum (fun k => a k • u) Finset.univ
  have ha : ∑ k, ‖a k‖ ^ 2 = 1 := clockCoefficient_square_sum C hw
  simp only [norm_smul, mul_pow, ← Finset.sum_mul, ha, one_mul] at hSum
  have he : ordinaryClockPulse T C s u = ∑ k, V k (a k • u) := by
    simp only [ordinaryClockPulse, V, a, sum_apply, smul_apply, map_smul,
      LinearIsometry.coe_toContinuousLinearMap]
  rw [he]
  nlinarith [norm_nonneg (∑ k, V k (a k • u)), norm_nonneg u]

variable {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

namespace DialPacketCore

/-- A normalized ordinary clock pulse transports the stock projection
error isometrically, including on columns outside the finite slice. -/
theorem fullPulse_error (P : DialPacketCore T f) (V : Submodule ℂ T.rem.E)
    [Module.Finite ℂ V] (hV : V ≤ P.space)
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l,
      pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (C : Canonical.Timing.Circle D S ε y g t) (hw : 0 < C.weight r) (s : Preset) (u : T.rem.E) :
    let A := P.slice V hV
    ‖ordinaryClockPulse T C s u -
      Canonical.Timing.startClock (A.toDialBank hs hd) C s (T.V 0 u)‖ =
      ‖T.V 0 u - A.stockProjection (T.V 0 u)‖ := by
  let A := P.slice V hV
  let v : (finiteStock V).E := A.empty.toContinuousLinearMap.adjoint (T.V 0 u)
  let z : T.rem.E := V.subtypeₗᵢ v
  have hPulse : Canonical.Timing.startClock (A.toDialBank hs hd) C s (T.V 0 u) =
      ordinaryClockPulse T C s z := by
    simp only [Canonical.Timing.startClock, ordinaryClockPulse, sum_apply, smul_apply]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  change ‖ordinaryClockPulse T C s u -
    Canonical.Timing.startClock (A.toDialBank hs hd) C s (T.V 0 u)‖ =
      ‖T.V 0 u - T.V 0 z‖
  rw [hPulse, ← map_sub, ← map_sub, ordinaryClockPulse_norm T C hw, (T.V 0).norm_map]

end DialPacketCore

/-- The ordinary zero-clock factor coordinate of a shifted reset column. -/
def zeroClockCoordinate (T : Columns x.H (Clock r → ℕ)) (v : x.H.E) : T.rem.E :=
  (T.V 0).toContinuousLinearMap.adjoint v

theorem zeroClockCoordinate_reconstruct (T : Columns x.H (Clock r → ℕ)) {v : x.H.E}
    (hv : v ∈ Set.range (T.V 0)) : T.V 0 (zeroClockCoordinate T v) = v := by
  obtain ⟨u, rfl⟩ := hv
  rw [zeroClockCoordinate, QG.Recognition.adjointIso]

variable {m : ℕ} {F : Canonical.Spares.Frame D m}

/-- One finite dial bank meets the original spare-preparation square sum
on both supplied reached densities. The supplied densities keep their
exact ordinary clock columns on the original shifted reset inputs. -/
theorem InstalledDialModes.exists_prepared_pair (M : InstalledDialModes F r)
    (P : DialPacketCore T M.f) {ε : ℝ} (hε : 0 < ε)
    (σ τ : Bool → State x.H) {S : Bool → ℝ} {y : Bool → Means ι}
    {g : Bool → List (Step ι)} {t : Bool → List (ℝ × ℝ)}
    (C : ∀ b, Canonical.Timing.Circle D (S b) ε (y b) (g b) (t b))
    (hw : ∀ b, 0 < (C b).weight r) (s : Bool → Preset)
    (reset : ∀ b, Canonical.Spares.reset F.toColumns 0 x.o (σ b))
    (zero : ∀ b j, pilotShift G (y b) ((σ b).vec j) ∈ Set.range (T.V 0))
    (pulse : ∀ b j, (τ b).vec j =
      ordinaryClockPulse T (C b) (s b) (zeroClockCoordinate T (pilotShift G (y b) ((σ b).vec j)))) :
    ∃ B : Canonical.Timing.DialBank x r, B.f = M.f ∧ B.Q ≠ 0 ∧
      Canonical.Spares.disjointClock F B ∧
      (∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) ∧
      ∀ b, Canonical.Spares.prepared F B (C b) (s b) (τ b) (σ b) := by
  let u (b : Bool) (j : ℕ) := zeroClockCoordinate T (pilotShift G (y b) ((σ b).vec j))
  have hZero (b : Bool) (j : ℕ) : T.V 0 (u b j) = pilotShift G (y b) ((σ b).vec j) :=
    zeroClockCoordinate_reconstruct T (zero b j)
  have hNorm (b : Bool) : HasSum (fun j => ‖u b j‖ ^ 2) 1 := by
    refine (σ b).trace_one.congr_fun fun j => ?_
    rw [← (T.V 0).norm_map (u b j), hZero, (pilotShift G (y b)).norm_map]
  obtain ⟨V, hVfin, hV, hNonzero, hError⟩ := P.exists_slice u hNorm hε
  let A := P.slice V hV
  let B := A.toDialBank M.smooth M.distinct
  obtain ⟨hSep, hSmall⟩ := M.forInstalledLowGram B rfl
  refine ⟨B, rfl, hNonzero, hSep, hSmall, fun b => ⟨reset b, ?_⟩⟩
  have he (j : ℕ) :
      ‖(τ b).vec j - Canonical.Timing.startClock B (C b) (s b)
          (pilotShift G (y b) ((σ b).vec j))‖ =
        ‖T.V 0 (u b j) - A.stockProjection (T.V 0 (u b j))‖ := by
    rw [show (τ b).vec j = ordinaryClockPulse T (C b) (s b) (u b j) from pulse b j,
      ← hZero b j]
    exact P.fullPulse_error V hV M.smooth M.distinct (C b) (hw b) (s b) (u b j)
  simpa only [he] using hError b

end QG.Scalar.Laboratory
