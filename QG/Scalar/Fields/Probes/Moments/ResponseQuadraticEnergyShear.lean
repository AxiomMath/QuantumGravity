import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticStoneAffine
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval
import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticEnergyRows

/-! Recover the drift Stone column from preservation of the energy domain. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal

private theorem quadratic_drift_stone {H : Hilbert} (P : WickForm)
    (S : Sectors H) (B : WhiteBasis) (hLin : P.L = 0) (hScalar : P.r = 0)
    {f : Amp} (hf : Amplitude f) {X Y : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement
      (t • configuration ((P.translated (shift f)).drift 1))))
    {v a b : H.E} (ha : Graph X.operator v a)
    (hb : Graph X.operator (P.action S B (-1) v) b) :
    Graph Y.operator v (P.action S B 1 b - a) := by
  let g := P.quadraticShearLabel 1 f
  have hg : Amplitude g := P.quadraticShearLabel_valid 1 hf
  obtain ⟨Z, hZ⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  have hz := (P.quadratic_action_ordinary_graph S B hLin hScalar 1 hf hX hZ).mp hb
  rw [P.group, add_neg_cancel, P.action_zero] at hz
  have hd := ordinary_stone_affine_label S hg hf hZ hX hz ha (-1)
  apply (hY.2 _ _).mp
  simp only [neg_one_smul] at hd
  rw [sub_eq_add_neg]
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have he : g + (-1 : ℝ) • f = configuration ((P.translated (shift f)).drift 1) := by
    change f + configuration ((P.translated (shift f)).drift 1) + (-1 : ℝ) • f = _
    rw [neg_one_smul]
    abel
  rw [neg_one_smul] at he
  simp only [he]


/-- A pure Wick quadratic preserving the first ordinary energy domain
    has quadratic conjugated energy on that whole domain. -/
theorem firstEnergyInterpolation_of_quadratic_action {H : Hilbert}
    {h : ℝ} (hh : 0 < h) (S : Sectors H) (P : WickForm) (B : WhiteBasis)
    (hLin : P.L = 0) (hScalar : P.r = 0)
    (hU : ∀ t : ℝ, ∀ v : ((S.fock h).energy.power 1).domain,
      P.action S B t (v : H.E) ∈ ((S.fock h).energy.power 1).domain)
    {s : ℝ} (hs : s ≠ 0) :
    FirstEnergyInterpolation (S.fock h).energy (P.action S B) s := by
  let E := (S.fock h).energy
  let J := E.power 1
  let G := graphInverse E 1
  let U := P.action S B
  have hE := (S.energyScale hh).nonnegative
  have hInv (v w : H.E) : Graph J v w ↔ v = G w := by
    simpa only [J, Nat.cast_one] using graphInverse_iff hE 1 v w
  have hG (u : J.domain) : G (J u) = (u : H.E) :=
    ((hInv (u : H.E) (J u)).mp ⟨u.property, rfl⟩).symm
  refine firstEnergyInterpolation_of_affine_rows E U (P.action_zero S B) hU ?_ hs
  obtain ⟨b, hb⟩ := exists_weighted_white_modes hh.le
  let f (i : ℕ) := weightAmp (fun k => Real.sqrt (h * ‖k‖)) (configuration (b i))
  have hf (i : ℕ) : Amplitude (f i) := (hb i).1
  have hif (i : ℕ) : Amplitude (Complex.I • f i) := amplitude_smul _ (hf i)
  choose X hX using fun i => stone_exists _ (ordinary_line S (hf i)) (ordinary_continuous S (hf i))
  choose Y hY using fun i => stone_exists _ (ordinary_line S (hif i)) (ordinary_continuous S (hif i))
  obtain ⟨A, D, hA, hD, hSum⟩ := ordinary_energy_annihilation_rows hh S b X Y hb hX hY
  intro v
  let u (t : ℝ) : J.domain := ⟨U t (v : H.E), hU t v⟩
  have hTransport {g : Amp} (hg : Amplitude g) {Z : Spectrum H}
      (hZ : Stone Z (fun t => S.displacement (t • g))) {x y : H.E}
      (hx : Graph Z.operator (v : H.E) x)
      (hy : Graph Z.operator (u (-1) : H.E) y) (t : ℝ) :
      Graph Z.operator (u t : H.E) (U t (x - t • (U 1 y - x))) := by
    have hw := config_valid ((P.translated (shift g)).drift 1)
    obtain ⟨W, hW⟩ := stone_exists _ (ordinary_line S hw) (ordinary_continuous S hw)
    have hd := quadratic_drift_stone P S B hLin hScalar hg hZ hW hx hy
    exact P.quadratic_action_stone_affine S B hLin hScalar hg hZ hW hx hd t
  let x (i : ℕ) := A i (J v)
  let y (i : ℕ) := D i (J v)
  let dx (i : ℕ) := U 1 (A i (J (u (-1)))) - x i
  let dy (i : ℕ) := U 1 (D i (J (u (-1)))) - y i
  refine ⟨fun i => (1/2 : ℂ) • (y i - Complex.I • x i),
    fun i => (1/2 : ℂ) • (dy i - Complex.I • dx i), fun t => ?_⟩
  have hA' i (w : J.domain) : Graph (X i).operator (w : H.E) (A i (J w)) := by
    have ha : Graph (X i).operator (G (J w)) (A i (J w)) := hA i (J w)
    rwa [hG] at ha
  have hD' i (w : J.domain) : Graph (Y i).operator (w : H.E) (D i (J w)) := by
    have hd : Graph (Y i).operator (G (J w)) (D i (J w)) := hD i (J w)
    rwa [hG] at hd
  have hAx (i : ℕ) : A i (J (u t)) = U t (x i - t • dx i) :=
    graphUnique (hA' i (u t)) (hTransport (hf i) (hX i) (hA' i v) (hA' i (u (-1))) t)
  have hDy (i : ℕ) : D i (J (u t)) = U t (y i - t • dy i) :=
    graphUnique (hD' i (u t)) (hTransport (hif i) (hY i) (hD' i v) (hD' i (u (-1))) t)
  have hn (i : ℕ) :
      ‖(1/2 : ℂ) • (D i (J (u t)) - Complex.I • A i (J (u t)))‖^2 =
      ‖(1/2 : ℂ) • (y i - Complex.I • x i) -
        t • ((1/2 : ℂ) • (dy i - Complex.I • dx i))‖^2 := by
    rw [hAx, hDy, ← map_smul, ← map_sub, ← map_smul, (U t).norm_map]
    congr 2
    simp only [smul_sub, smul_comm Complex.I t, smul_comm (1/2 : ℂ) t]
    abel
  have hResult := (hSum (J (u t))).congr_fun (fun i => (hn i).symm)
  change HasSum _ (⟪G (J (u t)), J (u t) - G (J (u t))⟫_ℂ).re at hResult
  rw [hG, inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hResult
  change HasSum _ ((⟪U t (v : H.E), J (u t)⟫_ℂ).re - ‖U t (v : H.E)‖^2) at hResult
  rw [(U t).norm_map] at hResult
  exact hResult

end QG.Scalar.Fields
