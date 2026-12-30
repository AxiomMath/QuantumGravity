import QG.Scalar.Laboratory.Controls.LabTerminalRead
import QG.Scalar.Laboratory.Controls.LabIdealFlagChannel
import QG.Scalar.Laboratory.Controls.LabFlaggedOpening

/-! The ideal coherent read on the original stock with vacant addressed rails. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition QG.Scalar.Records

open private labOpening_enter labOpening_enter_orthogonal labOpening_enterMap labOpening_enterMap_apply
  from QG.Scalar.Laboratory.Controls.LabFlaggedOpening
open private coherentWordIso coherentWordIso_ket inclusion_entry
  from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
variable {T : OscFrame w ι} {I : Rails ι} {W : Writers ι}
variable {D : Channel x.H (Register Report)}

private theorem labTerminal_pressed_entry (hI : live I) (hD : Terminal T I W true D)
    (a b : ι → ℕ) (ha : ∀ t k, a (I t k) = 0) (hb : ∀ t k, b (I t k) = 0)
    (l m : ScalarModel.Lab.Letter) (u v : T.rem.E) (B : Op (Register Report)) :
    ⟪T.V (pressed I l a) u, D.pull B (T.V (pressed I m b) v)⟫_ℂ =
      ⟪ket (recorded .first l), B (ket (recorded .first m))⟫_ℂ *
        ⟪T.V a u, T.V b v⟫_ℂ := by
  have he (p : ScalarModel.Lab.Letter) : recorded .first p ≠ none := by simp [recorded]
  have h := hD (pressed I l a) (pressed I m b) u v B
  simp only [↓reduceIte, labQuantumRead_pressed I hI l a ha,
    labQuantumRead_pressed I hI m b hb] at h
  simp only [ite_eq_left (show True ∧ recorded .first l ≠ none ∧ recorded .first m ≠ none
    from ⟨trivial, he l, he m⟩)] at h
  have hkeep : (∀ i, i ∉ range (Function.uncurry I) →
      pressed I l a i = pressed I m b i) ↔ a = b := by
    constructor
    · intro hk
      funext i
      by_cases hi : i ∈ range (Function.uncurry I)
      · obtain ⟨⟨t, k⟩, rfl⟩ := hi
        exact (ha t k).trans (hb t k).symm
      · simpa only [labPressed_apply_off_rails I _ _ hi] using hk i hi
    · rintro rfl i hi
      rw [labPressed_apply_off_rails I _ _ hi, labPressed_apply_off_rails I _ _ hi]
  rw [h, if_congr hkeep rfl rfl]
  split_ifs with hab
  · subst b
    rw [LinearIsometry.inner_map_map]
  · rw [T.orthogonal _ _ hab u v, mul_zero]

/-- On the complete vacant subspace, the original terminal channel
preserves every coherent matrix entry after the addressed press. -/
theorem labTerminal_coherent_of_vacant (hI : live I) (hD : Terminal T I W true D)
    {P : Op x.H} (hP : T.check {a | ∀ t k, a (I t k) = 0} P)
    (l m : ScalarModel.Lab.Letter) (u v : x.H.E) (hu : P u = u) (hv : P v = v)
    (B : Op (Register Report)) :
    ⟪labPressedWriter T.toColumns I hI l u, D.pull B (labPressedWriter T.toColumns I hI m v)⟫_ℂ =
      ⟪ket (recorded .first l), B (ket (recorded .first m))⟫_ℂ * ⟪u,v⟫_ℂ := by
  let L := (labPressedWriter T.toColumns I hI l).toContinuousLinearMap.comp P
  let R := (labPressedWriter T.toColumns I hI m).toContinuousLinearMap.comp P
  let b := ⟪ket (recorded .first l), B (ket (recorded .first m))⟫_ℂ
  have hOp : L.adjoint.comp ((D.pull B).comp R) = b • P.adjoint.comp P := by
    apply onTotal (labColumnTotal T.toColumns)
    rintro ⟨a', v'⟩
    apply eqByTotal (labColumnTotal T.toColumns)
    rintro ⟨a, u'⟩
    change ⟪T.V a u', (L.adjoint.comp ((D.pull B).comp R)) (T.V a' v')⟫_ℂ =
      ⟪T.V a u', (b • P.adjoint.comp P) (T.V a' v')⟫_ℂ
    simp only [comp_apply, adjoint_inner_right, smul_apply, inner_smul_right, L, R]
    rw [hP a u', hP a' v']
    change ⟪labPressedWriter T.toColumns I hI l _,
      D.pull B (labPressedWriter T.toColumns I hI m _)⟫_ℂ = _
    split_ifs with ha ha'
    · rw [labPressedWriter_apply, labPressedWriter_apply]
      exact labTerminal_pressed_entry hI hD a a' ha ha' l m u' v' B
    · simp
    · simp
    · simp
  have he := congrArg (fun A : Op x.H => ⟪u, A v⟫_ℂ) hOp
  simp only [comp_apply, adjoint_inner_right, smul_apply, inner_smul_right, L, R, hu, hv] at he
  exact he

private theorem labReady_exhaust (H : Hilbert) :
    (1 : Op H).adjoint * 1 + (0 : Op H).adjoint * 0 = 1 := by
  simp only [mul_one, mul_zero, add_zero]
  exact operatorDiag fun v => by rw [adjoint_inner_right, one_apply_eq_self]

/-- The fully reached coherent word has one ready flag and the original
pressed column on each vector of the common comparison stock. -/
def labTerminalCoherentSupply {K : Hilbert} (J : Split x.H (Register Flag) K)
    (hI : live I) (σ : State x.H) : Supply ScalarModel.Lab.Letter x.H K :=
  labSupply_of_orthogonal
    (labOpening_enter J 1 0 (labPressedWriter T.toColumns I hI) (labReady_exhaust x.H))
    (labOpening_enter_orthogonal J 1 0 (labPressedWriter T.toColumns I hI)
      (labReady_exhaust x.H) (labPressedWriter_orthogonal T.toColumns I hI)) σ

omit [Fintype ι] in
theorem labTerminalCoherentSupply_enter {K : Hilbert} (J : Split x.H (Register Flag) K)
    (hI : live I) (σ : State x.H) (l : ScalarModel.Lab.Letter) (v : x.H.E) :
    (labTerminalCoherentSupply (T := T) J hI σ).enter l v =
      J.pair (labPressedWriter T.toColumns I hI l v) (ket none) := by
  change labOpening_enterMap _ _ _ _ _ _ = _
  rw [labOpening_enterMap_apply, one_apply_eq_self, zero_apply]
  change _ + pairWith J (ket (some l)) 0 = _
  rw [map_zero, add_zero]

/-- The exact coherent terminal law on the common normalized stock.
The comparison retains the entire ready-flag report product. -/
theorem labTerminalCoherentSupply_read {K : Hilbert} (J : Split x.H (Register Flag) K)
    (hI : live I) (σ : State x.H) (hD : Terminal T I W true D)
    {P : Op x.H} (hP : T.check {a | ∀ t k, a (I t k) = 0} P)
    (hStock : ∀ n, P (σ.vec n) = σ.vec n)
    (s : Program) (k : Use) (ha : s.accept) (hr : reached s)
    (hq : s.coherent ∧ s.writer ∨ k = .entry)
    (B : Op (Register Report)) (F : Op (Register Flag)) :
    (labTerminalCoherentSupply (T := T) J hI σ).output.pull (J.left.pull (D.pull B) * J.right.pull F) =
      ev (ket none) F • ideal s k B := by
  have hword : (labIdealWordChannel s k).pull B = (inclusionChannel coherentWordIso).pull B := by
    rcases hq with ⟨hs, hw⟩ | rfl
    · simp [labIdealWordChannel, hs, hw]
    · simp [labIdealWordChannel]
  rw [ideal, ite_eq_left ⟨ha, hr⟩, ← labIdealWordChannel_pull, hword]
  apply op_ext_ket
  intro l m
  rw [(labTerminalCoherentSupply (T := T) J hI σ).independent, smul_apply, inner_smul_right,
    inclusion_entry, coherentWordIso_ket, coherentWordIso_ket]
  let b := ⟪ket (recorded .first l), B (ket (recorded .first m))⟫_ℂ
  let f := ev (ket (none : Flag)) F
  change (∑' n, _) = f * b
  have hEntry (n : ℕ) :
      ⟪σ.vec n, ((labTerminalCoherentSupply (T := T) J hI σ).enter l).toContinuousLinearMap.adjoint
        ((J.left.pull (D.pull B) * J.right.pull F)
          ((labTerminalCoherentSupply (T := T) J hI σ).enter m (σ.vec n)))⟫_ℂ =
      (f * b) * (‖σ.vec n‖ ^ 2 : ℝ) := by
    rw [adjoint_inner_right]
    change ⟪(labTerminalCoherentSupply (T := T) J hI σ).enter l (σ.vec n),
      (J.left.pull (D.pull B) * J.right.pull F)
        ((labTerminalCoherentSupply (T := T) J hI σ).enter m (σ.vec n))⟫_ℂ = _
    rw [labTerminalCoherentSupply_enter, labTerminalCoherentSupply_enter, mul_apply_eq_comp,
      J.second, J.first, J.inner, labTerminal_coherent_of_vacant hI hD hP _ _ _ _
        (hStock n) (hStock n), inner_self_eq_norm_sq_to_K]
    change (b * (‖σ.vec n‖ : ℂ) ^ 2) * f = (f * b) * (‖σ.vec n‖ ^ 2 : ℝ)
    rw [Complex.ofReal_pow]
    ac_rfl
  calc
    _ = ∑' n, (f * b) * (‖σ.vec n‖ ^ 2 : ℝ) := tsum_congr hEntry
    _ = f * b := by
      rw [tsum_mul_left, ← Complex.ofReal_tsum, σ.trace_one.tsum_eq,
        Complex.ofReal_one, mul_one]

end QG.Scalar.Laboratory
