import QG.Boson.Covariance
import QG.Boson.Pulse
import QG.Boson.Ray
import QG.Boson.Spatial

/-! Any labelled equivalence intertwines the spatial actions up to
scalars. The unique spatial eigenline and cyclic real configurations
then force the equivalence itself to be scalar. The scalar position
pulse detects a nonzero change of the weak derivative. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Boson.Shear
open ScalarModel Recognition

variable {c : Constants} {H : Hilbert} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

theorem pulse_nonzero (hn : 300 ≤ a.cut.first) :
    ∃ (z : Label) (u : realFrameSpace), a.A (shift (amplitude c.hbar z)) u u ≠ 0 := by
  obtain ⟨q, f, hf, h⟩ := scalar_configuration_pulse c a.cut hn a.shifted_integrable
  let z : Label := ((0, q), 0)
  let u := realFrameOfAmp f hf
  refine ⟨z, u, fun he => h ?_⟩
  exact (a.centered (white_shift_rep c.quantum z)
    (white_congr _ (realFrameOfAmp_rep f hf))).trans ((congrArg (6 * ·) he).trans (mul_zero _))

theorem twist_nontrivial (hn : 300 ≤ a.cut.first) :
    ¬ ∀ (z : Label) (w : H.E), a.twist S b (shift (amplitude c.hbar z)) w = w := by
  intro he
  obtain ⟨z, u, hu⟩ := a.pulse_nonzero hn
  have ht (t : ℝ) : a.twist S b (t • shift (amplitude c.hbar z)) (S.M u S.vac) = S.M u S.vac := by
    rw [← shift_label_smul c.quantum, he]
  have hd := a.twist_M_derivative S b (shift (amplitude c.hbar z)) u 0
  simp only [ht, sub_zero] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) _)
  have hp : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (div_ne_zero (by norm_num) hp))
    (Complex.ofReal_ne_zero.mpr hu)) (Complex.exp_ne_zero _)) hz

private theorem spatial_scalar (U : Unitary H H)
    (h : ∀ f, Amplitude f → ∀ v, U (a.W S b f v) = S.displacement f (U v)) (x : Space3) :
    ∃ s : ℂ, (S.fock c.hbar).charge.bounded (character c.hbar (0,x)) (U S.vac) =
      s • U S.vac := by
  let V := (freeOrbit (S.fock c.hbar) c.quantum).V (0,x)
  let T := (U.trans V).trans (V.trans U).symm
  have hc (f : Amp) (hf : Amplitude f) (v : H.E) :
      T (a.W S b f v) = a.W S b f (T v) := by
    apply (V.trans U).injective
    have hid (w : H.E) : U (V (T w)) = V (U w) := (V.trans U).apply_symm_apply _
    have hw (w : H.E) : V (a.W S b f w) = a.W S b (spaceAmp x f) (V w) := a.space_W S b x hf w
    have hd (w : H.E) : V (S.displacement f w) = S.displacement (spaceAmp x f) (V w) :=
      S.space_displacement c.quantum x hf w
    change U (V (T _)) = U (V (a.W S b f (T v)))
    rw [hid, hw, h _ (space_valid x hf), hid, h _ hf, hd]
  obtain ⟨s,hs⟩ := a.W_commutant S b (unitaryOp T)
    (fun z => hc _ (amplitude_valid c.quantum z))
  refine ⟨s, ?_⟩
  have he : T S.vac = s • S.vac := hs S.vac
  rw [← (freeOrbit (S.fock c.hbar) c.quantum).spectral]
  have hv : V S.vac = S.vac := S.space_vac c.quantum x
  calc
    V (U S.vac) = U (V (T S.vac)) := ((V.trans U).apply_symm_apply _).symm
    _ = _ := by rw [he, map_smul, hv, map_smul]

theorem intertwiner_scalar (U : Unitary H H)
    (hu : ∀ z v, U ((a.cutField S b).W z v) = S.displacement (amplitude c.hbar z) (U v)) :
    ∃ s : ℂ, ∀ v, U v = s • v := by
  have hall (f : Amp) (hf : Amplitude f) (v : H.E) :
      U (a.W S b f v) = S.displacement f (U v) := by
    obtain ⟨z,hz⟩ := label_approx c.quantum hf
    have hv := a.W_tendsto S b (fun i => amplitude_valid c.quantum (z i)) hf hz
    exact tendsto_nhds_unique (((U.continuous.tendsto _).comp (hv v)).congr
      (fun n => hu (z n) v)) (S.displacement_tendsto
        (fun i => amplitude_valid c.quantum (z i)) hf hz (U v))
  let s := ⟪S.vac, U S.vac⟫_ℂ
  have ho : U S.vac = s • S.vac := S.spatial_eigenvector c.quantum _ (a.spatial_scalar S b U hall)
  have he : unitaryOp U = s • ContinuousLinearMap.id ℂ H.E := by
    apply onTotal S.M_total
    intro u
    change U (S.M u S.vac) = s • S.M u S.vac
    rw [← a.W_config S b, hall _ (config_valid u), ho, map_smul, a.W_config S b]
    rfl
  exact ⟨s, fun v => DFunLike.congr_fun he v⟩

theorem inequivalent (hn : 300 ≤ a.cut.first) : Inequivalent (a.cutField S b) := by
  rintro ⟨U,hu⟩
  obtain ⟨s,hs⟩ := a.intertwiner_scalar S b U hu
  apply a.twist_nontrivial S b hn
  intro z v
  apply (S.displacement (amplitude c.hbar z)).injective
  apply U.injective
  change U ((a.cutField S b).W z v) = U (S.displacement (amplitude c.hbar z) v)
  rw [hu, hs, hs, map_smul]
  rfl

end QG.Boson.Shear
