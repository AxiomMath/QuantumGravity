import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedPostCutActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalPreassignedBodies

/-! Coherent actions of the mounted body, including its stored angular indices. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Feed)
open QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalMountedBodyActions

open PhysicalMountedPostCutActions
open PhysicalPreassignedBodies (EnergyRotation)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def CoherentInverse (U : Unitary x.H x.H) : Prop :=
  ∀ f, Amplitude f → ∃ g, Amplitude g ∧ U.symm (x.F.expVec f) = x.F.expVec g

private theorem sign_coherentInverse : CoherentInverse x.θ.boundary.symmetry.sign := by
  intro f hf
  refine ⟨signAmp f, QG.Boson.sign_valid hf, ?_⟩
  apply x.θ.boundary.symmetry.sign.injective
  rw [LinearIsometryEquiv.apply_symm_apply, x.θ.boundary.symmetry.onSign _ (QG.Boson.sign_valid hf),
    QG.Boson.sign_involutive]

open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

private theorem rotation_coherentInverse (L : Lorentz) : CoherentInverse (x.F.boost L) := by
  intro f hf
  refine ⟨transformAmp (QG.Boson.inverseBoost L) f, QG.Boson.transform_valid _ hf, ?_⟩
  rw [inverse_boost x.F L, x.F.helicity _ _ hf]

private theorem coherent_product_action {U : Unitary x.H x.H} (hU : CoherentInverse U)
    {y b v : x.H.E}
    (hy : ∀ f, Amplitude f → ⟪x.F.expVec f, y⟫_ℂ =
      ⟪x.F.expVec f, b⟫_ℂ * ⟪x.F.expVec f, v⟫_ℂ) :
    ∀ f, Amplitude f → ⟪x.F.expVec f, U y⟫_ℂ =
      ⟪x.F.expVec f, U b⟫_ℂ * ⟪x.F.expVec f, U v⟫_ℂ := by
  intro f hf
  obtain ⟨g, hg, he⟩ := hU f hf
  have hp (z : x.H.E) : ⟪x.F.expVec f, U z⟫_ℂ = ⟪x.F.expVec g, z⟫_ℂ := by
    calc
      _ = ⟪U.symm (x.F.expVec f), z⟫_ℂ := by
        simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm (x.F.expVec f)) z
      _ = _ := by rw [he]
  simp only [hp, hy g hg]

private theorem low_axis_sign {s : IdleLaw.Setting} {v : x.H.E}
    (hv : BodyPlacement.Low x s v) : x.θ.boundary.symmetry.sign v = v := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry n v, hv.2.2 n] with k hS hs
  funext σ
  change x.F.wave n (x.θ.boundary.symmetry.sign v) k σ = x.F.wave n v k σ
  change ∀ σ, x.F.wave n (x.θ.boundary.symmetry.sign v) k σ =
    RowSign.weight σ * x.F.wave n v k σ at hS
  rw [hS σ]
  by_cases hz : x.F.wave n v k σ = 0
  · simp [hz]
  · have hnone := (hs σ hz).2.1
    simp [RowSign.weight, hnone]

private theorem vacuum_sign : x.θ.boundary.symmetry.sign x.o = x.o := by
  rw [show x.o = x.F.expVec 0 from x.Q.vacuum, x.θ.boundary.symmetry.onSign _ QG.Boson.zero_amplitude]
  congr 1
  funext k σ
  by_cases h : σ = sc <;> simp [signAmp, h]

private theorem hard_sign {b : Radius} {m τ C : ℝ} {v : x.H.E}
    (hv : BodyPlacement.Hard x b m τ C v) : x.θ.boundary.symmetry.sign v = v := by
  obtain ⟨_, _, haway, g, _, _, _, _, _, hnear⟩ := hv
  apply (RowTableSpectrum.sectors x).ext
  intro n
  by_cases h : n = 8
  · subst n
    filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry 8 v, hnear] with k hS hg
    funext σ
    change x.F.wave 8 (x.θ.boundary.symmetry.sign v) k σ = x.F.wave 8 v k σ
    change ∀ σ, x.F.wave 8 (x.θ.boundary.symmetry.sign v) k σ =
      RowSign.weight σ * x.F.wave 8 v k σ at hS
    rw [hS σ, hg σ]
    by_cases hs : ∀ j, σ j = sc
    · simp [hs, RowSign.weight]
      norm_num
    · simp [hs]
  · filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry n v, haway n h] with k hS hz
    funext σ
    change x.F.wave n (x.θ.boundary.symmetry.sign v) k σ = x.F.wave n v k σ
    change ∀ σ, x.F.wave n (x.θ.boundary.symmetry.sign v) k σ =
      RowSign.weight σ * x.F.wave n v k σ at hS
    rw [hS σ, hz]
    simp

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b} (G : Feed p P)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private theorem permitted_eq (z : Slot) (v : x.H.E) :
    G.permitted z v = PhysicalPostCut.beforeCut x s G.bodies.C z.amount v :=
  (PhysicalPostCut.beforeCut_iff x s G.bodies.C z.amount v _).mp (G.before z v)

private theorem pack_action_of_axis (U : Unitary x.H x.H) (hU : CoherentInverse U)
    (hBefore : ∀ z : Slot, ∀ v, G.permitted z (U v) = U (G.permitted z v))
    (hAfter : ∀ z : Slot, ∀ v, PhysicalPostCut.afterCut x s z.amount (U v) =
      U (PhysicalPostCut.afterCut x s z.amount v))
    (z : Slot)
    (hAxis : ∀ a m (k : Fin (dimension P.d m)), z = .resident a m k.val →
      U (G.bodies.axis m k) = G.bodies.axis m k)
    (v : x.H.E) : G.pack z (U v) = U (G.pack z v) := by
  obtain ⟨y, hBody, hPost⟩ := (G.level z).2.2 v
  obtain ⟨y', hBody', hPost'⟩ := (G.level z).2.2 (U v)
  rw [(PhysicalPostCut.afterCut_iff x s z.amount y' _).mp hPost',
    (PhysicalPostCut.afterCut_iff x s z.amount y _).mp hPost, ← hAfter]
  suffices he : y' = U y by rw [he]
  cases z with
  | departed a outcome =>
    rw [show y' = G.permitted (.departed a outcome) (U v) from hBody',
      show y = G.permitted (.departed a outcome) v from hBody, hBefore]
  | resident a m k =>
    by_cases hk : k < dimension P.d m
    · simp only [QG.Canonical.BH.IdleLaw.joinBody, dite_eq_left hk] at hBody hBody'
      apply BandFockProduct.eq_of_coherent
      intro f hf
      rw [hBody' f hf, hBefore,
        coherent_product_action hU hBody f hf, hAxis a m ⟨k, hk⟩ rfl]
    · simp only [QG.Canonical.BH.IdleLaw.joinBody, dite_eq_right hk] at hBody hBody'
      rw [hBody', hBody, map_zero]

/-- Scalar sign commutes with the literal low and departed pack, including
the vacuum row and the invalid resident row. -/
theorem low_pack_sign (z : Slot) (hLow : mass s z.amount ≤ threshold s) (v : x.H.E) :
    G.pack z (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (G.pack z v) := by
  refine pack_action_of_axis G _ sign_coherentInverse
    (fun z v => by simp only [permitted_eq, beforeCut_sign]) (fun z => afterCut_sign x s z.amount)
    z ?_ v
  intro a m k hz
  subst z
  by_cases hm : 0 < m
  · exact low_axis_sign (G.bodies.low m hm hLow k)
  · have hm₀ : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    rw [G.bodies.empty, vacuum_sign]

/-- The proper-rest action uses the actual low-body singlet, transported
through the same particle/radial energy identification. -/
theorem low_pack_rotation (hEnergy : EnergyRotation x) (L : Lorentz)
    (hL : L.L (1, 0) = (1, 0)) (z : Slot) (hLow : mass s z.amount ≤ threshold s) (v : x.H.E) :
    G.pack z (x.F.boost L v) = x.F.boost L (G.pack z v) := by
  refine pack_action_of_axis G _ (rotation_coherentInverse L)
    (fun z v => by simp only [permitted_eq, beforeCut_rotation x s _ _ L hL])
    (fun z => afterCut_rotation x s z.amount L hL) z ?_ v
  intro a m k hz
  subst z
  have hSinglet := G.bodies.singlet m k hLow L hL
  rw [x.Q.action, ← hEnergy L hL, x.energyMap.symm_apply_apply] at hSinglet
  exact hSinglet

/-- The three original coherent factors transform independently. -/
private theorem coherent_triple_action {U : Unitary x.H x.H} (hU : CoherentInverse U)
    {y b h v : x.H.E} (hy : BodyPlacement.Product x y b h v)
    (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, U y⟫_ℂ =
      ⟪x.F.expVec f, U b⟫_ℂ * ⟪x.F.expVec f, U h⟫_ℂ * ⟪x.F.expVec f, U v⟫_ℂ := by
  obtain ⟨g, hg, he⟩ := hU f hf
  have hp (z : x.H.E) : ⟪x.F.expVec f, U z⟫_ℂ = ⟪x.F.expVec g, z⟫_ℂ := by
    have h := U.inner_map_map (U.symm (x.F.expVec f)) z
    rwa [U.apply_symm_apply, he] at h
  simpa only [hp] using hy g hg

/-- The hard eight-scalar factor has even scalar parity. The stored
sign is the literal second character, multiplied by the filling phase. -/
theorem high_stored_sign (a : Fin 2) {m : ℕ} (hm : 0 < m)
    (hh : threshold s < mass s m) (k : Fin (dimension P.d m))
    (l : P.partnerFrame.Index) (ε : ℂ)
    (hFill : let b := (G.bodies.large m hm hh).filling k
      x.θ.boundary.symmetry.sign b = ε • b) (v : x.H.E) :
    let z := Slot.resident a m k.val
    x.θ.boundary.symmetry.sign (G.stored z l v) =
      (ε * PartnerFrame.character l.2 (false, true)) •
        G.stored z l (x.θ.boundary.symmetry.sign v) := by
  dsimp only
  let z := Slot.resident a m k.val
  let S := x.θ.boundary.symmetry.sign
  let D := G.bodies.large m hm hh
  have hBefore (u : x.H.E) : S (G.permitted z u) = G.permitted z (S u) := by
    simp only [permitted_eq, beforeCut_sign, S]
  have hAxis : S (G.partner.axis m k l) =
      (ε * PartnerFrame.character l.2 (false, true)) • G.partner.axis m k l := by
    apply BandFockProduct.eq_of_coherent
    intro f hf
    rw [coherent_triple_action sign_coherentInverse (G.partner.product m hm hh k l) f hf,
      show S (D.filling k) = ε • D.filling k from hFill, hard_sign D.phased,
      (G.partner.carries m hm hh).2.1, inner_smul_right, inner_smul_right, inner_smul_right,
      G.partner.product m hm hh k l f hf]
    ring
  have hRead := (G.high a m k hm hh).2 l |>.2
  apply BandFockProduct.eq_of_coherent
  intro f hf
  rw [coherent_product_action sign_coherentInverse (hRead v) f hf, hBefore,
    hAxis, inner_smul_right, inner_smul_right, hRead (S v) f hf]
  ring

/-- The original high resident packing carries the stored angular
matrix. The filling and hard factors are rest singlets. -/
theorem high_stored_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (g : Mat3) (hg : spinFrame g)
    (hSpatial : ∀ u i, (L.L (0, u)).2 i = g.mulVec u i)
    (a : Fin 2) {m : ℕ} (hm : 0 < m) (hh : threshold s < mass s m)
    (k : Fin (dimension P.d m)) (l : P.partnerFrame.Index) (v : x.H.E) :
    let z := Slot.resident a m k.val
    x.F.boost L (G.stored z l v) =
      ∑ l', P.partnerFrame.rotation g l' l • G.stored z l' (x.F.boost L v) := by
  dsimp only
  let z := Slot.resident a m k.val
  let U := x.F.boost L
  let D := G.bodies.large m hm hh
  let ρ := fun l' : P.partnerFrame.Index => P.partnerFrame.rotation g l' l
  have hBefore (u : x.H.E) : U (G.permitted z u) = G.permitted z (U u) := by
    simp only [permitted_eq, beforeCut_rotation x s _ _ L hL, U]
  have hAxis : U (G.partner.axis m k l) = ∑ l', ρ l' • G.partner.axis m k l' := by
    apply BandFockProduct.eq_of_coherent
    intro f hf
    rw [coherent_triple_action (rotation_coherentInverse L) (G.partner.product m hm hh k l) f hf,
      (D.filled k).1 L hL, D.phased.1 L hL, (G.partner.carries m hm hh).2.2.2 g L hg hL hSpatial l,
      inner_sum, Finset.mul_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right, inner_smul_right, G.partner.product m hm hh k i f hf]
    ring
  have hRead (i : P.partnerFrame.Index) := (G.high a m k hm hh).2 i |>.2
  apply BandFockProduct.eq_of_coherent
  intro f hf
  rw [coherent_product_action (rotation_coherentInverse L) (hRead l v) f hf, hBefore,
    hAxis, inner_sum, Finset.sum_mul, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, inner_smul_right, hRead i (U v) f hf]
  ring

end QG.Scalar.Microscopic.PhysicalMountedBodyActions
