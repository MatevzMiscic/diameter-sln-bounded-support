import DiameterSLn.Paper.Gram
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The orbit lemma (K1)

Let `ι : U → V` be injective and `π : V → U` surjective. The `GL(V)`-orbit of the pair `(ι, π)` is
determined by `M = π ι`; consequently, over an algebraically closed field, the `SL_N`-conjugacy
class of `1 + ι π` is determined by `M`.

*Proof*. Choose sections `σ, σ'` of `π, π'`, so that `V = im σ ⊕ ker π = im σ' ⊕ ker π'`. On `ker M`
the maps `ι, ι'` are injective with values in `ker π, ker π'`, two spaces of the same dimension; so
there is `D : ker π ≃ ker π'` with `D ι = ι'` on `ker M`. The difference `(1 - σ' π') ι' - D (1 - σ
π) ι` vanishes on `ker M`, hence equals `B M` for some `B : U → ker π'`. Then `g v = σ' (π v) + B (π
v) + D (v - σ (π v))` is invertible and satisfies `g ι = ι'`, `π' g = π`. Over an algebraically
closed field a multiple of `g` by an `N`-th root has determinant `1`, and induces the same
conjugation.

## Main results

* `Cited.Gerhardt.exists_linearEquiv_comp_eq`: there is `g` with `g ι = ι'` and `π' g = π`
  (any field).
* `Cited.Gerhardt.det_one_add_comp_eq`: `det (1 + ι π) = det (1 + ι' π')`.
* `Cited.Gerhardt.isConj_of_toLin'_eq`: `1 + ι π` and `1 + ι' π'` are conjugate in `SL_N`.
* `Cited.Gerhardt.isConj_of_rankFactorization`: the same for two `RankFactorization`s.
-/

open Module Matrix Matrix.SpecialLinearGroup

namespace Cited.Gerhardt

section Field

variable {K : Type*} [Field K] {U V : Type*} [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two injections `f, f'` of `U` into spaces of equal dimension differ by an isomorphism of the
targets. -/
private theorem exists_linearEquiv_comp_injective {W W' : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] [FiniteDimensional K W] [FiniteDimensional K W']
    (h : finrank K W = finrank K W') (f : U →ₗ[K] W) (f' : U →ₗ[K] W')
    (hf : Function.Injective f) (hf' : Function.Injective f') :
    ∃ D : W ≃ₗ[K] W', ∀ u, D (f u) = f' u := by
  let e₀ : LinearMap.range f ≃ₗ[K] LinearMap.range f' :=
    (LinearEquiv.ofInjective f hf).symm.trans (LinearEquiv.ofInjective f' hf')
  obtain ⟨q, hq⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨q', hq'⟩ := (LinearMap.range f').exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hq
  have h2 := Submodule.finrank_add_eq_of_isCompl hq'
  have h3 := e₀.finrank_eq
  let e₁ : q ≃ₗ[K] q' := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hq).symm.trans
    ((e₀.prodCongr e₁).trans (Submodule.prodEquivOfIsCompl _ _ hq')), fun u => ?_⟩
  have h4 : (Submodule.prodEquivOfIsCompl _ _ hq).symm (f u) =
      (⟨f u, LinearMap.mem_range_self f u⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hq ⟨f u, LinearMap.mem_range_self f u⟩
  have h5 : e₀ ⟨f u, LinearMap.mem_range_self f u⟩ = ⟨f' u, LinearMap.mem_range_self f' u⟩ := by
    have : (LinearEquiv.ofInjective f hf).symm ⟨f u, LinearMap.mem_range_self f u⟩ = u :=
      (LinearEquiv.ofInjective f hf).symm_apply_apply u
    simp only [e₀, LinearEquiv.trans_apply, this]
    rfl
  simp [h4, h5]

/-- **Orbit lemma**, linear algebra: if `ι, ι'` are injective, `π, π'` surjective and
`π ι = π' ι'`, then some `g ∈ GL(V)` satisfies `g ι = ι'` and `π' g = π`. -/
theorem exists_linearEquiv_comp_eq {ι ι' : U →ₗ[K] V} {π π' : V →ₗ[K] U}
    (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π') (hM : π ∘ₗ ι = π' ∘ₗ ι') :
    ∃ g : V ≃ₗ[K] V, g.toLinearMap ∘ₗ ι = ι' ∧ π' ∘ₗ g.toLinearMap = π := by
  have : FiniteDimensional K U := Module.Finite.of_surjective π hπ
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  obtain ⟨σ', hσ'⟩ := π'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ')
  have hσa : ∀ u, π (σ u) = u := fun u => LinearMap.congr_fun hσ u
  have hσa' : ∀ u, π' (σ' u) = u := fun u => LinearMap.congr_fun hσ' u
  have hMa : ∀ u, π' (ι' u) = π (ι u) := fun u => (LinearMap.congr_fun hM u).symm
  set M : U →ₗ[K] U := π ∘ₗ ι with hMdef
  have hker : finrank K (LinearMap.ker π) = finrank K (LinearMap.ker π') := by
    have h1 := π.finrank_range_add_finrank_ker
    have h2 := π'.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h1
    rw [LinearMap.range_eq_top.2 hπ', finrank_top] at h2
    omega
  -- the projections onto the kernels along the sections
  let P : V →ₗ[K] LinearMap.ker π :=
    (LinearMap.id - σ ∘ₗ π).codRestrict _ fun v => by simp [hσa]
  let P' : V →ₗ[K] LinearMap.ker π' :=
    (LinearMap.id - σ' ∘ₗ π').codRestrict _ fun v => by simp [hσa']
  have hP : ∀ v, (P v : V) = v - σ (π v) := fun _ => rfl
  have hP' : ∀ v, (P' v : V) = v - σ' (π' v) := fun _ => rfl
  -- `D` matches `ι` with `ι'` on `ker M`
  let f : LinearMap.ker M →ₗ[K] LinearMap.ker π :=
    (ι ∘ₗ (LinearMap.ker M).subtype).codRestrict _ fun u => u.2
  let f' : LinearMap.ker M →ₗ[K] LinearMap.ker π' :=
    (ι' ∘ₗ (LinearMap.ker M).subtype).codRestrict _ fun u => (hMa u.1).trans u.2
  obtain ⟨D, hD⟩ := exists_linearEquiv_comp_injective hker f f'
    (fun a b h => Subtype.ext (hι (congrArg Subtype.val h)))
    (fun a b h => Subtype.ext (hι' (congrArg Subtype.val h)))
  -- the rest of `ι'` factors through `M`
  let δ : U →ₗ[K] LinearMap.ker π' := P' ∘ₗ ι' - D.toLinearMap ∘ₗ P ∘ₗ ι
  have hδ : LinearMap.ker M ≤ LinearMap.ker δ := fun u hu => by
    have h0 : π (ι u) = 0 := hu
    have h1 : P (ι u) = f ⟨u, hu⟩ := Subtype.ext (by
      rw [hP, h0, map_zero, sub_zero]
      rfl)
    have h2 : P' (ι' u) = f' ⟨u, hu⟩ := Subtype.ext (by
      rw [hP', hMa, h0, map_zero, sub_zero]
      rfl)
    change P' (ι' u) - D (P (ι u)) = 0
    rw [h1, h2, hD, sub_self]
  obtain ⟨B, hB⟩ := LinearMap.exists_extend
    ((LinearMap.ker M).liftQ δ hδ ∘ₗ M.quotKerEquivRange.symm.toLinearMap)
  have hBM : ∀ u, B (M u) = δ u := fun u => by
    have h1 := LinearMap.congr_fun hB ⟨M u, LinearMap.mem_range_self M u⟩
    have h2 : M.quotKerEquivRange.symm ⟨M u, LinearMap.mem_range_self M u⟩ =
        Submodule.Quotient.mk u :=
      M.quotKerEquivRange.symm_apply_eq.2 (Subtype.ext (M.quotKerEquivRange_apply_mk u).symm)
    simpa [h2] using h1
  let g : V →ₗ[K] V := σ' ∘ₗ π +
    (LinearMap.ker π').subtype ∘ₗ (B ∘ₗ π + D.toLinearMap ∘ₗ P)
  have hg : ∀ v, g v = σ' (π v) + ((B (π v) : V) + (D (P v) : V)) := fun _ => rfl
  have hπg : ∀ v, π' (g v) = π v := fun v => by
    have h1 : π' (B (π v)).1 = 0 := (B (π v)).2
    have h2 : π' (D (P v)).1 = 0 := (D (P v)).2
    rw [hg, map_add, map_add, hσa', h1, h2, add_zero, add_zero]
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : π v = 0 := by rw [← hπg, hv, map_zero]
    rw [hg, h0, map_zero, map_zero, ZeroMemClass.coe_zero, zero_add, zero_add,
      ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at hv
    have h1 := hP v
    rwa [hv, h0, map_zero, sub_zero, ZeroMemClass.coe_zero, eq_comm] at h1
  refine ⟨LinearEquiv.ofInjectiveEndo g hginj, LinearMap.ext fun u => ?_, LinearMap.ext hπg⟩
  change g (ι u) = ι' u
  have h1 : B (π (ι u)) = P' (ι' u) - D (P (ι u)) := hBM u
  rw [hg, h1, AddSubgroupClass.coe_sub, sub_add_cancel, hP', hMa, add_sub_cancel]

end Field

section Matrices

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
  {ι ι' : (Fin s → F) →ₗ[F] (n → F)} {π π' : (n → F) →ₗ[F] (Fin s → F)}

omit [Fintype n] [DecidableEq n] in
/-- `det (1 + ι π)` only depends on `π ι` (Sylvester). -/
theorem det_one_add_comp_eq [Finite n] (hM : π ∘ₗ ι = π' ∘ₗ ι') :
    LinearMap.det (1 + ι ∘ₗ π) = LinearMap.det (1 + ι' ∘ₗ π') := by
  classical
  cases nonempty_fintype n
  have key : ∀ (a : (Fin s → F) →ₗ[F] (n → F)) (b : (n → F) →ₗ[F] (Fin s → F)),
      LinearMap.det (1 + a ∘ₗ b) = (1 + LinearMap.toMatrix' (b ∘ₗ a)).det := fun a b => by
    rw [← LinearMap.det_toMatrix', map_add, Module.End.one_eq_id, LinearMap.toMatrix'_id,
      LinearMap.toMatrix'_comp, Matrix.det_one_add_mul_comm, ← LinearMap.toMatrix'_comp]
  rw [key, key, hM]

/-- **Orbit lemma** (K1): over an algebraically closed field, if `ι, ι'` are injective, `π, π'`
surjective and `π ι = π' ι'`, then `h = 1 + ι π` and `h' = 1 + ι' π'` are conjugate in `SL_N`. -/
theorem isConj_of_toLin'_eq [IsAlgClosed F] {h h' : SpecialLinearGroup n F}
    (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π') (hM : π ∘ₗ ι = π' ∘ₗ ι')
    (hh : Matrix.toLin' h.val = 1 + ι ∘ₗ π) (hh' : Matrix.toLin' h'.val = 1 + ι' ∘ₗ π') :
    IsConj h h' := by
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim h h']
  obtain ⟨g, hgι, hπg⟩ := exists_linearEquiv_comp_eq hι hι' hπ hπ' hM
  set G : Matrix n n F := LinearMap.toMatrix' g.toLinearMap with hG
  have hdet : G.det ≠ 0 := by
    rw [hG, LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' g).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq G.det⁻¹ (Fintype.card_pos (α := n))
  let u : SpecialLinearGroup n F := ⟨c • G, by
    rw [Matrix.det_smul, hc, inv_mul_cancel₀ hdet]⟩
  have hcomm : G * h.val = h'.val * G := by
    refine Matrix.toLin'.injective ?_
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hG, Matrix.toLin'_toMatrix', hh, hh']
    refine LinearMap.ext fun v => ?_
    have h1 : g (ι (π v)) = ι' (π v) := LinearMap.congr_fun hgι (π v)
    have h2 : π' (g v) = π v := LinearMap.congr_fun hπg v
    simp [h1, h2]
  refine isConj_iff.2 ⟨u, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
  change c • G * h.val = h'.val * (c • G)
  rw [Matrix.smul_mul, Matrix.mul_smul, hcomm]

/-- **Orbit lemma** (K1) for rank factorizations: the conjugacy class in `SL_N` of an element `h`
with a factorization `h - 1 = ι π` is determined by `M = π ι`. -/
theorem isConj_of_rankFactorization [IsAlgClosed F] {h h' : SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
    (φ' : RankFactorization ((toGLin h' : End F (n → F)) - 1) s)
    (hM : φ.proj ∘ₗ φ.inc = φ'.proj ∘ₗ φ'.inc) : IsConj h h' := by
  refine isConj_of_toLin'_eq φ.inc_injective φ'.inc_injective φ.proj_surjective
    φ'.proj_surjective hM ?_ ?_
  · rw [φ.inc_comp_proj, coe_toGLin, add_sub_cancel]
  · rw [φ'.inc_comp_proj, coe_toGLin, add_sub_cancel]

end Matrices

end Cited.Gerhardt
