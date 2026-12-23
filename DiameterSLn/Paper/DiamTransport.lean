import DiameterSLn.Paper.Classical
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Index

/-!
# Diameters of finite index subgroups, and transport along isomorphisms

## Main results

* `cayleyDiam_image_mulEquiv`: the diameter is invariant under isomorphisms.
* `exists_mem_pow_of_index`: if a subgroup `K` of finite index `ℓ` of a group with symmetric
  generating set `S₀` is isomorphic to a group `L` whose symmetric generating sets all have
  diameter at most `M`, then every element of `K` lies in `S₀ ^ ((2 ℓ - 1) M)`
  (Schreier's lemma and the isomorphism).
-/

open scoped Pointwise

section Transport

variable {G G' : Type*} [Group G] [Group G']

theorem IsSymmGen.image_mulEquiv (e : G ≃* G') {S : Set G} (hS : IsSymmGen S) :
    IsSymmGen (e '' S) where
  one_mem := ⟨1, hS.one_mem, map_one e⟩
  inv_eq := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y⁻¹, hS.inv_mem hy, by rw [map_inv, hyx, inv_inv]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y⁻¹, hS.inv_mem hy, ?_⟩
      simp
  closure_eq := by
    have h := MonoidHom.map_closure e.toMonoidHom S
    rw [hS.closure_eq, Subgroup.map_top_of_surjective _ e.surjective] at h
    exact h.symm

theorem cayleyDiam_image_mulEquiv (e : G ≃* G') (S : Set G) :
    cayleyDiam G' (e '' S) = cayleyDiam G S := by
  have key : ∀ (e : G ≃* G') (S : Set G) (k : ℕ),
      (∀ g : G, ∃ l : List G, l.length ≤ k ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g) →
      ∀ g' : G', ∃ l : List G', l.length ≤ k ∧ (∀ x ∈ l, x ∈ e '' S) ∧ l.prod = g' := by
    intro e S k hk g'
    obtain ⟨l, hl, hS, hp⟩ := hk (e.symm g')
    refine ⟨l.map e, by simpa using hl, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, hS y hy, rfl⟩
    · rw [← map_list_prod, hp, MulEquiv.apply_symm_apply]
  unfold cayleyDiam
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h g
    obtain ⟨l, hl, hS, hp⟩ := h (e g)
    refine ⟨l.map e.symm, by simpa using hl, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := hS y hy
      simpa using hz
    · rw [← map_list_prod, hp, MulEquiv.symm_apply_apply]
  · exact fun h => key e S k h

end Transport

section Index

variable {G L : Type*} [Group G] [Group L] [Finite L]

theorem IsSymmGen.inv_mem_pow {S : Set G} (hS : IsSymmGen S) {x : G} {k : ℕ} (hx : x ∈ S ^ k) :
    x⁻¹ ∈ S ^ k := by
  rw [← hS.inv_eq, inv_pow]
  simpa using hx

theorem closure_subtype_preimage_eq_top {K : Subgroup G} {P : Set G}
    (hP : Subgroup.closure P = K) :
    Subgroup.closure ((K.subtype ⁻¹' P : Set K)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : G) ∈ Subgroup.closure P := hP ▸ x.2
  suffices h : ∀ g ∈ Subgroup.closure P, ∃ hg : g ∈ K, (⟨g, hg⟩ : K) ∈
      Subgroup.closure ((K.subtype ⁻¹' P : Set K)) from by
    obtain ⟨_, h2⟩ := h _ hx
    exact h2
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨hP ▸ Subgroup.subset_closure hx, Subgroup.subset_closure hx⟩
  | one => exact ⟨one_mem _, one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨hxK, hx'⟩ := hx
    obtain ⟨hyK, hy'⟩ := hy
    exact ⟨mul_mem hxK hyK, mul_mem hx' hy'⟩
  | inv x _ hx =>
    obtain ⟨hxK, hx'⟩ := hx
    exact ⟨inv_mem hxK, inv_mem hx'⟩

/-- **Schreier's lemma and an isomorphism** (used in the proof of Proposition 6.11). -/
theorem exists_mem_pow_of_index {S₀ : Set G} (h₀ : IsSymmGen S₀) (K : Subgroup G)
    [K.FiniteIndex] (e : L ≃* K) (M : ℝ)
    (hM : ∀ T : Set L, IsSymmGen T → (cayleyDiam L T : ℝ) ≤ M) :
    ∀ x ∈ K, ∃ d : ℕ, (d : ℝ) ≤ ((2 * K.index - 1 : ℕ) : ℝ) * M ∧ x ∈ S₀ ^ d := by
  intro x hx
  set m₀ := 2 * K.index - 1 with hm₀
  set T : Set L := {y | ((e y : K) : G) ∈ S₀ ^ m₀} with hT
  have hschreier := Subgroup.closure_inter_pow_eq h₀ K
  have hT' : IsSymmGen T := by
    refine ⟨?_, ?_, ?_⟩
    · change ((e 1 : K) : G) ∈ S₀ ^ m₀
      rw [map_one]
      exact Set.one_mem_pow h₀.one_mem
    · ext y
      constructor
      · intro hy
        have hy' : y⁻¹ ∈ T := hy
        have : ((e y⁻¹ : K) : G) ∈ S₀ ^ m₀ := hy'
        rw [map_inv, Subgroup.coe_inv] at this
        have h2 := h₀.inv_mem_pow this
        rw [inv_inv] at h2
        exact h2
      · intro hy
        have : ((e y : K) : G) ∈ S₀ ^ m₀ := hy
        change ((e y⁻¹ : K) : G) ∈ S₀ ^ m₀
        rw [map_inv, Subgroup.coe_inv]
        exact h₀.inv_mem_pow this
    · have h1 : Subgroup.closure (K.subtype ⁻¹' ((K : Set G) ∩ S₀ ^ m₀)) = ⊤ :=
        closure_subtype_preimage_eq_top hschreier
      have h2 : e.symm '' (K.subtype ⁻¹' ((K : Set G) ∩ S₀ ^ m₀)) = T := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Subgroup.coe_subtype, Set.mem_inter_iff,
          SetLike.mem_coe, hT, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, ⟨_, hz⟩, rfl⟩
          simpa using hz
        · intro hy
          exact ⟨e y, ⟨(e y).2, hy⟩, by simp⟩
      have h3 := MonoidHom.map_closure e.symm.toMonoidHom (K.subtype ⁻¹' ((K : Set G) ∩ S₀ ^ m₀))
      rw [h1, Subgroup.map_top_of_surjective _ e.symm.surjective] at h3
      rw [← h2]
      exact h3.symm
  set d := cayleyDiam L T with hd
  have hmem : e.symm ⟨x, hx⟩ ∈ T ^ d := by
    rw [hT'.pow_cayleyDiam]
    trivial
  have himg : ((e (e.symm ⟨x, hx⟩) : K) : G) ∈ (S₀ ^ m₀) ^ d := by
    have hφ : ∀ y ∈ T ^ d, ((e y : K) : G) ∈ (S₀ ^ m₀) ^ d := by
      intro y hy
      have h3 := Set.mem_image_of_mem ((K.subtype.comp e.toMonoidHom : L →* G)) hy
      rw [Set.image_pow] at h3
      refine Set.pow_subset_pow_left ?_ h3
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    exact hφ _ hmem
  refine ⟨m₀ * d, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hM T hT') (Nat.cast_nonneg _)
  · rw [pow_mul]
    simpa using himg

end Index
