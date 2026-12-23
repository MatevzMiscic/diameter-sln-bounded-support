import DiameterSLn.External.BoundedRankPrime.StrongEscape

/-!
# [BDH21] Corollary 3.3: escape

BDH.

## Proof

Proof: by Prop 3.2 there are `a₀, …, a_m ∈ A^k` with `Z = ⋂ aᵢ · V` `G`-invariant; a point
`x` with `G x ⊄ V` is not in `Z ⊆ V`, so `x ∉ aᵢ · V`, i.e. `aᵢ⁻¹ x ∉ V`, for some `i`. Since
`aᵢ⁻¹ ∈ (A⁻¹)^k`, Prop 3.2 is applied to `A⁻¹` (which contains `1` and generates `G`), so that
the escaping elements lie in `((A⁻¹)^k)⁻¹ = A^k`. The tuple does not depend on `x`
(`exists_escape_tuple`); Cor 3.5 uses this uniformity.
-/

open scoped Pointwise

namespace BDH21

open BDH MvPolynomial

variable {L : Type} [Field L]

open StrongEscapeAux in
/-- Cor 3.3 with a tuple independent of the point: there are `c₀, …, c_m ∈ A^k`
(`m = k = escM d D`) such that every `x` whose orbit leaves `V` has `cᵢ · x ∉ V` for some `i`. -/
theorem exists_escape_tuple (hT : TextbookFacts) [IsAlgClosed L] {ι G : Type} [Fintype ι]
    [Group G] (ρ : LinAct G ι L) {A : Set G} (hA1 : 1 ∈ A) (hgen : Subgroup.closure A = ⊤)
    {V : Set (ι → L)} (hV : IsZariskiClosed V) {d D : ℕ} (hD : 1 ≤ D)
    (hd : vdim V ≤ d) (hdeg : varietyDegree V ≤ D) :
    ∃ c : Fin (escM d D + 1) → G, (∀ i, c i ∈ A ^ escM d D) ∧
      ∀ x : ι → L, (∃ y : G, ρ y x ∉ V) → ∃ i, ρ (c i) x ∉ V := by
  have hA1' : (1 : G) ∈ A⁻¹ := by simpa using hA1
  have hgen' : Subgroup.closure A⁻¹ = ⊤ := by rw [Subgroup.closure_inv, hgen]
  obtain ⟨a, ha0, haA, hinv⟩ := exists_invariant_inter hT ρ hA1' hgen' hV hD hd hdeg
  refine ⟨fun i => (a i)⁻¹, fun i => ?_, fun x ⟨y, hy⟩ => ?_⟩
  · have := haA i
    rw [inv_pow] at this
    exact Set.mem_inv.1 this
  · by_contra hall
    push Not at hall
    have hxZ : x ∈ ⋂ i, translate ρ (a i) V := by
      refine Set.mem_iInter.2 fun i => ⟨ρ (a i)⁻¹ x, hall i, rho_apply_inv ρ (a i) x⟩
    have hyZ : ρ y x ∈ ⋂ i, translate ρ (a i) V := by
      rw [← hinv y]; exact ⟨x, hxZ, rfl⟩
    have h0 := Set.mem_iInter.1 hyZ 0
    rw [ha0, translate_one] at h0
    exact hy h0

/-- **Corollary 3.3** (BDH). If the orbit of `x` is not contained in `V` (closed, dimension `≤ d`,
degree `≤ D`), then `g · x ∉ V` for some `g ∈ A^k`, `k = escM d D`. (applying Prop 3.2 to `A⁻¹`
gives `A^k`.) -/
theorem exists_mem_pow_not_mem (hT : TextbookFacts) [IsAlgClosed L] {ι G : Type} [Fintype ι]
    [Group G] (ρ : LinAct G ι L) {A : Set G} (hA1 : 1 ∈ A) (hgen : Subgroup.closure A = ⊤)
    {V : Set (ι → L)} (hV : IsZariskiClosed V) {d D : ℕ} (hD : 1 ≤ D)
    (hd : vdim V ≤ d) (hdeg : varietyDegree V ≤ D) {x : ι → L} (hx : ∃ y : G, ρ y x ∉ V) :
    ∃ g ∈ A ^ escM d D, ρ g x ∉ V := by
  obtain ⟨c, hcA, hc⟩ := exists_escape_tuple hT ρ hA1 hgen hV hD hd hdeg
  obtain ⟨i, hi⟩ := hc x hx
  exact ⟨c i, hcA i, hi⟩

end BDH21
