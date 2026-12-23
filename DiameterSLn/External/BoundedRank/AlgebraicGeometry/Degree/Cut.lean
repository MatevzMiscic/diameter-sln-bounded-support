import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Sections

/-!
# Cutting down to finitely many points (CUT, L2)

* `BDH.exists_hyperplanes_finite`: a closed set all of whose components have dimension `≤ s` meets
  some `s` affine hyperplanes through a given point, with independent normals, in a finite set.
* `BDH.exists_finite_nonempty_section`: a closed set of dimension `r` has a finite section by `r`
  independent affine equations through any of its points.
* `BDH.one_le_irredDegree`, `BDH.one_le_varietyDegree`: nonempty varieties have degree `≥ 1`.
-/

open MvPolynomial Module

namespace BDH

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- Finitely many nonzero vectors: some linear form is nonzero on all of them. -/
private theorem exists_linForm_ne_zero [Infinite K] {α : Type*} (s : Finset α) (v : α → ι → K)
    (hv : ∀ k ∈ s, v k ≠ 0) : ∃ a : ι → K, ∀ k ∈ s, ∑ j, a j * v k j ≠ 0 := by
  classical
  have hf : ∀ k ∈ s, (∑ j, C (v k j) * X j : MvPolynomial ι K) ≠ 0 := by
    intro k hk h
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 (hv k hk)
    have h1 : eval (Pi.single j₀ 1) (∑ j, C (v k j) * X j : MvPolynomial ι K) = v k j₀ := by
      simp [Pi.single_apply]
    rw [h, map_zero] at h1
    exact hj₀ h1.symm
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero s _ hf
  refine ⟨a, fun k hk => ?_⟩
  have := ha k hk
  simpa [mul_comm] using this

private theorem le_of_lt_add_one' {x : WithBot ℕ∞} {s : ℕ} (h : x < ((s + 1 : ℕ) : WithBot ℕ∞)) :
    x ≤ (s : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe v =>
    have h' : v < ((s + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
    have : v ≤ (s : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one] at h'
      exact Order.le_of_lt_add_one h'
    exact_mod_cast this

variable [IsAlgClosed K]

/-- CUT without independence of the normals. -/
private theorem exists_cut_aux (s : ℕ) : ∀ (Y : Set (ι → K)), IsZariskiClosed Y →
    (∀ C, IsIrredComponent C Y → vdim C ≤ s) → ∀ y : ι → K,
    ∃ M : Fin s → ι → K, (Y ∩ Esol M (fun i => ∑ j, M i j * y j)).Finite := by
  classical
  induction s with
  | zero =>
    intro Y hY hcomp y
    refine ⟨Fin.elim0, ?_⟩
    rw [Esol_zero, Set.inter_univ]
    exact finite_of_vdim_le_zero hY ((vdim_le_iff_components hY 0).2 (by exact_mod_cast hcomp))
  | succ s ih =>
    intro Y hY hcomp y
    set T := (finite_setOf_isIrredComponent hY).toFinset
    -- a point `≠ y` on each component not contained in `{y}`
    have hp : ∀ C ∈ T.filter (fun C => ∃ p ∈ C, p ≠ y), ∃ p ∈ C, p ≠ y := fun C hC =>
      (Finset.mem_filter.1 hC).2
    choose! p hpC hpy using hp
    obtain ⟨a, ha⟩ := exists_linForm_ne_zero (T.filter (fun C => ∃ p ∈ C, p ≠ y))
      (fun C => p C - y) (fun C hC => sub_ne_zero.2 (hpy C hC))
    set H := hyperplane a (∑ j, a j * y j)
    have hH : IsZariskiClosed H := by
      have : H = Esol (fun _ : Fin 1 => a) (fun _ => ∑ j, a j * y j) := by
        ext x; simp [H, hyperplane, Esol]
      rw [this]; exact isZariskiClosed_Esol _ _
    have hpH : ∀ C ∈ T.filter (fun C => ∃ p ∈ C, p ≠ y), p C ∉ H := by
      intro C hC hmem
      apply ha C hC
      simp only [H, hyperplane, Set.mem_ofPred_eq] at hmem
      simp [mul_sub, Finset.sum_sub_distrib, hmem]
    have hYH := isZariskiClosed_inter hY hH
    have hcomp' : ∀ D, IsIrredComponent D (Y ∩ H) → vdim D ≤ s := by
      intro D hD
      obtain ⟨C, hC, hDC⟩ := exists_isIrredComponent_superset hD.1
        (hD.2.1.trans Set.inter_subset_left)
      by_cases hCy : ∃ q ∈ C, q ≠ y
      · have hCT : C ∈ T.filter (fun C => ∃ p ∈ C, p ≠ y) :=
          Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hC, hCy⟩
        have hlt : vdim (C ∩ H) < vdim C := vdim_lt_of_ssubset hC.1
          (isZariskiClosed_inter hC.1.1 hH) Set.inter_subset_left
          (fun h => hpH C hCT ((Set.ext_iff.1 h (p C)).2 (hpC C hCT)).2)
        have hDle : vdim D ≤ vdim (C ∩ H) :=
          vdim_mono (Set.subset_inter hDC (hD.2.1.trans Set.inter_subset_right))
        exact le_of_lt_add_one' ((hDle.trans_lt hlt).trans_le (hcomp C hC))
      · push Not at hCy
        have : vdim D ≤ vdim ({y} : Set (ι → K)) := vdim_mono fun q hq => hCy q (hDC hq)
        rw [vdim_singleton] at this
        exact this.trans (by exact_mod_cast Nat.zero_le s)
    obtain ⟨M', hM'⟩ := ih (Y ∩ H) hYH hcomp' y
    refine ⟨Fin.cons a M', ?_⟩
    have he : (fun i => ∑ j, (Fin.cons a M' : Fin (s + 1) → ι → K) i j * y j) =
        Fin.cons (∑ j, a j * y j) (fun i => ∑ j, M' i j * y j) := by
      ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [he, Esol_cons, ← Set.inter_assoc]
    exact hM'

/-- Linear algebra: `s ≤ |ι|` vectors can be replaced by `s` independent vectors whose span
contains them. -/
private theorem exists_linearIndependent_span_ge {s : ℕ} (M : Fin s → ι → K)
    (hs : s ≤ Fintype.card ι) : ∃ N : Fin s → ι → K, LinearIndependent K N ∧
      ∀ U : Submodule K (ι → K), (∀ i, N i ∈ U) → ∀ i, M i ∈ U := by
  classical
  -- enlarge `span (range M)` to a subspace of dimension `s`
  have hext : ∀ d : ℕ, ∀ U : Submodule K (ι → K), finrank K U + d ≤ Fintype.card ι →
      ∃ U' : Submodule K (ι → K), U ≤ U' ∧ finrank K U' = finrank K U + d := by
    intro d
    induction d with
    | zero => exact fun U _ => ⟨U, le_rfl, rfl⟩
    | succ d ih =>
      intro U hU
      have hlt : U < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by
        rw [finrank_fintype_fun_eq_card]; omega)
      obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hlt
      have h1 := Submodule.finrank_sup_span_singleton (K := K) hv
      obtain ⟨U', hle, hU'⟩ := ih (U ⊔ K ∙ v) (by omega)
      exact ⟨U', le_sup_left.trans hle, by omega⟩
  set U₀ := Submodule.span K (Set.range M)
  have hU₀ : finrank K U₀ ≤ s := (finrank_range_le_card M).trans (Fintype.card_fin s).le
  obtain ⟨U', hle, hU'⟩ := hext (s - finrank K U₀) U₀ (by omega)
  have hU's : finrank K U' = s := by omega
  let b := Module.finBasisOfFinrankEq K U' hU's
  refine ⟨fun i => (b i : ι → K), b.linearIndependent.map' U'.subtype (Submodule.ker_subtype U'),
    fun U hU i => ?_⟩
  have hU'U : U' ≤ U := by
    intro u hu
    have h2 := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
    rw [Submodule.coe_sum] at h2
    change _ = u at h2
    rw [← h2]
    exact U.sum_mem fun i _ => by rw [Submodule.coe_smul]; exact U.smul_mem _ (hU i)
  exact hU'U (hle (Submodule.subset_span (Set.mem_range_self i)))

/-- **CUT.** A closed set `Y` all of whose components have dimension `≤ s ≤ |ι|` meets some `s`
affine hyperplanes through a given point `y`, with linearly independent normals, in a finite set.
(The hypothesis `s ≤ |ι|` is needed for the independence.) -/
theorem exists_hyperplanes_finite {Y : Set (ι → K)} {s : ℕ} (hY : IsZariskiClosed Y)
    (hs : s ≤ Fintype.card ι) (hcomp : ∀ C, IsIrredComponent C Y → vdim C ≤ s) (y : ι → K) :
    ∃ M : Fin s → ι → K, LinearIndependent K M ∧
      (Y ∩ Esol M (fun i => ∑ j, M i j * y j)).Finite := by
  obtain ⟨M₀, hM₀⟩ := exists_cut_aux s Y hY hcomp y
  obtain ⟨N, hN, hNM⟩ := exists_linearIndependent_span_ge M₀ hs
  refine ⟨N, hN, hM₀.subset (Set.inter_subset_inter_right _ fun x hx => ?_)⟩
  -- the forms vanishing on `x - y` form a subspace containing every `N i`, hence every `M₀ i`
  let U : Submodule K (ι → K) := LinearMap.ker
    ((LinearMap.proj (0 : Fin 1)).comp (esolLin (fun _ : Fin 1 => x - y)))
  have hmem : ∀ u : ι → K, u ∈ U ↔ ∑ j, u j * x j = ∑ j, u j * y j := by
    intro u
    simp only [U, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply, esolLin_apply,
      Pi.sub_apply]
    rw [← sub_eq_zero (a := ∑ j, u j * x j), ← Finset.sum_sub_distrib]
    have h3 : ∀ j, (x j - y j) * u j = u j * x j - u j * y j := fun j => by ring
    simp only [h3]
  intro i
  exact (hmem _).1 (hNM U (fun k => (hmem _).2 (hx k)) i)

/-- **L2.** A closed set of dimension `r` has a finite section by `r` independent affine equations
through any of its points. -/
theorem exists_finite_nonempty_section {C : Set (ι → K)} {r : ℕ} (hC : IsZariskiClosed C)
    (hr : vdim C = r) {y : ι → K} (hy : y ∈ C) :
    ∃ (M : Fin r → ι → K) (b : Fin r → K), LinearIndependent K M ∧
      (C ∩ Esol M b).Finite ∧ y ∈ C ∩ Esol M b := by
  obtain ⟨d, hd, hd'⟩ := exists_vdim_eq_nat ⟨y, hy⟩
  have hrn : r ≤ Fintype.card ι := by
    rw [hr] at hd'
    have : r = d := by exact_mod_cast hd'
    omega
  obtain ⟨M, hM, hfin⟩ := exists_hyperplanes_finite hC hrn
    (fun D hD => hr ▸ vdim_mono hD.2.1) y
  exact ⟨M, _, hM, hfin, hy, fun i => rfl⟩

/-- A nonempty set of dimension `r` (e.g. a nonempty irreducible variety) has degree `≥ 1`. -/
theorem one_le_irredDegree {C : Set (ι → K)} (hC : IsZariskiClosed C) (hne : C.Nonempty) :
    1 ≤ irredDegree C := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, -, hr⟩ := exists_vdim_eq_nat ⟨y, hy⟩
  obtain ⟨M, b, hM, hfin, hyE⟩ := exists_finite_nonempty_section hC hr hy
  exact (Set.one_le_encard_iff_nonempty.2 ⟨y, hyE⟩).trans (le_irredDegree_of_esol hr hM hfin)

/-- A nonempty closed set has degree `≥ 1`. -/
theorem one_le_varietyDegree {V : Set (ι → K)} (hV : IsZariskiClosed V) (hne : V.Nonempty) :
    1 ≤ varietyDegree V := by
  classical
  obtain ⟨x, hx⟩ := hne
  rw [eq_sUnion_isIrredComponent hV] at hx
  obtain ⟨C, hC, hxC⟩ := hx
  have hfin := finite_setOf_isIrredComponent hV
  rw [varietyDegree_eq_sum_components hV, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) ((Set.Finite.mem_toFinset _).2 hC))
  rw [varietyDegree_of_isIrreducibleVariety hC.1]
  exact one_le_irredDegree hC.1.1 ⟨x, hxC⟩

end BDH
