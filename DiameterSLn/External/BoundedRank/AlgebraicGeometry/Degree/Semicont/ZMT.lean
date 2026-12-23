import Mathlib

/-!
# Zariski's main theorem at an isolated point of a finite fibre

* `BDH.exists_zmp_of_finite_primesOver`: if the primes of a finite type `R`-algebra `A` over a
  prime `p` of `R` all lie in a finite set of maximal ideals, then at each of them `A` is
  quasi-finite over `R`, and Zariski's main theorem (Mathlib,
  `Algebra.ZariskisMainProperty.of_finiteType`) gives `r ∉ P` integral over `R` with every
  `r ^ m x` integral.
-/

namespace BDH

/-- **Zariski's main theorem at a point of a finite fibre.** -/
theorem exists_zmp_of_finite_primesOver {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (p : Ideal R) (F : Set (Ideal A)) (hF : F.Finite)
    (hmax : ∀ P ∈ F, P.IsMaximal)
    (hover : ∀ Q : Ideal A, Q.IsPrime → Q.comap (algebraMap R A) = p → Q ∈ F)
    (P : Ideal A) [P.IsPrime] (hP : P.comap (algebraMap R A) = p) :
    ∃ r ∉ P, IsIntegral R r ∧ ∀ x, ∃ m : ℕ, IsIntegral R (r ^ m * x) := by
  let q : PrimeSpectrum A := ⟨P, inferInstance⟩
  have hopen : IsOpen (X := PrimeSpectrum.comap (algebraMap R A) ⁻¹'
      {q.comap (algebraMap R A)}) {⟨q, rfl⟩} := by
    rw [← isClosed_compl_iff]
    let G : Set (Ideal A) := F \ {P}
    have hG : G.Finite := hF.sdiff
    have hcl : ∀ P' ∈ G, IsClosed (X := PrimeSpectrum.comap (algebraMap R A) ⁻¹'
        {q.comap (algebraMap R A)}) {b | b.1.asIdeal = P'} := by
      intro P' hP'
      have hm := hmax P' hP'.1
      have : {b : (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {q.comap (algebraMap R A)}) |
          b.1.asIdeal = P'} = Subtype.val ⁻¹' {(⟨P', hm.isPrime⟩ : PrimeSpectrum A)} := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => PrimeSpectrum.ext h, fun h => by rw [h]⟩
      rw [this]
      exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm).preimage
        continuous_subtype_val
    convert hG.isClosed_biUnion hcl using 1
    ext b
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    have hb := b.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
    have hbF : b.1.asIdeal ∈ F := by
      refine hover _ b.1.isPrime ?_
      have := congrArg PrimeSpectrum.asIdeal hb
      simpa [q, hP] using this
    constructor
    · intro hne
      refine ⟨b.1.asIdeal, ⟨hbF, fun h => hne ?_⟩, rfl⟩
      exact Subtype.ext (PrimeSpectrum.ext h)
    · rintro ⟨P', ⟨_, hP'⟩, rfl⟩ h
      exact hP' (by rw [h]; rfl)
  have : Algebra.QuasiFiniteAt R P := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q hopen
  exact Algebra.zariskisMainProperty_iff.mp (Algebra.ZariskisMainProperty.of_finiteType P)

end BDH
