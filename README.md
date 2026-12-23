# Diameter of SL_n(F_q) with generating sets containing an element of bounded support

This is a Lean 4 formalisation of the paper *Diameter of SL_n(F_q) with generating sets containing an
element of bounded support* by Urban Jezernik and Matevž Miščič.

Let `A` be a symmetric generating set of `SL_n(F_q)` that contains a nonidentity element `h` of
support at most `s`, that is, with `rank(h - 1) ≤ s`. The main theorem says that every element of
`SL_n(F_q)` is a product of at most `(n log q)^C(s)` elements of `A`, where `C(s)` depends only on
`s`.

The formalisation was carried out by Claude (Anthropic).

## Main theorems

All of these are stated in [`DiameterSLn/MainTheorems.lean`](DiameterSLn/MainTheorems.lean), in the
namespace `DiameterSLn`.

| Paper | Content | Lean | Assumes |
|---|---|---|---|
| Theorem 1.3 | all fields, `C(s) = exp(exp(O(s^10 log s)))` | `main_theorem` | – |
| | prime fields, `C(s) = exp(O(s log s))` | `main_theorem_prime` | Collins, Guralnick |
| Theorem 1.4 | small fields, `n^O(q s^2)` | `small_fields` | – |
| Theorem 1.5 | large fields | `large_fields` | – |
| | large prime fields | `large_fields_prime` | Collins, Guralnick |
| Theorem 1.6 | elements of order divisible by `p` | `order_divisible_by_p` | Guralnick |
| Remark 6.12 | support defined by eigenspaces, all fields | `main_theorem_eigenspace` | – |
| | the same, prime fields | `main_theorem_eigenspace_prime` | Collins, Guralnick |

The last column lists the results from the literature that are not proved here. They appear as
explicit hypotheses in the Lean statements and are defined in
[`External/Statements/Nori.lean`](DiameterSLn/External/Statements/Nori.lean):

* `CollinsThm`: Collins, *On Jordan's theorem for complex linear groups*, the value of the constant in
  Jordan's theorem;
* `GuralnickThm`: Guralnick, *Small representations are completely reducible*, Theorem D
  (Theorem 5.3 in the paper).

## Structure

* [`DiameterSLn/MainTheorems.lean`](DiameterSLn/MainTheorems.lean): the final statements.
* [`DiameterSLn/AxiomCheck.lean`](DiameterSLn/AxiomCheck.lean): checks that the main theorems use only
  the standard axioms of Lean.
* [`DiameterSLn/Paper/`](DiameterSLn/Paper): the content of the paper.
* [`DiameterSLn/External/`](DiameterSLn/External): results from the literature that the paper uses.

### The paper

The files below are in `DiameterSLn/Paper/`.

| Paper | Lean | File |
|---|---|---|
| Diameter, support | `cayleyDiam`, `Matrix.supp` | `Basic.lean` |
| Lemmas 2.1–2.4, escape | `exists_mem_pow_eval_ne_zero` and others | `Escape.lean` |
| Lemmas 3.1–3.4, the Gram matrix | `gram_mul`, `gram_isUnit_iff`, `gramUnit`, `gram_group` | `Gram.lean` |
| Lemma 4.1, the commutator trick | `exists_isTransvection_commutator` | `SmallFields.lean` |
| Proposition 4.5 | `exists_mem_pow_isTransvection` | `SmallFields.lean` |
| Proposition 5.5, full triples | `IsFull.blockGroup_eq_top` | `Full.lean` |
| Proposition 5.9, the certificate | `isUniformlyCertified_isFull` | `FullCertificate.lean` |
| Lemma 5.12, the witness | `exists_isWitness_isFull` | `GerhardtWitness.lean` |
| Corollary 5.16 | `exists_isWitness_mem_pow` | `Descent.lean` |
| Proposition 5.18 | `exists_mem_pow_isTransvection_of_large_prime` | `ShortTransvection.lean` |
| Corollary 6.3 | `exists_conj_contains` | `Sandwich.lean` |
| Proposition 6.7, the certificate | `isUniformlyCertified_isStronglyFull` | `StrongCertificate.lean` |
| Proposition 6.9, the witness | `exists_isWitness_mem_pow_isStronglyFull` | `WitnessQ.lean` |
| Proposition 6.11 | `exists_mem_pow_isTransvection_of_large_field` | `TransvectionQ.lean` |

### Results from the literature

These are proved in the form in which the paper needs them. The folders below are in
`DiameterSLn/External/`.

| Paper | Result | Lean | Folder |
|---|---|---|---|
| Theorem 1.2 | Halasi, Garonzi–Halasi–Somlai, Eberhard | `halasiThm` | `Halasi` |
| Theorem 5.1 | Nori, Theorem C | `noriThmC` | `Nori` |
| Theorem 5.11 | Gerhardt | `exists_conj_isZariskiDense` | `Gerhardt` |
| Theorem 5.17 | Bajpai–Dona–Helfgott, prime fields | `boundedRankThm` | `BoundedRankPrime` |
| Theorem 6.1 | Larsen–Pink, Bajpai–Dona | `bajpaiDonaThm` | `BajpaiDona` |
| Lemma 6.2 | Steinberg | `steinbergThm` | `Steinberg` |
| Theorem 6.10 | Bajpai–Dona–Helfgott, all fields | `boundedRankSLThm`, `boundedRankSUThm` | `BoundedRank` |
| Lemma 6.4 | Heintz | `heintzThm` | `BoundedRank/AlgebraicGeometry` |

The proofs in this formalisation sometimes deviate from the proofs in the literature.

## Building

With [Lean](https://lean-lang.org/install/) installed, run

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib. On GitHub, the build is started by hand: *Actions* >
*Build* > *Run workflow*.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
