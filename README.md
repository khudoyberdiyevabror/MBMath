# MBLean: Lean verification of “Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions”

This repository accompanies the paper

> I. Kaygorodov, A. Khudoyberdiyev, R. Yusupov, *Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions*.

It contains the evidence for 61 results of the paper. All of the evidence is in the [Lean 4](https://lean-lang.org) proof assistant, where a small trusted program, the kernel, checks every step of every proof. No other software and no informal argument is used as evidence.

- **58** proved in Lean;
- **3** proved in Lean from results of other papers, which are listed below and which Lean has not proved.

## Where to find each result

### Introduction

| Result | What it says | Status | Lean theorem |
|---|---|---|---|
| Theorem A | Classification and count of the two-dimensional algebras with a multiplicative basis, and comparison with the Kaygorodov–Volkov list. | Proved in Lean from cited results | `MBLean.thmA.conditional` in [MBLean/T33.lean](MBLean/T33.lean) |
| Theorem B (A) | Every $n$-dimensional algebra of type $(m_1,\dots,m_k)$, $m_s\ge2$, is a subalgebra of an $n^2$-dimensional one with a multiplicative basis. | Proved in Lean | `MBLean.thmB_a.proved` in [MBLean/S7.lean](MBLean/S7.lean) |
| Theorem B (B) | $N_\tau(2)=3$ if at most one $m_s$ equals $2$, and $N_\tau(2)=4$ otherwise. | Proved in Lean | `MBLean.thmB_b.proved` in [MBLean/T33.lean](MBLean/T33.lean) |
| Text after Theorem A | Up to interchanging the two basis vectors there are $44$ non-zero types. | Proved in Lean | `MBLean.txt_44.proved` in [MBLean/S8.lean](MBLean/S8.lean) |

### 1. Two-dimensional algebras

| Result | What it says | Status | Lean theorem |
|---|---|---|---|
| Theorem 2 | Every multiplicative basis of an $n$-ary algebra, $n\ge2$, can be rescaled to a canonical one. | Proved in Lean | `MBLean.thm_2.proved` in [MBLean/S6.lean](MBLean/S6.lean) |
| Remark 3 | If $A^2=0$ every basis is multiplicative, and such an algebra is unique up to isomorphism. | Proved in Lean | `MBLean.rem_3.proved` in [MBLean/S1.lean](MBLean/S1.lean) |
| Text before Remark 3 | Of the $81$ maps $\tau$, $50$ take both values, $8$ of these are symmetric, giving $29$ types with $A^2=A$. | Proved in Lean | `MBLean.txt_types.proved` in [MBLean/S8.lean](MBLean/S8.lean) |
| Theorem 4 | The pairs (algebra, multiplicative basis) with $A^2\ne0$ are classified by the rows of Table 1. | Proved in Lean | `MBLean.thm_4.proved` in [MBLean/T11.lean](MBLean/T11.lean) |
| Corollary 5 | The list $\mathcal B$ ($3$ algebras, $6$ one- and $10$ two-parameter families) is complete and no row can be omitted. | Proved in Lean | `MBLean.cor_5.proved` in [MBLean/T13.lean](MBLean/T13.lean) |
| Corollary 5 (a) | The coincidences of rows of Table 1 at zero values of the parameters. | Proved in Lean | `MBLean.cor_5a.proved` in [MBLean/S1.lean](MBLean/S1.lean) |
| Corollary 5 (b) | The isomorphisms between rows of Table 1, e.g. $A_{03}\cong A_{19}^{-1,1}$, $A_{16}^{\alpha,\beta}\cong A_{17}^{p,0}$. | Proved in Lean | `MBLean.cor_5b.proved` in [MBLean/S1.lean](MBLean/S1.lean) |
| Proposition 6 | Algebras with a multiplicative basis form a subset of dimension $6$ of $\mathbb C^8$ (commutative ones: $5$ of $6$). | Proved in Lean | `MBLean.prop_6.proved` in [MBLean/T22.lean](MBLean/T22.lean) |
| Remark 7 (associative rows) | Exactly which rows of Table 1 are associative. | Proved in Lean | `MBLean.rem_7a.proved` in [MBLean/S1c.lean](MBLean/S1c.lean) |
| Remark 7 (associative classes) | These form six isomorphism classes, which with the zero algebra are all two-dimensional associative algebras. | Proved in Lean | `MBLean.rem_7d.proved` in [MBLean/T17.lean](MBLean/T17.lean) |
| Remark 7 (commutative rows) | Exactly which rows of Table 1 are commutative. | Proved in Lean | `MBLean.rem_7b.proved` in [MBLean/S1c.lean](MBLean/S1c.lean) |
| Remark 7 (anticommutative rows) | Among the rows of Table 1 only $A_{02}^{-1}$ is anticommutative. | Proved in Lean | `MBLean.rem_7c.proved` in [MBLean/S1c.lean](MBLean/S1c.lean) |
| Proposition 8 | $N(A)\in\{0,1,2,3,4,\infty\}$, all values occur, and $N(A)$ for every row of Table 1. | Proved in Lean | `MBLean.prop_8.proved` in [MBLean/T15.lean](MBLean/T15.lean) |
| Proposition 8 (bases, $N=4,3$) | The bases listed for $N(A)=4$ and $N(A)=3$ are multiplicative. | Proved in Lean | `MBLean.prop_8a.proved` in [MBLean/S1b.lean](MBLean/S1b.lean) |
| Proposition 8 (bases, $N=2$) | The second bases listed for $N(A)=2$ are multiplicative. | Proved in Lean | `MBLean.prop_8b.proved` in [MBLean/S1e.lean](MBLean/S1e.lean) |
| Theorem 9 | The algebras with a strictly ($9$) and an almost strictly ($22$) multiplicative basis. | Proved in Lean | `MBLean.thm_9.proved` in [MBLean/T16.lean](MBLean/T16.lean) |
| Proposition 10 | In dimension two a quasi-multiplicative basis exists if and only if a multiplicative one does. | Proved in Lean | `MBLean.prop_10.proved` in [MBLean/T19.lean](MBLean/T19.lean) |
| Example 11 | A three-dimensional algebra with a quasi-multiplicative but no multiplicative basis. | Proved in Lean | `MBLean.ex_11.proved` in [MBLean/S4.lean](MBLean/S4.lean) |
| Remark 12 | For every $n\ge3$ an $n$-dimensional algebra with a quasi-multiplicative but no multiplicative basis. | Proved in Lean | `MBLean.rem_12.proved` in [MBLean/T18.lean](MBLean/T18.lean) |
| Example 13 | A three-dimensional Lie algebra without a quasi-multiplicative basis. | Proved in Lean | `MBLean.ex_13.proved` in [MBLean/T19.lean](MBLean/T19.lean) |
| Theorem 14 | Each row of Table 1 is isomorphic to exactly one algebra of the Kaygorodov–Volkov list. | Proved in Lean from cited results | `MBLean.thm_14.conditional` in [MBLean/T20.lean](MBLean/T20.lean) |
| Corollary 15 | The algebras of the Kaygorodov–Volkov list without a multiplicative basis, class by class. | Proved in Lean from cited results | `MBLean.cor_15.conditional` in [MBLean/T21.lean](MBLean/T21.lean) |
| Proposition 16 | Degenerations do not preserve the existence of a multiplicative basis, in either direction. | Proved in Lean | `MBLean.prop_16.proved` in [MBLean/S1.lean](MBLean/S1.lean) |

### 2. Embeddings

| Result | What it says | Status | Lean theorem |
|---|---|---|---|
| Theorem 17 | Every $n$-dimensional algebra of type $(m_1,\dots,m_k)$, $m_s\ge2$, embeds in an $n^2$-dimensional one with a multiplicative basis. | Proved in Lean | `MBLean.thm_17.proved` in [MBLean/S7.lean](MBLean/S7.lean) |
| Remark 18 | The magma structure of the basis in Theorem 17; $n^2$ cannot be replaced by $n$. | Proved in Lean | `MBLean.rem_18.proved` in [MBLean/T4.lean](MBLean/T4.lean) |
| Remark 19 | The hypothesis $m_s\ge2$ cannot be dropped: a unary Jordan block embeds in no algebra with a multiplicative basis. | Proved in Lean | `MBLean.rem_19.proved` in [MBLean/T1.lean](MBLean/T1.lean) |
| Lemma 20 | Criterion for embedding in terms of linear forms $\varphi_l$ and labellings $\kappa_s$. | Proved in Lean | `MBLean.lem_20.proved` in [MBLean/T3.lean](MBLean/T3.lean) |
| Lemma 21 | Some two-dimensional algebra of type $\tau$ has no multiplicative basis, so $N_\tau(2)\ge3$. | Proved in Lean | `MBLean.lem_21.proved` in [MBLean/T4.lean](MBLean/T4.lean) |
| Lemma 22 | For $m\ge3$ there are disjoint $G_1,G_2,G_3\subseteq\{1,2,3\}^m$ each giving a spanning set of $(A^*)^{\otimes m}$. | Proved in Lean | `MBLean.lem_22.proved` in [MBLean/T5.lean](MBLean/T5.lean) |
| Proposition 23 | $N_\tau(2)=3$ if all $m_s\ge3$. | Proved in Lean | `MBLean.prop_23.proved` in [MBLean/T6.lean](MBLean/T6.lean) |
| Lemma 24 | In cases (A)–(E) explicit embeddings into three-dimensional algebras with a multiplicative basis. | Proved in Lean | `MBLean.lem_24.proved` in [MBLean/S2.lean](MBLean/S2.lean) |
| Lemma 25 | Every two-dimensional algebra has a multiplicative basis or satisfies one of (A)–(E), or its opposite does. | Proved in Lean | `MBLean.lem_25.proved` in [MBLean/T7.lean](MBLean/T7.lean) |
| Corollary 26 | Every two-dimensional algebra has a frame of type (I). | Proved in Lean | `MBLean.cor_26.proved` in [MBLean/T8.lean](MBLean/T8.lean) |
| Theorem 27 | If at most one $m_s=2$, then $N_\tau(2)=3$; in particular $N(2)=3$. | Proved in Lean | `MBLean.thm_27.proved` in [MBLean/T9.lean](MBLean/T9.lean) |
| Lemma 28 | $\dim L(\Phi,\kappa)\le5$ for frames of types (I), (II) and $\le4$ for type (III). | Proved in Lean | `MBLean.lem_28.proved` in [MBLean/T23.lean](MBLean/T23.lean) |
| Theorem 29 | If $b\ge2$ the embeddable algebras form a subset of dimension $\le D-3b+3$, and $N_\tau(2)=4$. | Proved in Lean | `MBLean.thm_29.proved` in [MBLean/T27.lean](MBLean/T27.lean) |

### Open questions

| Result | What it says | Status | Lean theorem |
|---|---|---|---|
| Proposition 33 | $N(n)^2+(n-1)N(n)\ge n^3$. | Proved in Lean | `MBLean.prop_33.proved` in [MBLean/T33.lean](MBLean/T33.lean) |
| Proposition 34 | $A\oplus D$ has a quasi-multiplicative basis; $N(n-1)\le N_{\rm qm}(n)\le N(n)$; small values of $N_q$, $N_{\rm qm}$. | Proved in Lean | `MBLean.prop_34.proved` in [MBLean/T29.lean](MBLean/T29.lean) |
| Corollary 35 | $N_{\rm qm}(3)\ge4$, via an explicit four-dimensional algebra with a multiplicative basis. | Proved in Lean | `MBLean.cor_35.proved` in [MBLean/S5.lean](MBLean/S5.lean) |
| Corollary 36 | $N_{\rm qm}(n)\ge(n-1)^{3/2}-\frac{n-2}{2}$ for $n\ge3$. | Proved in Lean | `MBLean.cor_36.proved` in [MBLean/T29.lean](MBLean/T29.lean) |
| Proposition 37 | Dimension bounds $2n^2-n$, $\frac{3n^2-n}{2}$, $\frac{3n(n-1)}{2}$ for algebras with a multiplicative basis. | Proved in Lean | `MBLean.prop_37.proved` in [MBLean/T30.lean](MBLean/T30.lean) |
| Proposition 38 | $M(n)<\infty$ and $M(n)\ge N(\mathbb C^n)$. | Proved in Lean | `MBLean.prop_38.proved` in [MBLean/T32.lean](MBLean/T32.lean) |
| Remark 39 | $\mathbb C\oplus D\cong A_{12}^{0,0}$ has infinitely many multiplicative bases although $N(\mathbb C)=1$. | Proved in Lean | `MBLean.rem_39.proved` in [MBLean/T1.lean](MBLean/T1.lean) |
| Proposition 40 (A) | $N(\mathbb C^n)\ge n!$. | Proved in Lean | `MBLean.prop_40a.proved` in [MBLean/T1.lean](MBLean/T1.lean) |
| Proposition 40 (B) | $N(\mathbb C^3)=32$. | Proved in Lean | `MBLean.prop_40b.proved` in [MBLean/T31.lean](MBLean/T31.lean) |
| Proposition 41 (structure) | The lines of a multiplicative basis of $\mathbb C^n$ with $0$ form a semilattice of abelian groups. | Proved in Lean | `MBLean.prop_41a.proved` in [MBLean/T33.lean](MBLean/T33.lean) |
| Proposition 41 (converse) | An isomorphism of a twisted contracted semigroup algebra onto $\mathbb C^n$ gives a multiplicative basis. | Proved in Lean | `MBLean.prop_41b.proved` in [MBLean/T33.lean](MBLean/T33.lean) |
| Proposition 41 (orbit formula) | The bases obtained from a fixed basis by permuting coordinates have its type and form $n!/ \| \mathrm{Aut}_\ell \| $ classes. | Proved in Lean | `MBLean.prop_41c.proved` in [MBLean/T34.lean](MBLean/T34.lean) |
| Proposition 41 (values) | $N(\mathbb C)=1$, $N(\mathbb C^2)=4$, $N(\mathbb C^3)=32$. | Proved in Lean | `MBLean.prop_41d.proved` in [MBLean/T33.lean](MBLean/T33.lean) |
| Proposition 41 (value for $n=4$) | $N(\mathbb C^4)=444$. | Proved in Lean | `MBLean.prop_41e.proved` in [MBLean/T35.lean](MBLean/T35.lean) |
| Proposition 43 (A) | The characteristic polynomial of $T^{s,r}_{e_i}$ is $x^m\prod_c(x^{k_c}-\mu_c)$. | Proved in Lean | `MBLean.prop_43a.proved` in [MBLean/T1.lean](MBLean/T1.lean) |
| Proposition 43 (B) | $T^{s,r}_{e_i}$ has no Jordan block of size $\ge2$ with a non-zero eigenvalue. | Proved in Lean | `MBLean.prop_43b.proved` in [MBLean/S3.lean](MBLean/S3.lean) |
| Corollary 44 | If $S(A)$ lies in a proper subspace, then $A$ has no multiplicative basis. | Proved in Lean | `MBLean.cor_44.proved` in [MBLean/S3.lean](MBLean/S3.lean) |
| Example 46 | In $A_1(1)$ the set $S(A)$ is the line $\langle e_2\rangle$, so there is no multiplicative basis. | Proved in Lean | `MBLean.ex_46.proved` in [MBLean/S4.lean](MBLean/S4.lean) |
| Example 47 | The ternary operation $(xy)z$ on $A_1(1)$ has $S(A)=\langle e_2\rangle$ and no multiplicative basis. | Proved in Lean | `MBLean.ex_47.proved` in [MBLean/S4.lean](MBLean/S4.lean) |
| Text after Example 47 | For $E_4$, $L_x$ and $R_x$ are diagonalizable at $x=e_1+e_2$, $e_1+2e_2$, yet $E_4$ has no multiplicative basis. | Proved in Lean | `MBLean.txt_E4.proved` in [MBLean/S1d.lean](MBLean/S1d.lean) |
| Proposition 48 | If $A^2=A$ or $\dim A\le2$, and $A\oplus D$ has a multiplicative basis, then so has $A$. | Proved in Lean | `MBLean.prop_48.proved` in [MBLean/T2.lean](MBLean/T2.lean) |

For a result with id `x`, the statement is `MBLean.x.Claim`, with the text of the paper above it. The theorem `MBLean.x.proved` proves exactly that statement. `MBLean.x.nonvacuous` shows that its hypotheses can be satisfied, where that is not obvious.

## Results taken from other papers

Lean uses these as explicit hypotheses, never as axioms.

- **Theorem A** assumes `MBLean.thmA.Cited`: Kaygorodov–Volkov, Theorem 3.
- **Theorem 14** assumes `MBLean.thm_14.Cited`: Kaygorodov–Volkov, Theorem 3.
- **Corollary 15** assumes `MBLean.cor_15.Cited`: Kaygorodov–Volkov, Theorem 3.

## Check it yourself

You need [elan](https://github.com/leanprover/elan) (the Lean installer) and git, and about 8 GB of disk space for Mathlib.

```bash
git clone https://github.com/khudoyberdiyevabror/MBMath.git
cd MBMath
lake exe cache get            # downloads the prebuilt Mathlib
lake build                    # checks every proof
lean --run leanonly.lean verify --allow-conditional
lake env lean Audit.lean      # plain Lean: the axioms behind each theorem
```

`leanonly.lean` confirms that each theorem proves exactly its claim and that it uses no axioms beyond Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`), so no `sorry` and no `native_decide`. It then replays all proofs through the kernel and writes `report.html`.

On Windows, use a folder with a short path, and run `lake build` again if it stops with `failed to read file`.

Reference run by the author (full output in `verification_log.txt`):

- lake build with Lean 4.37.0: passed
- leanchecker, kernel replay of the compiled files: passed
- con-leche, an independent kernel, on every theorem used as evidence: passed

Lean does not check that a formal statement means the same as the sentence in the paper. To judge that, compare the statements with the paper texts above them; the author has approved each of them.

## Contents

| File | Purpose |
|---|---|
| `MBLean.lean`, `MBLean/` | statements and proofs (60 files, 14047 lines) |
| `results.txt` | the list of results that are checked |
| `signoff.txt` | fingerprints of the approved statements; a changed statement fails the check |
| `leanonly.lean` | the checker, written in Lean |
| `Audit.lean`, `axioms_audit.txt` | axioms of every theorem, and the expected output |
| `verification_log.txt` | output of the author's run |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | exact versions |

## How to cite

Please cite the paper, and this repository as the source of the verification:

```bibtex
@misc{MBLean,
  author       = {I. Kaygorodov and A. Khudoyberdiyev and R. Yusupov},
  title        = {{MBLean}: {L}ean~4 verification of the results of ``Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions''},
  version      = {1.0},
  howpublished = {\url{https://github.com/khudoyberdiyevabror/MBMath/tree/v1.0}}
}
```

## License

See [LICENSE](LICENSE).
