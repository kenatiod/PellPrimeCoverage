# Pell indices, smooth neighbors and prime coverage

**Ken Clements** · Lean 4 · [Abstract](ABSTRACT.md) · [Challenge](Challenge.lean) · [Proofs](Solution.lean) · [Attribution](ATTRIBUTION.md) · [Metadata](formalization.yaml)

The consecutive integers 80 and 81 have product $2^4 3^4 5$. Its prime divisors are exactly the first three primes. We call such a product *prime-complete* and call 80 the *start* of this pair of order three. The starts form [OEIS A141399](https://oeis.org/A141399).

What can we learn about a prospective pair before computing a large fundamental Pell unit? This project uses the primes that **must occur** in the pair to constrain which powers of that unit can work. In one example, a prime that must occur forces the index to be divisible by four, while none of the available primes can appear for the first time at index two. That contradiction rules out every positive index.

The package contains 14 general results, a finite enumeration and five theorems about the resulting families. The enumeration covers a restricted family at order 13. It illustrates the general results in a setting where a [separate classification](https://github.com/kenatiod/PrimeCompleteLean/blob/76f1e99fc9ad14f87866232191f4bea4fdb9dc0a/PrimeComplete/OEIS/A141399Kernel.lean) already rules out prime-complete pairs.

## From neighbors to a Pell index

For a positive start $m$, write $m(m+1)=Dz^2$ with $D$ squarefree. Then

$$
(2m+1)^2-D(2z)^2=1.
$$

Write $f^n=x_n+y_n\sqrt D$ for the power of a Pell unit. For the original squarefree parameter we take $f$ fundamental, and a pair at index $n$ has $x_n=2m+1$. For 80 and 81, $D=5$, and $(9+4\sqrt5)^2=161+72\sqrt5$. The successor 81 is a square.

Two requirements act in opposite directions. A positive integer is **S-smooth** if all its prime divisors belong to $S$. In the Pell tests we use **external smoothness** to require that every odd prime outside $D$ dividing $y_n$ belongs to an allowed set $Q$. **Coverage** requires every prime in $Q$ to divide $y_n$. For a prime-complete pair the primes dividing $D$ are already accounted for, and 2 divides every consecutive product. Thus the odd primes missing from $D$ are exactly the external primes we need.

## General theorems

All names below belong to `PrimeComplete.PalomarPell`. The [general proofs](PrimeComplete/Track2/General.lean) expose the results in the [independent statement file](Challenge.lean). The statements there use Mathlib and spell out support, coverage and divisibility.

### Primitive divisors and the bound on the index

* **`primitive`** specializes Carmichael's primitive-divisor theory. For any Pell unit with $x>1$, $y>0$ and odd $x$, at every $n>1$ an odd prime outside $D$ divides $y_n$ and none of $y_1,\ldots,y_{n-1}$. The base may itself be a power. The proof in [CarmichaelPell](PrimeComplete/Track2/CarmichaelPell.lean) reduces to squarefree indices. For a squarefree composite index, absence of a primitive divisor would bound a Möbius quotient above by $n$. A cyclotomic lower bound makes it strictly larger.
* **`smooth_neighbors_iff`** gives both directions of Lehmer's characterization. For a finite allowed set $S$ containing 2 and bounded by $P$, positive $S$-smooth neighbors correspond to fundamental Pell powers with parameter $2δ$, squarefree $S$-smooth $δ≠2$, $x_n=2m+1$, $|y_n|$ smooth and $1≤n≤⌊(P+1)/2⌋$. This formulation retains the half-order bound even for $P<5$. The [normalization](PrimeComplete/Track2/LehmerNormalization.lean) permits even $δ$, so this index can differ from the original squarefree index.
* **`rank_of_apparition`** characterizes a positive rank $r_q$ by $q∣y_j$ exactly when $r_q∣j$, including $j=0$. For an odd prime $q$ outside $D$, put $N_q=q-(D/q)$, where $(D/q)$ is the Legendre symbol. Then $r_q∣N_q/2$. This statement has no positivity or fundamentality requirement on the base.
* **`divisor_matching`** gives an injection from the divisors $d>1$ of a positive index $n$ into $Q$. Each image $q$ is an odd prime with $q∤D$, $q∣y_d$ and $q∤y_e$ for every $0<e<d$. Thus its rank is exactly $d$. The statement also gives $d∣N_q/2$. The set $Q$ may contain extra elements, even composites. To construct the injection, apply `primitive` at each $d$. Since $d∣n$, the chosen prime divides $y_n$ and external smoothness places it in $Q$. Distinct first occurrences force distinct primes.
* **`divisor_count`** gives $τ(n)-1≤|Q|$, with $τ$ the number of positive divisors. **`index_bound`** gives $n≤⌊(P+1)/2⌋$ when $n>1$ and $P$ bounds $Q$. These three matching and bound results use the base hypotheses of `primitive` and external smoothness. None needs coverage.

### Signs and parity

Write a split as $a u^2+1=b v^2$, with $D=ab$. The associated unit has coordinates $b v^2+a u^2$ and $2uv$.

* **`half_order`** raises this unit modulo an odd prime $q$ outside $D$ to the power $N_q/2$. In the quadratic algebra with $T^2=D$, the result is the scalar $(b/q)$, with second coordinate zero. Both signs are included.
* **`two_adic_index`** turns the negative sign into an index constraint. For nonnegative $a,b$, positive $x$, and $y=2uv$, if $(b/q)=-1$ and $q∣y_n$, then $2^{s+1}∣N_q$ implies $2^s∣n$.
* **`parity`** says that an odd index with odd $x_n$ forces odd base $x$. An even base giving a pair forces $n=2k$ and $m+1=x_k^2$.
* **`even_index_iff_square`** proves the converse as well for a fundamental unit of a squarefree parameter at a positive pair index. **`smooth_triple_iff`** reduces smoothness of $t^2-1,t^2$ for $t>1$ to smoothness of $t-1,t,t+1$.

### Simultaneous character constraints

* **`odd_index_characters`** requires the existence of a common nonzero binary vector for a fundamental unit of a product of distinct primes. It satisfies the rows at the parameter primes, with a zero row at 2, and the rows for all required external primes with $4∣N_q$. This uses coverage at an odd index with odd $x_n$.
* **`split_characters`** uses test primes $q≡1$ modulo 4. At primes dividing the predecessor we have $bv^2≡1$. At primes dividing the successor we have $(-a)u^2≡1$. Raising each congruence to $(q-1)/4$ constrains the parity of the prime exponents on the opposite side. Each side must use the same exponent vector at all its test primes. Test primes are disjoint from the support they test.
* **`row_obstruction`** uses disjoint sets of support primes and test primes, with each test prime congruent to 1 modulo 4. If the test rows sum to zero in every support column and to one in the target, no positive integer $v$ supported on the specified primes satisfies $cv^2≡1$ at every test prime. It imposes no upper bound on exponents.

## A worked exclusion

Take $D=8{,}254{,}436{,}190$ and $Q=\{29,31,41\}$. Since $D≡2\pmod 4$, the Pell equation forces $x_1$ to be odd. An even $x_1$ would require $Dy_1^2≡3\pmod 4$, which is impossible. This supplies the parity hypothesis for the primitive-divisor theorem.

The internal character matrix has a one-dimensional kernel over $\mathbb F_2$. The fundamental split requires a nonzero vector, so only one choice remains. Its entries select $b=5·7·11·13·37=185{,}185$. This fixes the character signs at 29 and 41.

The half-orders at 29, 31 and 41 are 14, 15 and 20, respectively. The positive sign at 29 makes its rank divide 7. The rank at 31 divides 15. The negative sign at 41 forces its rank to be a multiple of four, so coverage forces $4∣n$.

Since $2∣n$, a prime of rank two must be available by the primitive-divisor result. None of the three can serve. External smoothness leaves no other candidate. The [certificate](PrimeComplete/Track2/Order13Certificates.lean) is named `no_branch_signature_8254436190`.

## An exhaustive family at order 13

The [enumeration proof](PrimeComplete/Track2/Count.lean) concerns divisors $D$ of the primorial 41# = 304250263527210 missing at most three **odd** primes. Let $Q$ be the missing odd primes. Whether 2 divides $D$, together with $Q$, determines $D$ because the primorial is squarefree. Hence there are at most

$$
2\left(\binom{12}{0}+\binom{12}{1}+\binom{12}{2}+\binom{12}{3}\right)=598
$$

possibilities. The theorem **`enumeration`** checks the six literal lists, proves that their 598 first coordinates are distinct, and shows that they fill this bound. It proves the membership rule in both directions. The [family proofs](PrimeComplete/Track2/Families.lean) combine the individual branch certificates.

| List | Size | Theorem and meaning |
|---|---:|---|
| `allIndices` | 61 | `exclude_all` excludes every positive index under coverage and external smoothness. |
| `baselineOdd` | 139 | `exclude_baseline` excludes odd indices with odd $x_n$ and coverage. |
| `evenBase` | 54 | `even_base` forces even fundamental $x$ without any coverage or index assumption. |
| `additionalOdd` | 53 | `exclude_additional` excludes odd indices with odd $x_n$ and coverage. |
| `indexOne` | 18 | `exclude_index_one` excludes an odd fundamental $x$ with coverage and external smoothness. The proof handles the split and all prime assignments internally. |
| `remaining` | 273 | The enumeration includes these parameters. No index-one exclusion is asserted for this list. |

At index one a pair has odd fundamental $x=2m+1$. Thus the first five families exclude **325** parameters at that index. The residual 273 are a measure of the tests' reach. Membership supplies no evidence of a solution. The general problem of smooth fundamental units at index one and the general smooth-triple case remain open here. These theorems do not establish termination of A141399.

## Verification

Read the [Challenge](Challenge.lean) and [Comparator configuration](comparator.json) before the [Solution](Solution.lean). All proof sources, including the generated cases, are present in this project. The only deliberate proof holes are in Challenge. Comparator checks 20 theorem names and six definitions. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Use a clean checkout on Linux with Git, elan, Python 3.11 or later, Ruby and bubblewrap. The pinned toolchain is Lean v4.35.0-rc2, with Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From the project root run

```sh
bash scripts/verify.sh
```

The script checks the source layout, metadata, file hashes and statement inventory, builds the project, audits all 20 declarations, then invokes the bundled Comparator with Lean, NanoDa and con-ron. A host that disallows bubblewrap can still build the project and check the axiom reports. See [verification details](VERIFICATION.md) for separate commands, evidence and limitations.

## Sources and credits

The [attribution record](ATTRIBUTION.md) distinguishes the classical theorems, the project's adaptations and the earlier Lean work. Mathematical priority for the additional tests has not been established. The [metadata](formalization.yaml) gives the scope and provenance of each compared theorem. The repository is distributed under the [Apache License 2.0](LICENSE).
