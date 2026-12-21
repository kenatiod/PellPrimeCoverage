# Attribution and mathematical sources

## Responsibility and contributions

**Ken Clements** is the human author and responsible maintainer. He originated the research program on prime-complete consecutive products, directed the investigation of A141399 and the computational searches, selected the results for formalization and coordinated the review. The work was produced through sustained human–AI collaboration.

**ChatGPT (OpenAI, GPT-6)** assisted with mathematical arguments, formalized proofs in Lean, implemented the witness generators, assembled the comparison project, investigated compiler and verification failures, and drafted the publication files.

**Claude (Anthropic, including Opus 5.5)** assisted with the mathematics, reviewed the statements and proof sources, and independently recomputed finite arithmetic and character matrices. Claude recommended stating the two-adic index implication explicitly and separating the 54 unconditional parity cases from the other 53 odd-index exclusions. For v3 Claude proposed exposing the full primitive-prime assignment in the compared theorem. Claude checked the pre-port bundle. Claude also reviewed the publication edition at commit 0e429a2. After removing comments, module headers and visibility markers, Claude matched all 18 Lean files to the verified pre-port sources. Claude compared the documentation with that commit and checked the cited DOIs. Claude relied on the logs and did not build the project or run Comparator or the kernels. This was AI-assisted internal review. It does not constitute independent human peer review.

The [metadata](formalization.yaml) records Clements as author and maintainer and discloses the AI systems under automation and review. Priorities for the additional mathematical criteria have not been established. No endorsement by the cited authors or the registry is claimed.

## Classical results and adaptations

1. R. D. Carmichael, “On the Numerical Factors of the Arithmetic Forms αⁿ ± βⁿ,” *Annals of Mathematics*, second series, 15 (1913–1914), [30–48](https://doi.org/10.2307/1967797) and [49–70](https://doi.org/10.2307/1967798). We credit Carmichael for the primitive-divisor theorem. Our proof treats the Pell specialization with odd first coordinate, positive second coordinate and first coordinate greater than one. It proves existence at every index above one with an odd prime outside the parameter. The general Lucas-sequence theorem is outside the claim.
2. D. H. Lehmer, “[On a problem of Størmer](https://doi.org/10.1215/ijm/1256067456),” *Illinois Journal of Mathematics* 8 (1964), 57–79, Theorem 1. We credit Lehmer for the bounded Pell characterization of smooth neighbors. The proof uses the even parameter 2δ. Its bound is ⌊(P+1)/2⌋ even when P is below 5, where the classical maximum with 3 is larger.
3. Minoru Yabuta, “[A Simple Proof of Carmichael’s Theorem on Primitive Divisors](https://doi.org/10.1080/00150517.2001.12428701),” *The Fibonacci Quarterly* 39(5) (2001), 439–443, provides context for the classical theorem.
4. [OEIS A141399](https://oeis.org/A141399) supplies the motivating sequence. As every positive consecutive product is even, a consecutive segment of its prime divisors must begin with 2.

## Earlier work and tools

The [PrimeCompleteLean development](https://github.com/kenatiod/PrimeCompleteLean/tree/5cb0e3ede06ba622bd71c506cac5826425000e68/challenge) contains the preceding full proof assembly. This edition includes the Lean sources for the proofs and generated witnesses. Its module declarations and documentation adapt that snapshot for separate review. The character tests, parity analysis and finite demonstration are contributions of the Clements-led project. The [independent order classification](https://github.com/kenatiod/PrimeCompleteLean/blob/76f1e99fc9ad14f87866232191f4bea4fdb9dc0a/PrimeComplete/OEIS/A141399Kernel.lean) is outside this dependency tree.

The project uses Lean and Mathlib. The verification setup adapts [PrimeCompletePalomar](https://github.com/kenatiod/PrimeCompletePalomar) and the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). The source scanner and Comparator wrapper come from the former, and the metadata validator comes from the latter. We acknowledge their maintainers and those of Comparator, NanoDa and con-ron. The project is distributed under [Apache 2.0](LICENSE). Cited literature remains subject to its own terms.
