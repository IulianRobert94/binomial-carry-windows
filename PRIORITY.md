# Bibliographic and priority record

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
Search and formal audit completed on 26 December 2026 for this version.

## Statements

The paper concerns the minimum in [Erdős problem 684](https://www.erdosproblems.com/684). The claim is a pair of stronger bounds, with the largest possible order still open. In particular it is not a claim of having settled all of 684 or [1181](https://www.erdosproblems.com/1181).

| Result in this version | Comparison and scope |
|---|---|
| Theorem 1, lower bound | The constant 1 on Bae's scale improves the lower bound 1/2 in [Theorem 1.2 of v3](https://arxiv.org/pdf/2604.23784v3#page=2). The proof controls every prime up to a common cutoff using a deterministic rule on the first two base-p digits. |
| Theorem 1, upper bound | The uniform constant 3.695 improves the published comparison 24/(π²−6) from [Theorem 2.1](https://arxiv.org/pdf/2603.29961#page=2). The capacity inequality follows their method. The terminal quarter and the multiplicity levels are the changes. |
| Theorem 2 | Joint attainment, including short prime-power coverage and the bound in every column. [Bae's coefficient 1 for 457](https://github.com/jbaelaw/erdos457-lean/blob/dbc116badd4d387cc97faa6d612a3844b07250ba/paper/erdos457.tex) is prior work. There is no separate priority claim for the coefficient in 457. |
| Theorems 3, 7 and 8 | Consecutive rows, separation and counting bounds. Written proofs. The separation result uses [Granville and Ramaré, (5.1)](https://dms.umontreal.ca/~andrew/PDF/ramare.pdf#page=18) and the classical [Brun–Titchmarsh estimate](https://doi.org/10.1112/S0025579300004708). |

## What was checked

* Original threshold on [pp. 76–77 of Erdős (1979)](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=6), the [catalogue survey](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0684), [Bae's manuscript](https://arxiv.org/abs/2604.23784v3), [Alexeev et al.](https://arxiv.org/abs/2603.29961) and [Li on density-one behaviour](https://arxiv.org/abs/2606.08216). Li studies a different regime. The first-coefficient and upper-bound comparisons above concern the worst case.
* The Google DeepMind [684 statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/684.lean) and [457 statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/457.lean). The two definitions were compared directly. This repository proves existence of the crossing and uses the exact strict inequality. The new bounds are stronger than the two comparison statements in the 684 file.
* Searches among preprints and public code for variants of “Erdős 684”, “small-prime part”, “shifted carry”, “APSSV”, “6.20219”, “3.695”, “weighted upper bound”, “consecutive rows” and joint results on 457 and 684. These included [the EPAD report on Bae](https://www.erdosproblemaday.com/day/684-bae-unbounded-log-limsup-refereed), [E. C. Wang's December 15 note](https://github.com/isitsolved/journal/blob/aa2f3569aa98bfcaeec97fcd242212a493ffe439/papers/iis-2612-01518-erdo-s-684-kummer-carry-transfer-from-677-baseline-check-and/files/Erdos_684_Transfer_And_Attack_Package_Clean.md) and [an earlier EP-684 project note](https://github.com/przchojecki/agentic-erdos/blob/c58f8589136880d44f4a4299e5fc01fd5084506f/notes/ep684.md). The live discussion forum was not fully retrievable.
* Citation checks for Bae's 684 preprint on [OpenAlex](https://openalex.org/W7156387960) and [Semantic Scholar](https://www.semanticscholar.org/paper/77a5df124ebd6a0b48ac6b8a2dd32c007fa88edd). Both returned zero linked citations when checked. Indexes have coverage and update delays.

I did not locate an earlier proof of either improved 684 bound or the stated run law in this search. This is a bounded bibliographic finding. A public timestamp establishes when the work was available. It cannot certify worldwide priority, particularly against unindexed or unpublished work.

## Verification

The full project built locally with warnings treated as errors. The [Lean output](verification/lean.txt) records both main conclusions and the results of 40 axiom checks. All are within the standard Lean set. The proofs of Theorems 1 and 2 use Mathlib alone and no external arithmetic certificate. OpenAI Codex was used as a research, verification and writing tool.

[Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/binomial-carry-windows) · [Citation file](CITATION.cff)

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/binomial-carry-windows/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/binomial-carry-windows/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
