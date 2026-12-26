# Two-sided bounds and exceptional rows in Erdős problem 684


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


[Read the paper](paper/binomial-carry-windows.pdf) · [Lean statements](Windows.lean) · [Axiom report](verification/lean.txt) · [LaTeX source](paper/binomial-carry-windows.tex)

In row $n$ of Pascal's triangle, let $u(n,k)$ be the largest divisor of $\binom nk$ whose prime factors are all at most $k$. The threshold $f(n)$ is the first column with $u(n,k)>n^2$. The [original question](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=6) asks for bounds on this threshold. Write

$$g(n)=\frac{\log n\,\log\log n}{\log\log\log n}.$$

## Main result

| Quantity | Earlier comparison | This paper | Lean |
|---|---|---|---|
| Lower bound for $\limsup f(n)/g(n)$ | $1/2$ in [Bae, Theorem 1.2](https://arxiv.org/pdf/2604.23784v3#page=2) | $1$ | [coefficient_one](Windows/Result.lean) |
| Uniform upper bound for $f(n)/(\log n)^2$ | $24/(\pi^2-6)+o(1)$ in [Alexeev et al., Theorem 2.1](https://arxiv.org/pdf/2603.29961#page=2) | Strictly below $739/200=3.695$ for all large $n$ | [upper_bound](Windows/Upper.lean) |

The order of the largest values in [Erdős problem 684](https://www.erdosproblems.com/684) remains open. These are improvements to bounds on the original function. Neither constant is asserted to be optimal.

For the lower bound, two base-$p$ digits suffice to control even the higher powers of $p$. At every large size $K$, we find a row with a small **$K$-smooth part in every column up to $K$**. The same row also covers small prime powers in a short interval, giving [joint_coefficient_one](Windows/Result.lean) for the functions of problems 684 and 457. [Bae's separate result on problem 457](https://github.com/jbaelaw/erdos457-lean/blob/dbc116badd4d387cc97faa6d612a3844b07250ba/paper/erdos457.tex) is prior work.

For the upper bound we average over the final quarter of a test interval. We count primes according to the number of usable ends of periods there. The exact [rational inequality](Windows/Sum.lean) for the squared lengths telescopes. No numerical evaluation of a million terms is involved.

## Consecutive exceptional rows

The paper also determines the longest runs above $a g(n)$ for fixed $0<a<1$, using the scale of the top row $n$. The limit superior of the number of consecutive rows divided by $\log n/\log\log\log n$ is exactly **2**. Sections 5 and 6 give the trade-off for longer runs, a gap between clusters and bounds on the number of exceptional rows.

Theorems 1 and 2 have full Lean proofs. The finite shift lemma is formalized. Theorems 3, 7 and 8 have written proofs. The separation theorem uses an estimate of Granville and Ramaré. The Lean proofs of Theorems 1 and 2 do not use that estimate.

## Reproduce the formal check

With Lean installed through Elan, run the following in the project directory.

```sh
lake exe cache get
lake --wfail build
lake env lean Windows.lean
```

Lean 4.36.0 and the Mathlib revision are pinned. The [transcript](verification/lean.txt) includes the definitions, theorems and 40 axiom checks. All dependencies reported by the checks belong to `propext`, `Classical.choice`, and `Quot.sound`. No admitted proof, custom axiom or native decision procedure is used.

The definition of `Erdos684.smallPrimePart` is from [Formal Conjectures 684](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/684.lean). The minimum is defined here with an explicit existence proof for every $n\ge20000$. [upper_witness](Windows/Upper.lean) also gives the existential form, including $k\le n$. The definition of `Erdos457.q` follows [Formal Conjectures 457](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/457.lean). See [NOTICE](NOTICE) and [LICENSE](LICENSE).

[GitHub Actions](https://github.com/IulianRobert94/binomial-carry-windows/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/binomial-carry-windows) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
