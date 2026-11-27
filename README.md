# The divisor-successor graph and Erdős problem 414

Let $\tau(n)$ be the number of positive divisors of $n$, and draw an edge from each positive integer $n$ to $h(n)=n+\tau(n)$. Spiro asked whether any two forward orbits eventually meet. For instance, $4$ and $5$ both reach $7$. The question for all positive integers remains open as of November 28, 2026. [Original problem, p. 82](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) · [Erdős problem 414](https://www.erdosproblems.com/414)

**[Read the English preprint (PDF)](paper/main.pdf)** · [LaTeX source](paper/main.tex) · [Chinese research notes and results index](notes/README.md)

## Results

$R(N)$ counts the connected components of the full graph that contain an integer at most $N$. Logarithms are natural.

| Result | Verification | Details |
| --- | --- | --- |
| For all sufficiently large $N$, $R(N)<0.742\log N$. The upper bound for $\limsup R(N)/\log N$ is $0.741001587668506\ldots$. | Unconditional analytic proof. Lean verifies the finite crossing inequality. | [Cut averaging](paper/components.tex) · [Lean counting lemma](Spiro/Windows.lean) |
| At the square cuts $s^2$ with $X<s\le 2X$, the number of distinct first landing points, summed over $s$, has order $X\log X$. Counting edges before identifying equal targets gives the same order. | Unconditional analytic proof | [Square frontiers](paper/frontiers.tex) |
| For each fixed cutoff $P\ge2$, all orbits of the modified map $T_P$ coalesce. The modification caps the contribution from primes above $P$ occurring to exponent one. Both maps change parity exactly at squares. | Unconditional analytic proof for $T_P$ | [Definition and proof](paper/truncation.tex) |
| Every start $1\le a\le 2^{64}$ visits **18,446,744,632,055,305,586** under $h$. | Two independent programs cover the whole prefix. Lean checks the entrance principle and the first meeting of the two final orbit segments. | [Proof and computation](paper/certificates.tex) · [Lean certificate](Spiro/SquareWitness.lean) |
| Global coalescence is equivalent to every $n$ meeting both $2n$ and $3n$. Every eventually periodic invariant colouring is constant. For odd $s\ge5$, if all starts through $s^2$ visit one even target by $(s+1)^2$, then $s-2,s+2,s^2-2$ are all prime. | Lean kernel proofs | [Dilations](Spiro/Dilations.lean) · [Colourings](Spiro.lean) · [Prime obstruction](Spiro/EvenSquares.lean) |
| On every fixed positive orbit, for every $k$, the jump $\tau(n)$ is divisible by $2^k$ at arbitrarily large visited integers $n$. | Lean kernel proof | [Prime factors on an orbit](Spiro/PrimeFactors.lean) |
| A quantitative bound on adjacent pairs still disjoint after finitely many steps would imply global coalescence for $h$. The required bound remains open. | Conditional implication with a Lean-verified finite inequality | [Hypothesis and implication](paper/certificates.tex) · [Further conditional results](notes/conditional-coalescence.md) |

## Reproduce the results

The project pins Lean and mathlib to v4.19.0. With [elan](https://github.com/leanprover/elan) and Python 3 installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
python3 experiments/verify_project.py
python3 experiments/closing_audit.py
```

The first script checks project proofs for placeholders, runs `#print axioms` on all 164 public theorems in 18 Lean files, and checks internal Markdown links. The second recomputes the leading constant and other finite arithmetic used in the proofs. [Proof and link audit](experiments/verify_project.py) · [Arithmetic checks](experiments/closing_audit.py)

To reproduce the $2^{64}$ result, run the two implementations independently. The C++ program needs a C++17 compiler supporting 128-bit integers, such as GCC or Clang.

```sh
python3 experiments/synchronizing_square.py --first-meeting
mkdir -p build
c++ -std=c++17 -O3 experiments/square_window_exact.cpp -o build/square-window
./build/square-window sync
```

Both give the common value shown above, at offset $1265$ from $(2^{32}+65)^2$. The Python switch also checks the preceding 64 squares. [Python computation](experiments/synchronizing_square.py) · [Independent segmented sieve](experiments/square_window_exact.cpp)

To typeset the paper with TeX Live or MacTeX, run

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Licenses

The code is available under the [MIT License](LICENSES/MIT.txt). The preprint, its LaTeX sources, the README and the research notes are available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). [License scope](LICENSE)
