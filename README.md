# Hadamard-Parity Obstructions, Exact Quaternionic SO(3) Ceilings, Combinatorial Weighing-Matrix Gates, and Weingarten Laws for Unitary Stabilizer Magic

Companion formalization and exact-arithmetic verification suite for the paper:

> **Lluis Eriksson**, *Hadamard-Parity Obstructions, Exact Quaternionic $\mathrm{SO}(3)$ Ceilings, Combinatorial Weighing-Matrix Gates, and Weingarten Laws for Unitary Stabilizer Magic* (2026).

## Main Proven Results

1. **Exact 1-Qubit Gate-Magic Ceiling & Global $\mathrm{SO}(3)$ $\ell^4$-Minimum (Theorem 3.1):**
   - Exact quaternionic $S_4$-symmetric polynomial law $\|O(q)\|_4^4 = 3 - 16 e_2 + 64 e_2^2 - 96 e_3 + 768 e_4$.
   - Constructive 7-square positive-integer SOS proof on the ordered simplex cone proving $\min_{O \in \mathrm{O}(3)} \|O\|_4^4 = \frac{11}{9}$ and $\max_{U \in \mathrm{U}(2)} M_2(U) = \log_2(9/5) \approx 0.8480$ bits, with complete classification of all three $S_4$-orbits into the unique Clifford double coset $\mathrm{Cl}_1 U_\star \mathrm{Cl}_1$ of $U_\star = (X+Y+Z)/\sqrt{3}$.
2. **Universal Orthogonal Hadamard-Parity Obstruction & Combinatorial-Design Hierarchy (Theorem 4.1 & Proposition 4.3):**
   - Unconditional $\Theta(1/N)$ lower bound $\|O\|_4^4 \ge 1 + (\sqrt{1 + \sqrt{C_N}} - 1)^2 / N$ for all $N \not\equiv 0 \pmod 4$ ($N \ge 3$), strictly tightening the $n$-qubit gate-magic ceiling below $2n - 1$ for every $n \ge 1$.
   - Matching $\Theta(1/N)$ explicit constructions from symmetric conference matrices ($\frac{N}{N-1}$), Hadamard $2$-designs $(4s^2-1, 2s^2-1, s^2-1)$ ($1 + \frac{2(2s^2-1)}{s^2(2s+1)^2}$, rational at every $N = 4^n-1$), and projective planes $\mathrm{PG}(2,q)$ (Fano $N=7$, $\mathrm{PG}(2,3)$ $N=13$).
3. **Exact 2-Qubit Weighing-Matrix Gate $U_{15,9}$ & Superadditive Magic Surplus (Theorem 5.1 & Proposition 5.2):**
   - Explicit closed-form gate $U_{15,9} = \frac{1}{2\sqrt{6}}(3 I\otimes I + I\otimes S + i S\otimes(I-S)) \in \mathrm{SU}(4)$ realizing an exact combinatorial weighing matrix $W_{15,9} = 3 R_{U_{15,9}} \in \{-1,0,+1\}^{15\times 15}$ ($W_{15,9} W_{15,9}^T = 9 I_{15}$, $\det(W_{15,9}/3) = +1$) with $\|R_{U_{15,9}}\|_4^4 = \frac{5}{3}$, $\Xi_{16} = \frac{1}{6}$, and $M_2 = \log_2 6$ bits.
   - Unconditional superadditive entangling magic surplus of $\log_2(50/27) \approx +0.889$ bits over all product $2$-qubit gates, extended to $\log_2(125/54) \approx +1.211$ bits on $3$ qubits via $U_{\mathrm{chain}}^{(3)}$ ($\Xi_{64} = \frac{2}{27}$).
4. **Sharp Diagonal Barrier, Depth-2 Cubic–QFT, & Exact Collins–Śniady Weingarten Laws (Theorems 6.1–6.3):**
   - Universal diagonal barrier $\|R_U\|_4^4 \ge 2(d-1)$ saturated by all canonical third-level Clifford-hierarchy diagonal gates ($T$, qutrit $T_3$, $\mathrm{CS}$, and prime cubic phase $U_3$).
   - Exact depth-2 cubic–QFT law $\|R_{U_3 F_p U_3}\|_4^4 = 3 - 4/p + 1/p^2$ ($\Xi_{p^2} = (2p-1)^2/p^4$) for all primes $p \ge 5$.
   - Exact Collins–Śniady Weingarten Haar laws with exact $O(d^{-2})$ cancellation: $\mathbb{E}[\|R_U\|_4^4] = 3 + \frac{24}{d^2(d^2-9)}$ ($n$-qubit Pauli, $d=2^n \ge 4$; $9/5$ at $d=2$) and $2 + \frac{6}{d^2(d^2-4)}$ (odd-$d$ Weyl–Heisenberg, $d \ge 3$).

## Reproducibility

```bash
# 1. AST-audited zero-float exact-Q / cyclotomic verification (16/16 checks + MANIFEST.json)
python3 verify_unitary_gate_magic.py

# 2. Standalone zero-import Lean 4.36.0 formalization (32 theorems, 0 sorry, 0 Classical.choice)
lean -DwarningAsError=true lean/UnitaryGateMagicHadamard.lean

# 3. Adversarial pytest suite
pytest -q tests/test_adversarial.py

# 4. Regenerate 300-DPI STIX figures and compile LaTeX PDF
python3 figures/generate_figures.py
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## License

MIT License (see `LICENSE`).
