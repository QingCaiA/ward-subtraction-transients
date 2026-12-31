# Periods and transients in subtraction games

[中文](CHINESE.md)

These studies track the least eventual period and the earliest heap at which repetition begins. One classifies a line of three-move games. The other holds the entire outcome sequence fixed while changing the Grundy sequence.

| Study | Result and scope |
| --- | --- |
| [Three moves](#base-results) | For 2a < b < c < 3a and c − b = 2(b − 2a), the results give exact periods, both starting indices and an inverse classification. |
| [One additional move](OneMove/README.md) | For each integer k ≥ 4, adding the move 52k − 4 to the specified eight-move game preserves every outcome and the largest move. The Grundy period grows by a factor of 3k − 1 while the earliest Grundy onset drops from quadratic to linear in k. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [Version 2 · 增加一个内部步长，胜负全同而 SG 周期与前周期反向变化](OneMove/README.md)

**One extra subtraction move preserves all outcomes while lengthening the Grundy period and shortening its preperiod**

In two normal-play subtraction game families with eight and nine moves, adding one internal move preserves every outcome and the maximum move. The least eventual Grundy period grows by a factor of 3k−1 while the earliest onset drops from quadratic to linear in k, for every integer k ≥ 4. We also give the first divergence and a two-column test for the encoding. We do not claim minimal move counts or priority for unbounded period ratios.

This software archive contains Lean 4.36.0 sources, Chinese mathematical notes and verification records. Formal verification covers the stated Lean declarations. QingCaiA directed the research. OpenAI Codex developed proofs, code and documentation. Gemini Helium provided static review of selected materials. No independent human peer review or claim of priority.

[Report](OneMove/研究报告.md) · [Reproduction](OneMove/验收与复现.md) · [Previous snapshot](https://github.com/QingCaiA/ward-subtraction-transients/tree/22a3f7642a7de13f52715a9f2812e4d7f7a79f47)

</details>

## Base results

**Quadratic transients on a line of three-move subtraction games**

**Literature update · 24 December 2026.** [Low, Theorem 1.1](https://arxiv.org/abs/2612.36820v1), subsequently proved equality of the two least eventual periods for every ordinary three-move game. This leaves the exact value and the two onsets to be determined. Here they are computed on the line c − b = 2(b − 2a) with 2a < b < c < 3a. [Jo's related family](https://doi.org/10.5281/zenodo.25294953) has b = a + p with p > 2a, hence b > 3a.

[中文摘要](CHINESE.md) · [Theorems and proofs](PROOF.md) · [Prior work and search limits](PRIORITY.md) · [Lean transcript](verification.txt)

**One additional move can simultaneously multiply the least period and divide the preperiod by arbitrarily large factors.** This holds for both the Sprague–Grundy sequence and the win/loss sequence. The extra move can be the sole integer between the two largest moves. See [`one_move`](Compare.lean).

Our main result is a complete calculation on one line of [Ward's 2016 Conjecture 1, Case II](https://arxiv.org/pdf/1606.04029#page=2). In a normal-play game a turn removes an allowed positive number of tokens from one heap without overshooting. The player unable to move loses. At heap $n$, the Sprague–Grundy value $G(n)$ is the least nonnegative integer absent from the options' values. Its zeros record the losing positions. We count positions from zero.

## Which triples?

Take integers $2a<b<c<3a$ on the line $c-b=2(b-2a)$. Write

$$
x=b-2a,\quad P=b-a,\quad (a,b,c)=(P-x,2P-x,2P+x),\quad P>4x>0.
$$

Divide $P=2kx+r$ with $0\le r<2x$. The bare game has **only** the three moves $a,b,c$. Let $p$ denote the least positive eventual period, $q_O$ the earliest repeating heap for the outcomes, and $q_G$ the corresponding heap for the full SG sequence.

| Condition | $p$ for both sequences | $q_O$ | $q_G$ |
|---|---:|---:|---:|
| $r=0$ | $2x$ | $(3k-4)P+3x$ | $(3k-3)P+2x$ |
| $r>0$ | $P$ | $(3k-1)P+x+r$ | $(3k+2)P-\max(x-r,0)$ |

A positive shift $d$ works from heap $s$ **exactly** when $p\mid d$ and $s$ reaches the relevant onset. In both rows $p$ divides $a+c$ and $b+c$. It divides $a+b$ exactly in the first row. In each case it is the gcd of all selected sums, as Ward predicts. The [main declaration](Results.lean) takes $a,b,c$ directly. The [whole word](Rows.lean) is proved in [Formula.lean](Formula.lean).

## What the formulas imply

* **Sharp growth.** Within this family, $8q_G+4c\le 3c^2+1$ and $8q_O+16c\le 3c^2+29$. Equality in either holds precisely at $x=r=1$. Even with gcd one and $p=2$, neither leading coefficient $3/8$ can be reduced. See [Arithmetic.lean](Arithmetic.lean) and [Scale.lean](Scale.lean).
* **The gap between onsets.** For $r=0$ it is $a$. For each fixed $k\ge2$, the primitive triples with $r>0$ correspond bijectively to the rationals in $(3,3+1/(2k-1))$ via $(q_G-q_O)/a$. Here primitive means that the three moves have gcd one. See [Delay.lean](Delay.lean).
* **Inverse classification.** Among *all* sets of positive moves, only the bare triple has this full SG sequence. Exactly when $r=x$, one more set reproduces all its outcomes. Adjoining $e=5P-x$ changes precisely the $x$ consecutive SG values just before $(3k+5)P$, from 2 to 3. The SG onset moves forward by $3P$. See [Inverse.lean](Inverse.lean).
* **Sharp observation lengths.** To identify the entire SG sequence uniformly over all competitors with moves at most $e$, the first $H+1$ SG observations are necessary and sufficient, where $H$ is the first difference from the four-move game. The same count works with outcomes alone for $r\ne x$. At $r=x$ even all outcomes fail. [Sampling.lean](Sampling.lean) gives quadratic bounds and [the proof guide](PROOF.md) gives $H$ explicitly.
* **Filling the upper interval.** Replacing $\{b,c\}$ by $[b,c]$ always lengthens the period. Even its SG onset comes before the triple's outcome onset. [Compare.lean](Compare.lean) connects this to the [previous interval proof](https://github.com/QingCaiA/subtraction-intervals/tree/2c354f5fbae4824e0779736646f04a87c36da093).

## Scope and reproduction

The larger region $c-b>b-2a$ **off this line** is outside the classification. Ward's general conjecture remains open in the sources reviewed. The geometry, possible gcd, quadratic growth in other families and isolated SG edits have precedents. No worldwide priority, first formalization or peer review is claimed. This is AI-assisted research prepared using OpenAI Codex.

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with `lean` and `leanchecker` on PATH, Python 3.9 or newer and Git. Run from this directory.

```sh
python verify.py
```

The first stage is independent of all external projects and imports only the bundled Lean libraries. The second fetches ten files via a checkout of the pinned interval repository, checks [SHA-256](legacy.sha256), recompiles them from source, then verifies the comparison. Use `python verify.py --legacy /path/to/subtraction-intervals` for a local copy or `python verify.py --core-only` to omit the comparison. Both stages compile in a clean directory, check statement types and transitive axiom dependencies and run `leanchecker --fresh --verbose`. The [full report](verification.txt) includes 75 public theorems, 47 definitions and eight referenced declarations from the earlier project. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Details](PROOF.md#verification).
