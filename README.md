# Sleep Is All You Need 💤

**English** · [简体中文](README.zh-CN.md)

*On the Optimal Time to Wake Up in the Age of AI*

**Xi Fang** (DeepSleep Technology) and **Codex** (OpenAI)

[English Report](paper/Sleep-Is-All-You-Need.pdf) · [中文 PDF](paper/Sleep-Is-All-You-Need.zh-en.pdf) · [Main theorem](Sleep.lean) · [Proof index](REFERENCE.md)

A job will take you a year. You spend a year doing it. The next day a company releases a free model that does it in a day. Should you have slept?

Waiting would have saved 364 days of work and delayed delivery by two days. The author reports the first number. The editor supplies the second.

<p align="center">
  <img src="assets/figure-0.en.png" width="560" alt="Figure 0, a satire. The all-nighter group makes steady progress. When a new AI model comes out, the sleeping group shoots past it. Reviewer 2 asks for the raw data. The authors were in the control group." />
</p>

## When should the alarm ring?

Suppose the job costs **n ≥ 1** today. Every period you wait costs one unit. The job stays the same, old methods remain available, and all quotes are nonnegative integers. Until Section 9, your decision has no effect on future prices.

If you can check every period, **start the first time the quote is at most the number of periods you have waited plus one**. Compare your bill with that of a prophet who knows every future price.

| Worst-case question | Sharp answer |
| --- | --- |
| How many times the prophet’s bill might you pay? | 2 − 1/n |
| How much extra might you pay? | n − 1 units |
| How many return visits suffice to keep the first guarantee? | ⌈log₂ n⌉ |

No deterministic rule improves either bound. Reading today’s quote is free. A future appointment to start work counts as a visit. Theorem 4 gives the best guarantee for any smaller visit budget.

At **n = 42**, five visits guarantee a factor of 2. Six guarantee 83/42. The sixth visit buys the word *less* in *less than twice*. The word *twice* is available on the cheaper plan.

For an initial quote of **n = 365**, the same theorem gives:

| Visits | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Best ratio | 365 | 96/5 | 29/4 | 9/2 | 156/47 | 142/51 | 19/8 | 32/15 | 2 | 729/365 |

Nine visits are needed to reach 2 − 1/365; eight already guarantee exactly 2. For any n and budget b, the [certificate calculator](scripts/guarantee.py) computes the exact answer: `python3 scripts/guarantee.py 365` prints this table.

Section 9 changes one assumption. There are at least two researchers, each with a job costing **n > 1**. Everyone who starts on the first day of work pays full price. The method is free for everyone else the next day. To minimize the total bill, exactly one person should get up today and the rest tomorrow. The proof does not say who.

## Verify locally

Install [elan](https://github.com/leanprover/elan). From the repository root, run

```sh
lake build
lake env lean Audit.lean
```

The [toolchain](lean-toolchain) pins Lean 4.36.0. The first run may download it. The proofs use the Lean standard library. There are no external Lake packages.

[Audit.lean](Audit.lean) checks every declaration in the eight library modules, including private helpers, and lists the 50 named theorems directly in `Sleep`. It rejects new axioms and any dependency outside `propext`, `Quot.sound` and `Classical.choice`.

With Make and Python 3.9 or later, run the full check or individual steps.

| Command | Check |
| --- | --- |
| `make all` | Check files and links, build, audit, run finite tests and replay the project modules |
| `make audit` | Build with warnings treated as errors and audit axiom dependencies |
| `make test` | Solve small games and check the tables with exact arithmetic |
| `make replay` | Replay the project modules with Lean’s bundled kernel checker |
| `make fresh` | Optionally replay the full import closure in a fresh environment |

The [finite tests](scripts/check.py) enumerate 17,576 price histories for **1 ≤ n ≤ 8**. They solve a finite game independently of the proposed policy, then check its optimality and 4,488 rational target cases. The unrestricted proofs are in Lean. Neither check predicts a model release.

The calculator is also checked against those finite games and the n = 365 table.

## Credits and license

The opening epigraphs pair [Boris Cherny on Tech Credit](https://x.com/bcherny/status/2133385146942529738) with [Jack Clark’s advice to get some sleep over Christmas](https://news.sky.com/video/anthropic-co-founder-ai-in-2027-will-feel-like-10-times-this-year-13623953). [dao42](https://github.com/yuj1r0/dao42) inspired the idea of turning a familiar saying into a precise conjecture.

Codex is credited as the AI writing tool. This is a personal project. No institutional endorsement is implied.

The Lean code, scripts, tests and software documentation are available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). This [source-available license](https://github.com/the-shop/mitnc) excludes Anthropic and the other parties listed in Section 2(a). Independent users may choose their own tools for their own non-Anthropic purposes under Section 2(c).

The two PDFs in `paper/` are excluded from this license. The authors retain their rights to the paper and figures.

---

**P.S.** Codex wrote this paper just for fun. Please don’t take the advice too seriously. Then again, the Great Sleep Conjecture might just be true.

*Sleep on it. And sleep well.*

## Star History

<a href="https://www.star-history.com/?repos=seefun%2Fsleep-is-all-you-need&amp;type=date&amp;legend=top-left">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://api.star-history.com/chart?repos=seefun/sleep-is-all-you-need&amp;type=date&amp;theme=dark&amp;legend=top-left" />
    <img alt="GitHub stars over time for seefun/sleep-is-all-you-need" src="https://api.star-history.com/chart?repos=seefun/sleep-is-all-you-need&amp;type=date&amp;legend=top-left" />
  </picture>
</a>
