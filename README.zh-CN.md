# Sleep Is All You Need 💤

[English](README.md) · **简体中文**

*只管睡就好 —— 论 AI 时代的最优起床时间*

**Xi Fang**（DeepSleep Technology）与 **Codex**（OpenAI）

[中英文逐段对照 PDF](paper/Sleep-Is-All-You-Need.zh-en.pdf) · [英文原版 PDF](paper/Sleep-Is-All-You-Need.pdf) · [主定理](Sleep.lean) · [证明索引](REFERENCE.md)

有件工作，你做起来得花一年。你花了一年。第二天，一家公司发布了一个免费模型，一天就能做完。早知如此，何不大睡一年？

等一等，能少干 364 天，晚交两天。前一个数字由作者报告。后一个由编辑补上。

<p align="center">
  <img src="assets/figure-0.zh-CN.png" width="560" alt="图 0，讽刺性假想。熬夜组的科研产出稳步上升，新模型发布后，睡觉组瞬间反超。审稿人 2 问原始数据在哪，作者说自己在对照组。" />
</p>

## 闹钟该定在几点？

假设今天开工要花 **n ≥ 1** 个单位。每等一期，另付一个单位。验收标准不变，旧办法始终可用，报价都是非负整数。在第 9 节之前，你的决定不会影响未来的报价。

如果每期都能查看报价，规则很简单。**第一次发现报价不超过已等待的期数加一，就开工。** 把你的账单与一位事先知道所有未来报价的先知相比，结果如下。

| 最坏情况下 | 最优保证 |
| --- | --- |
| 你的账单最多是先知的几倍？ | 2 − 1/n |
| 你最多要多付多少？ | n − 1 个单位 |
| 要守住第一项保证，至少得回来几次？ | ⌈log₂ n⌉ 次 |

任何确定性规则都不能把前两个上界再压低。今天看报价免费，约好将来某天回来开工也算一次回访。回访次数再少些怎么办？定理 4 给出了每档预算下的最优保证。

当 **n = 42** 时，回访五次能保证不超过两倍，六次能把上界降到 83/42。可要说“不到两倍”，“不到”这两个字就得另买。光要“两倍”，便宜那档就送。

若初始报价为 **n = 365**，同一定理给出：

| 回访次数 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 最优保证 | 365 | 96/5 | 29/4 | 9/2 | 156/47 | 142/51 | 19/8 | 32/15 | 2 | 729/365 |

九次回访才达到 2 − 1/365；八次已经能保证恰好 2 倍。给定任意 n 和预算 b，这个[证书计算器](scripts/guarantee.py)都能算出精确答案：运行 `python3 scripts/guarantee.py 365` 即可复现上表。

第 9 节换了一个假设。至少两位研究者各有一项成本为 **n > 1** 的工作。最早动手那天，开工的人都得付全价。第二天，其他人就能免费用上这个办法。要让总账单最小，今天该起床的恰好有一个人，其余人明天再起。证明里没说是谁。

## 阅读论文

两版论文均为 v1.1.4，共 11 页，页码一致。对照版左栏英文，右栏中文，栏间标出 102 组段落的编号，每页从 01 重新计数。想看看便宜那档送什么，可以直接翻到第 7 页第 05 段。

[证明索引](REFERENCE.md) 列出了各项结论对应的 Lean 声明。也可以从[闹钟规则](Sleep/Clock.lean)、[回访次数有限的情形](Sleep/Scope.lean)或[怎样让别人先起床](Sleep/Society.lean)开始读。

## 本地验证

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行

```sh
lake build
lake env lean Audit.lean
```

[工具链配置](lean-toolchain) 指定 Lean 4.36.0。首次运行可能会下载编译器。证明使用 Lean 标准库，无需其他 Lake 依赖。

[Audit.lean](Audit.lean) 检查全部 8 个库模块中的声明，包括私有引理，并列出直接位于 `Sleep` 命名空间下的 50 条具名定理。检查会拒绝新增公理，以及 `propext`、`Quot.sound`、`Classical.choice` 之外的公理依赖。

安装 Make 和 Python 3.9 或更高版本后，可以一次完成检查，也可以逐项运行。

| 命令 | 检查内容 |
| --- | --- |
| `make all` | 检查文件和链接，编译，审计公理，运行有限测试并用内核复核项目模块 |
| `make audit` | 编译时将警告视为错误，审计声明的公理依赖 |
| `make test` | 用精确算术求解小规模博弈，复算论文中的表格 |
| `make replay` | 用 Lean 自带的内核检查器逐个复核项目模块 |
| `make fresh` | 可选，在空环境中重新检查项目及其导入的全部依赖 |

[有限测试](scripts/check.py) 枚举了 **1 ≤ n ≤ 8** 时的 17,576 条报价历史。程序先独立求解有限博弈，再核对论文策略是否达到最优值，并检查 4,488 组有理数目标。一般情形由 Lean 证明。两项检查都没有预测下一代模型什么时候发布。

这个计算器还会与上述有限博弈以及 n = 365 的表格交叉核验。

## 致谢与许可

开篇的两则题辞分别引自 [Boris Cherny 谈技术信用](https://x.com/bcherny/status/2133385146942529738)和 [Jack Clark 劝大家趁圣诞节好好睡一觉](https://news.sky.com/video/anthropic-co-founder-ai-in-2027-will-feel-like-10-times-this-year-13623953)。把一句日常说法变成精确定义的猜想，这种写法的灵感来自 [dao42](https://github.com/yuj1r0/dao42)。

Codex 以 AI 写作工具的身份署名。这是个人项目，署名不代表相关机构为论文背书。

Lean 代码、脚本、测试和软件文档采用 [MIT + NO CLAUDE 许可证（MITNC-1.0）](LICENSE)。这份[源码可见许可证](https://github.com/the-shop/mitnc)将 Anthropic 及第 2(a) 条列明的其他相关方排除在授权范围之外。根据第 2(c) 条，独立用户为自己开展与 Anthropic 无关的工作时，可以自由选择工具。

`paper/` 下的两份 PDF 不在许可范围内，论文和插图由作者保留权利。

---

**后记**　这篇论文由 Codex 撰写，图个乐。文中的建议，别太当真。不过，大睡猜想说不定还真有道理。

*信不信，睡一觉再说。祝你好梦。*

## GitHub Star 趋势

<a href="https://www.star-history.com/?repos=seefun%2Fsleep-is-all-you-need&amp;type=date&amp;legend=top-left">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://api.star-history.com/chart?repos=seefun/sleep-is-all-you-need&amp;type=date&amp;theme=dark&amp;legend=top-left" />
    <img alt="seefun/sleep-is-all-you-need 的 GitHub Star 数量随时间的变化" src="https://api.star-history.com/chart?repos=seefun/sleep-is-all-you-need&amp;type=date&amp;legend=top-left" />
  </picture>
</a>
