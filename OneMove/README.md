# One extra subtraction move preserves all outcomes while lengthening the Grundy period and shortening its preperiod

## 增加一个内部步长，胜负全同而 SG 周期与前周期反向变化

In two normal-play subtraction game families with eight and nine moves, adding one internal move preserves every outcome and the maximum move. The least eventual Grundy period grows by a factor of 3k−1 while the earliest onset drops from quadratic to linear in k, for every integer k ≥ 4. We also give the first divergence and a two-column test for the encoding. We do not claim minimal move counts or priority for unbounded period ratios.

JointProof/Schedule.lean 的 Shift.Schedule 同时给出最小周期、所有有效平移与起点、末次失配的两个值。原游戏与新游戏的最大步长均为 52k+9，新增步长为 52k−4。首差与两个起点是不同指标。已有文献中存在增步引起的无界周期比。

[数学报告](研究报告.md) · [复现说明](验收与复现.md)

This software archive contains Lean 4.36.0 sources, Chinese mathematical notes and verification records. Formal verification covers the stated Lean declarations. QingCaiA directed the research. OpenAI Codex developed proofs, code and documentation. Gemini Helium provided static review of selected materials. No independent human peer review or claim of priority.

Release 2 · 2026-12-27. Local paths were replaced with portable references. Documentation, presentation and distribution checksums were updated. Lean source bytes are unchanged. Historical references in archived source snapshots refer to the corresponding earlier projects. Existing licences and author notices are preserved. Use a clean extraction, preserving file bytes, for reproduction.
