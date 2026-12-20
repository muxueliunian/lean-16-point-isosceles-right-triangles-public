# 课题规则

本仓库研究平面 16 点的等腰直角三角形极值。操作约束见 [AGENTS.md](AGENTS.md)，研究状态见 [docs/HANDOFF.md](docs/HANDOFF.md)。

- 研究范围包括任意实坐标。允许三角形共享边和顶点，计数单位是无序三点子集。不得沿用 13 点正方形课题的顶点对限制。
- 搜索和理论工作分开记录。先做计算实验，对候选引理做小规模反例扫描，再写证明。具体见证需经过独立零依赖校验器、双引擎对拍和故障注入。
- 在研究汇报中按证据标注 `[CONJECTURE / HEURISTIC]`、`[VERIFIED-WITNESS]`、`[CERTIFIED-EXHAUSTIVE]` 或 `[FORMALLY-PROVED]`。有限枚举必须写明覆盖范围。理论结果以 Lean 4 通过、没有 `sorry`、核对最终命题与公理依赖为验收依据。
