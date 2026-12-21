> **Historical catalogue proof · 198 modules.** For the 12-page R2 manuscript see the [current proof](README.md) and [verification guide](docs/PARITY-en.md).
>
> 本页保留早期枚举证明的说明和复验记录。十二页 R2 论文请使用 [Parity16](Parity16.lean)。

# 16 点等腰直角三角形

[FORMALLY-PROVED] 平面上任意 16 个互异点最多形成 **97 个等腰直角三角形**。达到 97 个时，点集在相似变换下**只有一种形状**。允许平移、旋转、整体缩放和镜像。三角形按无序三点子集计数，可以共享边和顶点。

[主定理](Triangles16.lean) `Triangles16.maximum_sixteen_unique` 的类型是 `Conjecture ∧ ExtremalUnique`，没有额外前提。[题意复核](src/Verify16.lean)还用三边平方为 $d,d,2d$ 的无序三点子集重新计数，并要求任意两个满分构型可由全平面双射互相变换。

## 97 个三角形长什么样

[VERIFIED-WITNESS] 下图每个 `●` 是一个点，横纵间距相等。先看正中间的十字形。中心点和相邻两臂给出 4 个三角形，四个臂端任选三个又给出 4 个。全图按同一规则计算。

```text
· · ● · ● · ·
· ● · ● · ● ·
● · ● ● ● · ●
· ● · ● · ● ·
· · ● · ● · ·
· · · ● · · ·
```

| 直角边长度的平方 | 1 | 2 | 4 | 5 | 8 | 9 | 10 | 18 | 合计 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 三角形数 | 4 | 33 | 22 | 8 | 13 | 2 | 14 | 1 | **97** |

[坐标](data/kurz16.json)取自 [Kurz 附录 A](https://arxiv.org/pdf/2112.12716v2#page=44)。[2011 年表 1 和图 6](https://arxiv.org/pdf/1102.5347#page=14)给出下界 97，[Kurz 修订稿定理 19 和表 2](https://arxiv.org/pdf/2112.12716v2#page=13)给出 97 到 100 的范围。本项目证明了该上界可以降到 97，并给出等号分类。此处不主张文献优先权。

## 为什么能管到任意实坐标

1. 从假设有至少 97 个三角形的点集出发，依次删除参与三角形较少的点。[删点证明](Triangles16/Filtered.lean)保证有办法保留足够多的三角形，且删除后仍能按规则补回。最容易卡住的是从十二点删到十点，[十二点定理](Triangles16/Bridge.lean)同时控制了这两步。
2. 反向补点时，一个新点只要和两个旧点构成等腰直角三角形，就只能在六个位置之一。对无法从一个三角形依次补齐的情形，另用两个已知的核内点同时定位两个外点。[入口证明](Triangles16/TrailBridge.lean)保证这两类办法合起来不会漏掉需要检查的情况。
3. [逐行证明](Triangles16/Safe.lean)检查每一个仍有可能达到目标的补点。相似的点集可以复用已有证明。网格用于表示选出的代表，原题的点允许任意实数坐标。
4. 剩下的 138 个十五点代表都由[终层定理](Triangles16/LastProof.lean)处理。任意补入第十六点都不能超过 97，达到 97 时整个点集都能变到上面的样本。

更多细节见[形式化说明](docs/FORMALIZATION.md)、[实验和失败记录](docs/EXPERIMENTS.md)及[本机复查交接](docs/HANDOFF.md)。[早期上界方案](docs/UPPER_BOUND.md)保留作研究历史。

## 定理和验收范围

- [FORMALLY-PROVED] [Lean 题目](Triangles16/Statement.lean) 中的 `Conjecture` 同时要求能达到 97 且不能超过 97。`maximum_sixteen` 给出这个最大值，`upper_sixteen` 可以直接应用于任意 16 点集。
- [FORMALLY-PROVED] `classify_sixteen` 证明满分当且仅当与给定样本相似。`similar_extremizers` 用[相似映射的逆](Triangles16/Inverse.lean)把任意一个满分构型送到另一个满分构型。
- [CERTIFIED-EXHAUSTIVE] 按[实验记录](docs/EXPERIMENTS.md)的指定表和阈值，从八点到十五点逐项核对了 290,532 个达标补点。独立程序复核整数坐标与变换，Lean 负责证明对所有实平面点集的覆盖。

**云端全量复验通过。** 据[复验报告与复现命令](docs/CLOUD.md)，Lean 4.33.1 在独立环境中从源码重编了本题全部 **198/198** 个模块，没有复用本题的旧编译产物。重编和验收共耗时 2 小时 27 分 42 秒。主定理、等号分类及题意复核等 5 项声明均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本机另完成了覆盖中间引理的 [217 项公理检查](docs/EXPERIMENTS.md)。

## 如何复查

已配置 Lean 和 Mathlib 的环境可按[云端复验说明](docs/CLOUD.md)直接从源码重编。以下是 Windows 上复用本地共享 Mathlib 的方法。

在本仓库根目录使用 PowerShell 7。前两条命令只用 Python 标准库，分别复核见证、检查已收录的有限证书数据。第三条用 Lean 4.33.1 编译所有子模块和主定理，检查题意与公理清单，使用本机共享的同版本 Mathlib。完整重编需要预留数小时。

```powershell
python -B src/oracle/triangles.py data/kurz16.json
python -B src/check_chain.py
.\check.ps1 -LeanOnly
```

- `.\check.ps1 -AuditOnly` 复用已有的子模块编译结果，重编根模块并检查题意和公理。仅适合已有编译结果的本机。
- `.\check.ps1 -SearchOnly` 运行两个枚举程序、负测试和证书生成器，逐字节比对正式源码。需要 Python 和 g++。Lean 证明本身不需要运行这两个枚举程序。
- `.\check.ps1 -LeanOnly -Replay` 还会运行[早期分层复算](src/Replay.lean)，这条路线使用 3,416 个八点代表。正式证明用换删定理缩到 2,734 个。

## 其他已核验结果与早期路线

- [FORMALLY-PROVED] [Lean 见证](Triangles16/Witness.lean)已经验证这 [16 个点](data/kurz16.json)恰好形成 97 个三角形。定理是 `Triangles16.attainable_97`。
- [CERTIFIED-EXHAUSTIVE] 在[实验记录](docs/EXPERIMENTS.md)给出的起点、补点规则与阈值下，两套程序逐层得到相同结果。16 点层只有一类达到 97，且与文献构型相似。
- [FORMALLY-PROVED] [十二点定理](Triangles16/Bridge.lean)已证明任取 12 个实平面点，若它们形成至少 40 个三角形，可以连续删两点，先保住至少 30 个，再保住至少 23 个。这补上了降低论文门槛时的关键缺口。
- [FORMALLY-PROVED] [一般归约](Triangles16/Coverage.lean)与[相似代表表](Triangles16/Catalogue.lean)给出条件定理。一张满足指定检查的表就能推出最大值 97，再验证最后一层的唯一性即可得到等号分类。
- [FORMALLY-PROVED] [四至八点](Triangles16/SmallProof.lean)和[九至十点](Triangles16/TenProof.lean)的上界 4、8、11、15、20、28、35 已由 Lean 从原始定义证明。内核核验两张表的补点重数及精确相似变换，不依赖文献给出的同规模上界。
- [FORMALLY-PROVED] [八点起步方案](Triangles16/Filtered.lean)证明可以只研究能连续补回两次最低度点的八点集。条件见[上界论证第 9 节](docs/UPPER_BOUND.md)。
- [CERTIFIED-EXHAUSTIVE] 在既有表内，八点出发连补两步的 232 个相似类，与从十点层反向检查 18,923 条双删路径得到的类逐一相同。八至十六点新表合计 30,118 行。
- [FORMALLY-PROVED] [终层定理](Triangles16/LastProof.lean)已证明，对清单中任一十五点构型及其相似图形，任意增加一个实平面点后至多有 97 个三角形。此结论覆盖 138 个给定代表的所有加点。
- 早期的 232 类表保留作对照。正式证明用 2,734 个八点代表，普通路径和双锚路径都经 Lean 验收。
