# 16 点课题接手记录

## Compact 后从这里继续

[FORMALLY-PROVED] 新增[分色证明](../Parity16.lean)、[题意与公理复核](../src/VerifyParity16.lean)和[英文复验指南](PARITY-en.md)。标签为 `parity-r2`。用 `python -B src/rebuild_parity.py --plan` 检查 68 个模块的导入关系。完整重编时使用与工具链一致的 Mathlib 缓存和参数 `--jobs 2`。旧的 198 模块记录适用于下方的枚举证明。两条路线共用四份基础模块。

后续仍先读本题 AGENTS.md、AGENT.md 和此文。严禁计算或核验任何哈希或指纹，只比较实际字节或字段，交接保留此条。未经授权不提交、推送或对外联系。公开材料不包含个人资料或本机路径。

## 早期枚举路线的交接记录

[FORMALLY-PROVED] [主定理](../Triangles16.lean)已通过本机 Lean 4 检查。根据[云端复验报告](CLOUD.md)，198 个模块已在独立环境全部从源码重编，五项最终公理检查通过。任意 16 个互异实平面点最多形成 **97 个**等腰直角三角形。三角形按无序三点子集计数，允许共享边和顶点。所有满分构型相似，允许镜像。原始云端日志未收录。

## 下一阶段，写一篇人能读懂的数学论文

目标是让会基础几何和计数、没学过 Lean 的读者理解为什么最大值恰为 97，为什么等号只有一种形状。先写简体中文的计算机辅助证明，保留现有 Lean 源码作为逐项核验依据。先说明数学思路，再给有限检查的规则、数据规模与复现方法。若要进一步去掉计算，需为被替代的每一步提供完整论证。

**建议从一个手算例子开篇。** 一个三角形贡献三次顶点计数。若 $n$ 个点有 $T$ 个三角形，删去参与最少的那个点，至少留下 $\lceil (n-3)T/n\rceil$ 个。16 点有 97 个时，能留下至少 79 个。倒过来，固定 $(0,0)$ 和 $(2,0)$ 两点，第三点只能是 $(0,\pm2)$、$(2,\pm2)$ 或 $(1,\pm1)$。在这两个例子之后解释何时可以删除、为何总能补回。见[删除计数](../Triangles16/Deletion.lean)和[六种补点](../Triangles16/Six.lean)。

### 论文主线

1. **给出下界。** 画出[已知的十六点构型](../data/kurz16.json)，按直角边长度分组复算 97。引用原始文献区分已知构造、一般上界和唯一性。见[样本证明](../Triangles16/Witness.lean)。
2. **把潜在反例缩到八点。** 对所有至少 97 分的构型同时处理上界和等号。解释从十六点到八点依次保留 97、79、64、51、40、30、23、17、12 个三角形的依据，特别要说明如何避免删出孤点。见 [FilteredChecks.sixteen](../Triangles16/Filtered.lean)。
3. **解释平均数失效的那一步。** 十一点有 30 分时，平均数只保证删后有 22 分。应把十二点到十点的两次删除合起来讨论。若十二点有 40 分且每点都参与 10 个三角形，[高共度引理](../Triangles16/Bridge.lean)给出一对同属至少三个三角形的点。删掉其中一个后，另一个至多还参与 7 个三角形，故第二次删最低度点可保留至少 23 分。要给出[该引理的证明](../Triangles16/Regular.lean)，可放入附录。
4. **说明起点为何足够。** 从[核的分类](../Triangles16/CoreCases.lean)、[九点换删](../Triangles16/Exchange.lean)和[七点前缀](../Triangles16/SevenPrefix.lean)推出普通路径、五点核双锚、六点核双锚三种入口。七点至少 7 分只约束普通路径。各入口如何接入同一张八点表见[最终归约](../Triangles16/TrailBridge.lean)。
5. **写清有限计算。** 用伪代码描述补点、增量计数、相似变换及漏点检查。证明每个潜在反例至少有一条经过检查的路径，不能假定任意实点集都在网格上。正式路线使用七点 1,835 行、八点 2,734 行，不能混入早期表的行号。见[形式化说明第十二节](FORMALIZATION.md)及[实验记录](EXPERIMENTS.md)。
6. **完成等号分类。** [终层证明](../Triangles16/LastProof.lean)处理 138 个十五点代表的所有实平面补点。有限复算中有 8 次补点达到 97，分别给出到同一标准图的映射。[逆映射](../Triangles16/Inverse.lean)说明任意两个极值构型可以互相变换。

第一份交付物应是能独立阅读的证明草稿，附一张论证与 Lean 定理的对应表，分清手算步骤和需要程序验算的部分。将旧路线、负测试和模型实验放在研究记录中。没有证据时不声称首创，也不将有限实验当作一般证明。

### 操作与复查

先读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录。仅在本项目工作，用简体中文交流，Windows 下使用 PowerShell 7。禁止计算或核验哈希或指纹，直接比较实际字段或字节，交接保留此条。复用同版本 Mathlib，最多同时运行两个 Lean 编译进程。默认不提交、不推送、不发布、不联系他人，按当次明确授权执行。保留现有研究历史和证明，不在公开材料中加入个人资料、本机绝对路径或私有仓库信息。

快速复算数据用 `python -B src/check_chain.py`。本机增量审查用 `.\check.ps1 -AuditOnly`。独立重编见[复验说明](CLOUD.md)。以下内容按轮次保留，未决事项和操作指令均指当时的工作状态。

### 第九轮进展和第十轮任务（历史）

[FORMALLY-PROVED] 旧的[归约](../Triangles16/FiniteRun.lean) `Cert.both_of_audit` 要求 `Cert.audit = true`。[分层程序](../src/Replay.lean) 已跑通，但这次运行没有生成该等式的证明项。第十轮的最终定理使用上面的另一条路线。

[FORMALLY-PROVED] [十点表](../Triangles16/Layer10.lean)的全部 11,733 行均已由内核验收，含 100,507 个达标补点。九点表已完成 **下标 0–3071，共 3,072 行**。已有的十至十五点结果不等于已覆盖任意十六点集。当前 [both_of_dense](../Triangles16/TrailBridge.lean) 还要求 `DenseRoots`，详见[形式化说明](FORMALIZATION.md)和[实验记录](EXPERIMENTS.md)。**尚未在 Lean 中无条件证明原题上界和唯一性。**

1. 只在本机 Windows 的项目根目录操作。先静读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录，查看 `git status --short --branch`，保留四至九轮所有本地未跟踪的源码。用 PowerShell 7 及同版本共享 Mathlib，最多两个 Lean 编译进程。禁止计算或验证任何哈希、指纹，只比较实际字段或字节，交接保留此条。不安装、不操作其他项目、不联网、不对外联系、不提交、不推送。
2. **九点下一块从 3072 开始**，还剩 3,401 行。执行 `python -B src/grid_proof.py 9 3072 512 --reuse --fault --block --fast`，按原流程将 `build` 下相同文件收录到 `Triangles16` 并编译，核对实际字节。九点层共 6,473 行，最后一块从 6144 起取 329 行。全部通过后用 `python -B src/join_layer.py 9` 生成合并模块，再用 `--compare` 比较，编译合并文件。八点层从 0 开始，换删版 2,734 行，最后一块从 2560 起取 174 行。沿用 `--fast` 和同样检查。每层可运行 `python -B src/check_fast.py 9 6473` 等直接读源码核实全部达标补点、实际变换与错误注入。
3. 本轮已备好 `build/Layer9_*`、`build/Layer8_*` 和 `build/short7` 下的所有候选模块。重建命令为 `python -B src/stage_chain.py`，需要已有枚举结果。复核全部数据用 `python -B src/check_chain.py --staged`。该模式读三至十点候选文件和十一至十六点的收录文件，无须重新枚举。所有文件收录后再执行无参数的 `python -B src/check_chain.py` 仅复查正式源码数据。这些都是 Python 核查。
4. 八点层合并通过后，运行 `python -B src/trail_proof.py --dense` 与 `python -B src/double_proof.py --dense`，同在 `build/short7`。七点表含 1,826 个普通代表和 9 个五核额外代表。编译 4 个 `Trail7_*`、`Trail7`、5 个 `Trail6_*`、`TrailNormal`、`DoubleProof`，用两脚本的 `--dense --compare` 检查源码，并运行 `python -B src/check_roots.py`。双锚模块只依赖 `DoubleCheck`、`Trail7`，可以与六点分块交错。旧默认模式的七点行号不同，不要混用。
5. 最后导入 `TrailNormal` 与 `DoubleProof`，目标证明由 `Cert.Trail.both_of_dense ⟨Cert.Trail.normal, Cert.Trail.five, Cert.Trail.sixFrames⟩` 给出。维护 [check.ps1](../check.ps1) 的编译顺序、源码复查及公理声明，根入口按实际通过的模块导入。增量时可用 `.\check.ps1 -AuditOnly`，它重编根模块并检查已有子模块的公理。最终验收仍要求无额外前提的 `Triangles16.Conjecture ∧ Triangles16.ExtremalUnique`，执行 `.\check.ps1 -LeanOnly` 重新编译所有子模块后核对命题与公理。不要使用 `sorry`、`native_decide` 或新增公理。结束前确认未遗留编译进程。

### 第八轮进展和第九轮任务（历史）

[FORMALLY-PROVED] **十一点整表已验收。** [Layer11](../Triangles16/Layer11.lean) 共 18,542 行，`size` 确认长度，`verified` 证明每个表内代表都满足 `Safe 4`。十点表已通过下标 0–3071 的 3,072 行，余 8,661 行。十五至十二点已经验收。表的每一行安全，仍要通过前序路径把可能达到 97 的任意实平面点集连到这些行。**十六点上界和唯一性尚未取得无条件证明。**

[FORMALLY-PROVED] 第九轮请沿 [both_of_dense](../Triangles16/TrailBridge.lean) 继续。新证明 [seven_or_double](../Triangles16/SevenPrefix.lean) 允许在七点时要求至少 7 个三角形。新目标为 `Cert.Trail.DenseRoots` 的三项输入，普通路径、五点双锚核和六点双锚核。详见[形式化说明第十节](FORMALIZATION.md)和[实验记录](EXPERIMENTS.md)。

1. 只在本机 Windows 的项目根目录工作。先静读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录，再检查 `git status --short --branch`。四至八轮有大量本地未跟踪文件，务必保留。用 PowerShell 7 和已编译的同版本共享 Mathlib。最多同时两个 Lean 编译进程。禁止计算或验证任何哈希、指纹，只比较实际字节或字段，交接时保留此条。不安装、不操作其他项目、不联网或对外联系、不提交、不推送。
2. **下一块为十点下标 3072。** 用 `python -B src/grid_proof.py 10 3072 512 --reuse --fault --block --fast`。检查 `build` 内生成文件与目标文件，按已通过的块加入 `Triangles16` 并编译，核对实际字节。十点表共 11,733 行，最后一块由下标 11264 起取 469 行。接续九点 6,473 行、八点 2,734 行，均用 `--fast` 和 `short_seeds()` 路线。每层完成后运行 `python -B src/join_layer.py 10` 等，编译生成的合并文件。大表长度用逐块加法。新增验证器 `python -B src/check_fast.py 10 3072` 从已收录的 Lean 源码独立核查十点前 3,072 行，扩大时同步改行数。
3. 维护 [check.ps1](../check.ps1) 的编译顺序、源文件重建和公理审查，根模块按实际进度导入。十一点前 12,288 行用旧 `Grid.accept`，后 6,254 行用 `Grid.fastAccept`，二者都输出 `Grid.Checked`，无需重生成已通过的行。
4. 八点层通过后使用 **`python -B src/trail_proof.py --dense` 和 `python -B src/double_proof.py --dense`**，两者都写入 `build/short7`。按输出顺序编译 4 个 `Trail7_*`、`Trail7`、5 个 `Trail6_*`、`TrailNormal` 及 `DoubleProof`，再用各自的 `--dense --compare` 比对。新七点表含普通 1,826 类加五核额外 9 类。旧默认模式的七点行号不同，不应混用。此处已在 Python 复核实际坐标，尚未内核编译这些模块。
5. 优先接成 `Cert.Trail.both_of_dense ⟨Cert.Trail.normal, Cert.Trail.five, Cert.Trail.sixFrames⟩`。验收目标为根模块导出无任何前提的 `Triangles16.Conjecture ∧ Triangles16.ExtremalUnique`。执行 `.\check.ps1 -LeanOnly` 并核对最终命题和公理，不使用 `sorry`、`native_decide` 或新增公理。本轮只做增量编译及根模块核验。结束前确认没有遗留编译进程。

### 第七轮进展和第八轮任务（历史）

[FORMALLY-PROVED] **换删定理免去了共同锚点表的验算。** [choose_minimum_nine](../Triangles16/Exchange.lean) 证明对任意至少 17 分的九点集，总能选择一个最低度点，删除后至少有 12 分，且不会得到共同锚点分解。详见[形式化说明第九节](FORMALIZATION.md)。新的 [Cert.Trail.both_of_roots](../Triangles16/TrailBridge.lean) 只要求 `Cert.Trail.Roots` 的三个字段 `normal`、`five`、`six`。这是推荐路线。**16 点最大值为 97 且相似唯一仍未取得无条件证明。**

[FORMALLY-PROVED] 十五、十四、十三、十二点表已验收。十一点表 **0–7679，共 7,680 / 18,542 行**已由内核验证，起始门槛为 30。每个分块包含一个故意漏掉必要补点的拒绝测试。给出的 [9 个额外七点构型](../Triangles16/Trail7Extra.lean) 沿 12、17、23 分三道门槛均无法走通。由双锚框架到各代表的变换仍须验证。详见[实验记录](EXPERIMENTS.md)。

1. 只在本机 Windows 的项目根目录操作，先读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录，检查 `git status --short --branch`。保留四至七轮所有未跟踪的源码。用 PowerShell 7、共享同版本 Mathlib，同时最多两个 Lean 编译进程。禁止计算或核验任何哈希或指纹，按实际字节或字段直接比较，交接时保留本条。不安装、不操作其他项目、不对外联系、不提交、不推送。
2. **下一块从十一点下标 7680 开始，余 10,862 行。** `python -B src/grid_proof.py 11 7680 512 --reuse --fault --block` 生成到 `build`。检查内容，按原块方式加入 `Triangles16`，内核编译，按字节比较。十一点最后一块从 18432 开始，取 110 行。全层完成后用 `python -B src/join_layer.py 11` 检查定义与引用连续、生成合并文件。接着十、九、八点各 11,733、6,473、**2,734** 行。逐步维护 [check.ps1](../check.ps1) 的字节比对、编译顺序、根模块导入和公理检查。
3. [grid_proof.py](../src/grid_proof.py) 的 `short_seeds()` 是换删后普通和双锚所需的 2,734 行，全部落在快速网格。与旧表按坐标排序后的下标不同。旧路线的 `seeds()` 仍是 3,416 行，`--full-seeds` 可复查它，网格外的 516 行在旧路线仍要用 `Wide`。不要混用行号，不要用 232 行精筛表替代。新表 26,644 个达标位置覆盖原表全部 6,473 个九点代表。该数值为有限复算。
4. 八点表通过后，用 `python -B src/trail_proof.py` 生成 `build/roots` 中 26 个模块，依次编译 19 个 `Trail7_*`、`Trail7`、5 个 `Trail6_*`、`TrailNormal`。再用 `python -B src/double_proof.py` 生成 `build/trail7/DoubleProof.lean`。两者均可用 `--compare` 对比收录的源码。本轮仅重建数据，主证书还未能编译。[DoubleCheck](../Triangles16/DoubleCheck.lean) 的通用定理已通过。最后导入 `TrailNormal` 和 `DoubleProof`，目标由 `Cert.Trail.both_of_roots ⟨Cert.Trail.normal, Cert.Trail.five, Cert.Trail.sixFrames⟩` 给出。
5. 最终验收为根模块导出没有前提的 `Triangles16.Conjecture ∧ Triangles16.ExtremalUnique`，执行 `.\check.ps1 -LeanOnly` 并检查公理和原题。不能使用 `sorry`、`native_decide` 或额外公理。本轮是增量编译，未从头重编全部旧模块。各轮结束前查明没有遗留的编译进程。

### 第六轮进展和第七轮任务（历史）

[FORMALLY-PROVED] **任意 11 个互异实平面点的最大值恰为 43，且达到 43 时构型相似唯一。** 见 [ElevenProof](../Triangles16/ElevenProof.lean) 的 `maximum_eleven`、`classify_eleven` 和 [sample11](../Triangles16/ElevenTarget.lean)。这是独立的小规模复核。它只在十一点处分类达到 43 分的构型，不能代替主路线从 30 分开始的十一点表。

[FORMALLY-PROVED] 16 点主表已验收十五点 138 行、十四点 1,085 行、十三点 4,075 行、[十二点 8,360 行](../Triangles16/Layer12.lean)。十一点主表已验收下标 0–1535 的 1,536 行，仍余 17,006 行。[FourMore](../Triangles16/FourMore.lean) 给出十二点核与三个外点的充分条件和再加一点的分类。[实验记录](EXPERIMENTS.md) 有各层结果、负测试及开销。

[FORMALLY-PROVED] 优先看[形式化说明第六至八节](FORMALIZATION.md)、[Trail](../Triangles16/Trail.lean) 与 [TrailBridge](../Triangles16/TrailBridge.lean)。`Cert.Trail.both_of_sources` 只剩 `Cert.Trail.Sources` 这个前提，覆盖普通生成、双锚五核、双锚六核、共同锚点四项。可以绕开 `compact`、`normalGrowth` 和整张 `seeds` 的内核展开。原有 `both_of_safe` 和 `both_of_audit` 也可选，完成一条路线即可。**16 点的上界 97 与等号唯一性仍未得到无条件证明。**

1. 仅在本机 Windows 的项目根目录操作，先读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录，检查 `git status --short --branch`，保留四至六轮未跟踪的源码。使用 PowerShell 7 和本机共享的同版本 Mathlib，同时最多两个 Lean 编译进程。不安装、不操作其他项目、不提交、不推送、不对外联系。禁止计算或核验任何哈希或指纹，按实际字节或字段比较，交接时保留此条。
2. **下一块从十一点下标 1536 开始。** `python -B src/grid_proof.py 11 1536 512 --reuse --fault --block`，生成于本项目 `build`。检查内容，按已有块方式加入 `Triangles16`，内核编译并按字节复查。完整十一点主表为 18,542 行，最后截为下标 18432 起的 110 行。无多后继父行的块可去掉 `--fault`。完成后用 `python -B src/join_layer.py 11` 核对连续性和生成合并模块。同法接续十、九、八点。维护根模块、[check.ps1](../check.ps1) 的编译顺序、字节比较和公理检查。生成器继续使用 `Grid.Checked`，八点 516 个网格外分支由 `Wide` 回退处理，不得丢弃。
3. [check_sources.py](../src/check_sources.py) 从一个三角形重建普通路径，并先合并双锚框架。五核只比普通分支多 9 个七点类、22 个达标补点，六核多 14 个八点类，合并共同锚点后和原八点主表 3,416 类逐坐标一致。以上数字为有限实验。接入 Lean 时从 `Trail.fromEight` 转换已验证的八点行，参照 [eleven_cert.py](../src/eleven_cert.py) 用 `Trail.accept` 逆推三到七点并用 `Trail.start` 处理任意实坐标起始三角形。双锚与共同锚点仍要对实际列表中每个互异点数符合条件的候选验证变换，不能用行数相等替代。不要用 232 行精筛表替代主表。
4. 根模块的最终验收要求无额外前提的 `Triangles16.Conjecture ∧ Triangles16.ExtremalUnique`，运行 `.\check.ps1 -LeanOnly` 并审查命题与公理。禁用 `sorry`、`native_decide` 和新增公理。本轮只做增量编译、根模块及公理审查，不将运行时复算当作证明。按当次时间预算决定批次，停止前确保没有遗留的编译进程。

### 第五轮进展和下一步（历史）

[FORMALLY-PROVED] 已把后继检查从整张表排序改为逐行验证。入口是 [Safe](../Triangles16/Safe.lean) 的 `Cert.both_of_safe`。它要求每个 `L ∈ Cert.seeds` 都能相似到某个带有 `Safe 7 Q` 证明的整数代表 `Q`。与 `Cert.both_of_audit` 是两条可选路线，完成其一即可。**仍缺少无前提的最大值与唯一性定理。**

- [FORMALLY-PROVED] 十五点 138 行、[十四点 1,085 行](../Triangles16/Layer14.lean)、[十三点 4,075 行](../Triangles16/Layer13.lean)均已按表中每行验证。十二点已完成下标 0 到 2047 的 2,048 行，余下 6,312 行。各层的数字是外部给定表的行数，没有断言这些表含有全部可能的实平面构型。见 [实验记录](EXPERIMENTS.md)。
- [FORMALLY-PROVED] [GridExtension](../Triangles16/GridExtension.lean) 已覆盖含有一个已验收的至少 66 分十四点子集或至少 59 分十三点子集的十六点集。其余两点或三点的实坐标任意。无法由此直接判定任意 16 点。
- [FORMALLY-PROVED] [GridStep](../Triangles16/GridStep.lean) 允许每条边指定一个已验收的后继，逐点检查相似映射。[计数证明](FORMALIZATION.md) 通过三次自然数乘法同时计算补点重数，对所有达标位置验证是否列出。对生成器的坐标、变换和得分均未引入信任假设。
- [CERTIFIED-EXHAUSTIVE] [check_grid.py](../src/check_grid.py) 复查八至十四点表的 290,566 个达标位置及每个位置被单独删除时的拒绝行为。八点表中 516 行不能按本次算法放进 9×9 网格，均无达标后继，需走 [Wide](../Triangles16/Wide.lean) 的原坐标计数树。已试验其中 8 行，其他行尚无内核验算。不要从八点种子里丢弃网格外构型。

### 第六轮原计划（历史）

1. 继续在本机 Windows 的项目根目录工作。先读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录，检查 `git status --short --branch`。第四、五轮包含大量未跟踪文件，保留原状。PowerShell 7，复用已编译 Mathlib。最多同时两个 Lean 编译进程，不改其他项目，不安装、不提交、不推送、不对外联系。禁止计算或核验任何哈希或指纹，按实际字节或字段比较，向下一位 agent 交接时保留这条规则。
2. 从十二点下标 2048 继续。复用 [grid_proof.py](../src/grid_proof.py) 的 `--reuse --block` 生成器。例如 `python -B src/grid_proof.py 12 2048 512 --reuse --fault --block` 只在本项目 `build` 生成缺少的文件。没有包含多后继父行的块可省略 `--fault`。按已验收的块处理同层其余区间，最后截到 8,360 行，检查无遗漏。保留各块模块，在完整的 `Layer12.lean` 中导入它们并合并，供十一点用 `Layer12.r12_索引` 引用。九至十一点也可用同一模式。维护根模块、`check.ps1` 的编译顺序、字节对比及公理检查。耗时较大，按用户当次给出的时间预算选择分块数量。
3. 八点列表生成已支持三种来源与网格外回退。需要把实际 `seeds` 中的每个代表与已验收的八点行相连，或分支证明每个实际种子都有一个可用的后继证明。Python 层表数目吻合不能取代这一步。不要用只有 232 行的另一条筛选路线替代 3,416 行主表。关注 `normalGrowth`、`selectSeeds` 本身的展开成本，勿再单次暴力归约整张 `audit`。
4. 最终验收仍是根模块导出无前提 `Triangles16.Conjecture ∧ Triangles16.ExtremalUnique`，执行 `.\check.ps1 -LeanOnly` 并核对公理。不得使用 `sorry`、`native_decide` 或新公理。本轮仅采用增量编译与复核，详情见[实验记录](EXPERIMENTS.md)。

### 第五轮原计划（历史）

1. 在本机 Windows 的项目根目录继续。先读 [AGENTS.md](../AGENTS.md)、[AGENT.md](../AGENT.md) 和本记录，查看 `git status --short --branch`。第四轮成果仍在本地工作树，包含未跟踪的 Lean 文件，保留它们。用 PowerShell 7、原有 Mathlib 环境，最多两个 Lean 进程。禁止计算或核验哈希、指纹，直接比对字段或字节。未经授权不安装、不提交、不推送、不对外联系、不操作其他项目。
2. **先做一次能判断是否值得扩大规模的分块实验。** 读 [RunBlocks](../Triangles16/RunBlocks.lean) 与 [生成脚本](../src/block_proof.py)。已验收的十三点样本是下标 2875 和合并块 6、7。下一步选有多个不同后继的父行，测量时间、峰值内存和重复验算量。尝试让多个父行复用同一份已证明的子行，比较优化前后开销。故意删掉一条必要后继，确认内核拒绝。一次性全量试跑由操作者主动停止，不能据此断定机器或模型已到极限。
3. 从已证的十五点终层向前推进。用 `run_step` 证明父块，`run_cover` 合并有重叠的块。当前脚本仅支持九至十四点局部证明，还要证明所有必要父行均被覆盖，并接回八点普通、双锚及共同锚点三个来源。主路线合并后有 3,416 类，不能用另一条路线的 232 类直接替换。可经 `both_of_blocks` 或直接证明 `audit = true` 收尾。
4. **验收条件**为根模块导出无额外前提的 `Triangles16.Conjecture ∧ Triangles16.ExtremalUnique`。运行 `.\check.ps1 -LeanOnly`，核对最终命题和 `#print axioms`。不用 `sorry`、`native_decide` 或新增公理。若未完成，明确写出最小剩余命题、已覆盖范围和可复现的失败样例。

### 记录 LLM 能力边界

沿用 [实验记录](EXPERIMENTS.md)，每轮简记模型拿到了哪些输入、提出了什么可检验的预测、哪些步骤由人或其他模型提供、实际工具和资源开销、独立核验结果及错误修正。已有输入包括用户转交的 Pro 摘要、两份 C++ 和大表，第四轮 Lean 复算没有读取这些外部表。区分模型推理错误、程序实现错误、算力或时间开销，以及尚未测试的猜测。单题成功或失败都只说明这套条件下的表现。

## 第四轮进展（历史）

优先阅读 [本轮形式化](FORMALIZATION.md) 和 [FiniteRun](../Triangles16/FiniteRun.lean)。先前各轮保留为历史。核心结论的输入现已改为具体的有限计算。

- [FORMALLY-PROVED] [seed_list](../Triangles16/SeedList.lean) 和 `seeds_cover` 是两份八点列表的无条件覆盖定理。已经处理最大核、双锚、共同锚点、从实坐标到整数的变换以及补点、去重的正确性。普通、双锚、共同锚点依次见 [Advance](../Triangles16/Advance.lean)、[DoubleFrame](../Triangles16/DoubleFrame.lean)、[SharedFrame](../Triangles16/SharedFrame.lean)。
- [FORMALLY-PROVED] [classify_of_listed_deletion](../Triangles16/LastProof.lean) 对于可以单删回 138 个已知代表之一的所有实点集，给出 97 上界与等号唯一性。所有等号构型都可以相似到 `Witness.sample.map Witness.embed`。实际核验使用 4 个候选有理相似变换，每次逐点检查。
- [FORMALLY-PROVED] `Cert.both_of_audit` 只接受 `Cert.audit = true`，一并推出原题与 `ExtremalUnique`。[RunBlocks](../Triangles16/RunBlocks.lean) 证明可以分别验证子表并合并，终层 `terminal_run` 已通过。
- [CERTIFIED-EXHAUSTIVE] [整数框架复算](../src/check_frames.py) 无须导入云端程序。主路线放宽八点的筛选，普通 2,718、双锚 1,662、共同锚点 708 个相似类合并后 3,416 类。九点与十点的达标补点分别逐行对上本机已有 6,473、11,733 类。这里的枚举范围限于对应原始列表和阈值。
- [CONJECTURE / HEURISTIC] **全量内核证明仍未完成。** 之前提出的 232 类方案由 `rawSeeds` 表达，但主验算 `audit` 使用较宽的 `seeds`。不要把 232 当成主表行数，不要把 `lean --run` 的输出当成 `audit = true` 的内核证明。

[FORMALLY-PROVED] [TwoMore](../Triangles16/TwoMore.lean) 的 `classify_with_core14` 对包含一个给定 74 分十四点构型的任意十六点实平面集合，证明 97 上界以及达到 97 时的唯一性。它不假设全表已经验完。

[CERTIFIED-EXHAUSTIVE] 本轮 [Lean 分层复算](../src/Replay.lean) 已从单个三角形独立运行完毕，八至十五点依次保留 3,416、6,473、11,733、18,542、8,360、4,075、1,085、138 行，各层上界与末层包含检查均通过。[实验记录](EXPERIMENTS.md) 里还有两个通过内核的具体十三点分块。58 个子模块和根模块均已编译并核对依赖。

### 接下来的工作

1. 不要直接对整张 `audit` 反复运行单一的 `decide +kernel`。本机试跑约 192 秒 CPU、工作集约 3.8 GB 时因资源开销主动停止，没有得到证明或否证。研究分块验算，利用 `run_step` 将父行块的目标与下一层已证结果连接，`run_cover` 允许子表重叠，`both_of_blocks` 可分别接入三个八点来源。
2. [分块生成脚本](../src/block_proof.py) 从 `build/target` 的九至十四点指定行逆序构造后继证明。每个父行重新计算达标位置，并比对所有子行。给定父行的局部证明不能替代「所有起点都被覆盖」的证明。可优先改进重数树、规范化和跨层查找的开销，复用相同子行的证明。
3. 在本题本地 Windows 子仓库使用 PowerShell 7。复用已编译 Mathlib，尽量串行，最多两个 Lean 进程。使用 `.\check.ps1 -LeanOnly` 验收，另加 `-Replay` 可运行较慢的逐层实验。继续遵守 [AGENTS.md](../AGENTS.md)，禁止计算或核验哈希及指纹，按坐标、字段或字节直接核对。未经用户指示不要安装、提交、推送或接触其他项目。

## 第三轮进展（历史）

- [FORMALLY-PROVED] [四至八点上界](../Triangles16/SmallProof.lean)为 4、8、11、15、20。[九和十点上界](../Triangles16/TenProof.lean)为 28、35。三点出发的两张表已由 Lean 内核验算。对应 `Cert.small_valid`、`Cert.ten_valid`，不用论文的分类或上界。[检查器原理](UPPER_BOUND.md)见第 8 节。
- [FORMALLY-PROVED] [FilteredChecks.conjecture](../Triangles16/Filtered.lean) 是新的**条件**归约。需要覆盖所有符合要求的八点集、证明按最低度补回且符合保留要求的每一步、核实所保留的行均未超限。起点要求 `CanGrow` 和 `TwoSteps`，即两次都能补回有正度的最低度点，九点和十点门槛为 17 和 23。这里没有使用全体九点分类。
- [CERTIFIED-EXHAUSTIVE] 运行 `python -B src/filter_layers.py`，从 2,718 个八点候选和反向发现的 4 个补充构型中保留 232 个八点类，与 11,733 个十点类的 18,923 条反向双删路径按完整坐标逐类一致。八至十六点用保留条件筛出 30,118 行，写到本仓库 `build/filtered.txt`。这张表还没有逐步接入 Lean。
- [CERTIFIED-EXHAUSTIVE] [十五点表](../src/last_cert.py)中 138 个代表共有 13,592 种按父构型去重的新点位置。8 种达到 97 个三角形的扩展都与附录见证相似。余下情况是新点未参与任何三角形，分数不会提高。
- [FORMALLY-PROVED] [LastProof](../Triangles16/LastProof.lean) 的 `upper_of_listed_deletion` 已覆盖全部 138 行的任意实平面加点。若能证明每个至少 80 分的十五点集都与某一行相似，`conjecture_of_fifteen` 可推出原猜想。此处没有约化前提，不能无依据忽略孤点。终层 138 行的内核归约相对耗时，单独在本机用时约 6 分钟。
- [FORMALLY-PROVED] [obstruction](../Triangles16/Obstruction.lean) 把连续最低度删除首次产生孤点的情形限制到六至八点的九组数值，见[上界论证第 9 节](UPPER_BOUND.md)。是必要条件，仍需处理这些例外。
- [CONJECTURE / HEURISTIC] **尚未证明 16 点一般上界或唯一性。** 请保留第二轮的九点路线作独立备选。八点起步的难点见下。

### 后续优先事项

1. 检查 [EightStart](../Triangles16/EightStart.lean) 和 [Filtered](../Triangles16/Filtered.lean) 的正式前提。现有起始类来自已经能逐点生成的点集及九点表回查，不能用回查结果证明任意实坐标的起点都被覆盖。即使所有现有种子的实际得分均至少为 13，也不要擅自将 12 改为 13。
2. 八点以下按 12、8、5、3、2、1 反向删除时，有 11 类即使尝试所有最低度选择也走不完。放宽删点顺序后 232 类都能走完。先研究删点形成孤点的双生分支。度为 2 时可用已知的两个补点反解两外点，参照 [classify9.py](../src/classify9.py)。度为 1 时不能凭两个点确定相似变换，应利用后续真实补点条件继续约束。
3. [Certificate](../Triangles16/Certificate.lean) 与 [Sound](../Triangles16/Sound.lean) 用于未剪枝的完整补点表。若改用 `build/filtered.txt` 还需为最低度选择、`Needed` 等额外排除条件给出内核证据。不要把 Python 输出当作 Lean 证明。
4. 继续遵守 [AGENTS.md](../AGENTS.md)，严禁计算或核验哈希或指纹，直接比较字段或字节。只在本子仓库操作，使用 PowerShell 7，不安装、不提交、不推送、不动其他项目。优先串行运行 Lean，跨 PowerShell 会话的 Local 命名锁曾未同步。重新执行 `check.ps1` 前可分别用 `-SearchOnly`、`-LeanOnly` 限定工作范围。

## 第二轮完成后的状态（历史）

- [FORMALLY-PROVED] [Bridge](../Triangles16/Bridge.lean) 的 `high_pair_twelve` 和 `twelve_to_ten` 已从实平面原题定义直接证明，含全部几何、标色、混色计数与饱和排除，不再需要任何未证引理。
- [FORMALLY-PROVED] [Coverage](../Triangles16/Coverage.lean) 的 `coverage_16` 接受八至十五点上界，`conjecture_of_layers` 只接受逐层上界 `SearchBound`。[Catalogue](../Triangles16/Catalogue.lean) 的 `CatalogueChecks.conjecture` 由一张合格代表表推出最大值，`CatalogueChecks.extremal` 还要求最后一层只有指定代表。**三者都是有前提的归约。尚无原命题的无条件 Lean 证明。**
- [CERTIFIED-EXHAUSTIVE] [路径回查与候选代表表](EXPERIMENTS.md)已完成。重跑 `.\check.ps1 -SearchOnly` 会在本题生成 `build/catalogue.txt`，共 50,439 行。14 个例外逐个补点均至多达 22 分。16 点层仅一个 97 分代表。无外部提交或推送。

## 下一轮优先工作

1. 先读[上界论证第 7 节](UPPER_BOUND.md)与 `CatalogueChecks`。把候选表的整数坐标、无序三元组及有理相似变换证据接入 Lean。先用三至七点的 32 行测试，给出遗漏候选、错误坐标和错误分数等反例测试。核验 `start`、`bound`、`step` 以及最后一层条件。不能以外部程序成功退出代替证明。
2. 独立处理 `nine`。它范围是所有无孤点且至少 17 分的九点实平面点集。原文命题 18 与十四个例外的逐类检查仍有区别，现有 `src/classify9.py` 依赖小核排除与双补点归约。可尝试证明该分类或替代它。三至八点短路线不能替代生成九点层的完整路线。
3. 本机在本子仓库用 PowerShell 7 与 `.\check.ps1 -LeanOnly` 验收。继续遵守 [AGENTS.md](../AGENTS.md)，禁止计算或校验哈希及指纹，直接核对字节或字段。仅在用户明确要求或直接比较无法满足任务且已说明原因时例外。不安装、不提交、不推送、不动其他项目。

## 研究首轮完成后的状态（历史）

- [FORMALLY-PROVED] `Triangles16.attainable_97` 已核验原命题中的可达性。另有 `apex_quarter`、`two_apices`、`Parity.saturation`、`Parity.no_diagonals` 分别承担旋转、中点等式、条件算术及无复用分配的排除。根模块和公理检查通过。一般上界尚未通过 Lean。
- [CERTIFIED-EXHAUSTIVE] [实验记录](EXPERIMENTS.md)列明有限范围。用两个程序重放 3 到 16 点的研究参数，九点引入 14 个例外，最后只剩 97 的一个相似类。15 点门槛是 79。另从 6、7 点核还原了论文的 209 和 13,907 类候选，匹配附录的 12+2 类。
- [CONJECTURE / HEURISTIC] 优先读[候选上界论证](UPPER_BOUND.md)。旧阈值在 11 点处无法直接降低。通过 12 点正则分支与两层标色尝试补齐。不要预设 11 点层覆盖所有 30 分构型。

## 首轮列出的后续工作（历史）

1. 在本子仓库用 PowerShell 7 运行 `.\check.ps1 -LeanOnly` 或 `.\check.ps1 -SearchOnly`。脚本只写本题 `build/` 中的生成文件，读取已有 Mathlib，不需要新装依赖。工作区外层与另一课题保持不变。
2. 下一项可独立验收的目标是把「12 点均为度 10、共度至多 2 不可能」连成一个 Lean 定理。缺少有理线性投影和整数标色、四点旋转轨道界、混色计数与两个补点构成正方形后给出无复用单射的桥接。标号允许重合，几何计数一律保留原始点。
3. 继续形式化最低度删除、九点起始分类与逐层相似类覆盖。要以内核可核验的枚举证书或独立数学替代论证补齐一般上界，不得用外部程序退出码作 Lean 公理。先对新引理做小规模反例测试。

继续遵守 [AGENTS.md](../AGENTS.md)。不得计算或校验哈希或指纹，比较时直接核对字段或字节。只有用户明确要求或直接比较无法满足任务且已说明理由时例外。未提交、未推送，研究文件仅在本机。

## 历史记录

[CONJECTURE / HEURISTIC] 2026-12-19 初始化时，已完成选题与仓库初始化。当时尚未开始求解，没有本地验证过的见证、枚举或证明。下文为当时记录。

## 初始化环境（历史）

初始化时只在此项目中操作，使用 Windows 和 PowerShell 7。当时尚未提交或推送。

初始化检查已通过 Lean 4.33.1 语法解析、Lake 配置文件的 TOML 解析和文档本地链接检查。已核对三个导入模块在 Mathlib v4.33.1 中存在。未安装依赖，未运行 `lake build`，尚未做 Lean 类型检查。

## 初始化时的问题（历史）

任意 16 个互异平面点能产生的等腰直角三角形的最大数是否恰为 97？精确口径见 [README](../README.md) 和 [Lean 命题](../Triangles16/Statement.lean)。研究允许推翻猜测。只找到 97 个的例子仍缺一般上界。

- [2011 年原文表 1 与图 6](https://arxiv.org/pdf/1102.5347#page=14) 给出下界 97。[OEIS A186926](https://oeis.org/A186926) 收录猜测值。
- [Kurz 2026-12-07 修订稿，定理 19、表 2](https://arxiv.org/pdf/2112.12716v2#page=13) 给出 97 至 100 的范围。85 与极值构型唯一性只适用于 15 点。[附录 A](https://arxiv.org/pdf/2112.12716v2#page=44) 列有 16 点构型。
- 截至本次调研，未在所查公开资料中找到该特例的完整解答或同题解题声明。未独立验证论文中的计算。

## 用户要求开始研究后

1. 核对文献是否更新、题意与 Lean 声明是否一致。先确认同版本共享 Mathlib 是否可用，不自动安装依赖。
2. 从原图转录一个 16 点样例，保留出处和坐标约定。建立独立校验与对拍，按 [课题规则](../AGENT.md) 区分样例与一般性结论。
3. 记录实验输入、结果、限制和下一步。在未做计算实验和反例扫描前不开始撰写证明。

继续遵守 [AGENTS.md](../AGENTS.md)。不计算或验证哈希及指纹，常规比较直接核对字节或字段。只有用户明确要求或直接比较无法满足任务且已说明理由时例外。未经明确授权不提交、不推送。
