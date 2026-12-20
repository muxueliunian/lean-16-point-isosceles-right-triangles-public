# 云端复验 16 点结论

## 全量复验结果

[FORMALLY-PROVED] 云端复验报告确认，原题的 198 个 Lean 模块全部从源码重编通过。对任意 16 个互异实平面点，等腰直角三角形的最大数为 **97**，所有等号构型在允许镜像的相似变换下唯一。

本记录依据复验执行者提供的云端报告整理。报告对应本次文档更新前的 `main`，此次更新没有改动证明、数据或验收脚本。报告中的两个日志路径为 `build/rebuild-full.log` 和 `build/check-chain.log`，原始日志未随仓库分发。

| 项目 | 云端结果 |
| --- | --- |
| 工具链 | Lean 4.33.1，Mathlib v4.33.1 |
| 输入核对 | 245 个文件与当时的 `main` 逐字节一致 |
| 依赖 | 下载并解压 8,690 个 Mathlib 缓存文件 |
| 本题编译 | 198/198 通过，包含根模块和 197 个子模块，复用本题旧编译产物 0 个 |
| 有限数据复算 | [check_chain.py](../src/check_chain.py) 通过，用时 48.563 秒 |
| Lean 重编与审查 | 8,862.3 秒，约 2 小时 27 分 42 秒，退出码 0 |
| 最终验收 | 主定理类型与题意复核通过，5/5 项公理检查通过 |

### 核对的结论

[主定理](../Triangles16.lean)没有额外假设。报告中的类型为

```lean
Triangles16.maximum_sixteen_unique :
  Triangles16.Conjecture ∧ Triangles16.ExtremalUnique
```

[题意复核](../src/Verify16.lean)用三边平方分别为 $d,d,2d$ 且 $d>0$ 的判据重新计数无序三点子集，并明确要求任意两组满分点之间有一个全平面双射，使所有点对的距离平方按同一正比例变化。此项复核使用主证明。

下列五个声明的 `#print axioms` 均只列出 `[propext, Classical.choice, Quot.sound]`。报告未发现 `sorry`、`admit`、`native_decide` 或新增公理。

- `Triangles16.maximum_sixteen_unique`
- `Triangles16.upper_sixteen`
- `Triangles16.classify_sixteen`
- `Triangles16.similar_extremizers`
- `Verify16.result`

本机第十轮的 [217 项检查](EXPERIMENTS.md)覆盖多条中间引理，复用了已有子模块。云端从头构建同一套证明，再检查上述五个声明。两次验收共同支持可复现性，不代表另有一套独立的上界证明或已完成同行评议。

### 报告中的核心命令

```bash
lake exe cache get
python3 -B src/rebuild.py --plan
python3 -B src/check_chain.py
lake env python3 -B src/rebuild.py --jobs 2
```

报告摘录的最后一行如下。

```text
源码重编、题意与公理核验通过，本次用时 8862.3 秒。
```

## 如何再次复验

在当前仓库的 `main` 上开新任务。云端需要能读到完整源码，具备 Python 3.10 或更新版本、Lean 4.33.1 及匹配的 Mathlib。部署时要给依赖下载预留网络权限或预装依赖。一次任务的资源或时长可能不够，先看实际限制。

## 可直接复制给云端 Codex

```text
只在这个仓库的云端工作副本复验，不改数学定义、证明或源码，不提交、不推送、不发布、不联系外部人员。用简体中文汇报。先读 AGENTS.md、AGENT.md、docs/HANDOFF.md 和 docs/CLOUD.md。旧轮次中仅限本机 Windows 的操作范围不适用于这次明确授权的云端复验。禁止计算或核验任何哈希或指纹，只比较实际字节或字段。交接时保留这条限制。最多同时运行两个 Lean 编译进程。

检查 main 包含 Triangles16.lean 中的 maximum_sixteen_unique、src/Verify16.lean 和 src/rebuild.py。核对题意，适用于任意 16 个互异实平面点，计数全部无序三点子集，可以共享边与顶点。目标是最大值 97，且任意两组满分点之间存在按同一正比例缩放距离的全平面双射，允许镜像。

使用仓库指定的 Lean 4.33.1 和 Mathlib v4.33.1。先查是否已有匹配的工具链和库。有则复用，缺依赖时仅按项目配置准备，在允许依赖下载的环境中用 lake update 和 lake exe cache get 取得 Mathlib 的预编译缓存，避免从源码编译 Mathlib。若依赖、运行时限、内存或网络阻止验证，报告具体障碍，禁止用占位证明或降低要求绕过。

执行 python3 -B src/rebuild.py --plan，核对共 198 个模块。执行 python3 -B src/check_chain.py 独立复算有限数据。然后在仓库根目录运行 lake env python3 -B src/rebuild.py，资源允许时可加 --jobs 2。首次用全新 build/rebuild 目录，禁止带入本机或其他任务的本题编译缓存。长任务中断后，仅在同一工作副本、同一依赖环境、可信且完整保留本轮产物时才加 --resume。若工作环境已丢失，需要重新开始。不能把 --plan、Python 复算或部分编译当成完整验收。

核对 Triangles16.maximum_sixteen_unique 的类型精确为 Triangles16.Conjecture ∧ Triangles16.ExtremalUnique，检查 src/Verify16.lean 用三边平方重新表述的 Verify16.result，检查公理只能是 propext、Classical.choice、Quot.sound 的子集。不得使用 sorry、admit、native_decide 或新增公理。请给出实际命令、通过模块数、耗时、最后的命题与公理输出。失败时附第一个错误和最后通过的模块。只在整条链实际成功后报告云端全量复现通过。
```

## 核验边界

[复验脚本](../src/rebuild.py)从源码读取导入关系，逐个调用 Lean。复验结果写入本题的 `build/rebuild`。默认串行，指定 `--jobs 2` 后也会单独编译内存占用较大的 `LastCheck`。续跑直接比对输入文件的字节，仅在同一可信环境使用。脚本不能鉴别第三方提供的预编译文件是否可靠。
