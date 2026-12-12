# 环面簇的 Lean 4 形式化

[English](README.md) · [模块索引](docs/MODULES.md) · [来源与致谢](SOURCES.md) · [相关项目](#相关项目)

> [!WARNING]
> **本仓库完全未经人工审查。**
> 本项目由 GPT-6.1 Sol、GPT-6.2 Astra 和 GPT-6.3 Astra 制作并自行检验。

本项目基于 [Lean 4](https://github.com/leanprover/lean4) 和 [Mathlib](https://github.com/leanprover-community/mathlib4) 构建，部分模块直接采用或改编了 [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) 的代码。具体文件见[来源与致谢](SOURCES.md)。

项目以 Cox、Little 和 Schenck 的《Toric Varieties》为主线，整理格、锥、扇、仿射与射影环面簇、除子、层和上同调等对象的定义、定理陈述与证明。

**当前仍在建设中。** 遇到 `def … : Prop` 时，请先把它视为一个数学命题。要确认结论成立，还需要找到对应的证明，核对假设、语义和公理依赖。`FullBook` 表示全书方向的工作入口，章节并未全部证明完成。

## 运行

先安装 [Elan](https://github.com/leanprover/elan)。在项目根目录执行以下命令，可复用 Mathlib 的预编译缓存。

```sh
lake exe cache get
lake build Toric
```

如只想从小模块开始，可以运行 `lake build +Toric.Saturation`，阅读[饱和化](Toric/Saturation.lean)在指定环境幺半群中的定义，再看[格点锥](Toric/Cone.lean)与 [Gordan 引理](Toric/Gordan.lean)。

## 模块范围

- [默认入口](Toric.lean)加载 [Toric.FullBook](Toric/FullBook.lean)。后者含自身在内共依赖 425 个本项目模块，发布时均有与当前源码摘要匹配的历史编译成功记录。
- [第一章](Toric/CLS/Chapter01.lean)和[第二章](Toric/CLS/Chapter02.lean)分别整理仿射理论与多面体、射影构造。后续章节按专题组织。
- 原仿射入口保存在 [Toric.AffineEntry](Toric/AffineEntry.lean)。[标准射影空间](Toric/FullBook/StandardProjectiveSpaces.lean)可独立构建，尚未并入默认入口。
- [模块索引](docs/MODULES.md)区分默认入口和独立文件。历史编译记录只说明当时编译器接受了对应文件，不能据此判定原书证明覆盖率。请对新签出的版本另外进行干净构建。

## 相关项目

| 项目 | 与本仓库的关系 |
| --- | --- |
| [Tau Ceti（TC）](https://github.com/TauCetiProject/TauCeti) | 其[环面几何库](https://github.com/TauCetiProject/TauCeti/tree/main/TauCeti/Geometry/Toric)涵盖锥、扇和环面簇。我们已向该项目提交下方两项改动。 |
| [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) | 本仓库采用或改编了其中关于分次商环、深度和层的部分 Lean 代码。[来源与致谢](SOURCES.md)列出了具体文件、版本及许可证。 |
| [The Stacks Project](https://stacks.math.columbia.edu/) | 交换代数和代数几何的数学参考资料。 |
| [YaelDillies/toric](https://github.com/YaelDillies/toric) · [Formal Frontier](https://github.com/FormalFrontier/toric-ideals) · [Bondal–Thomsen](https://github.com/AxiomMath/BondalThomsen) | 三个独立的 Lean 项目，分别研究环面簇、环面理想和例外序列。 |

### 向 Tau Ceti 提交的改动

两项 PR 均对应 [Gröbner 几何路线图 §2.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/e792e2a93c885eb3cdbe1d0f856785bee7721cdc/TauCetiRoadmap/GroebnerGeometry/README.md#L403-L419)，使用 Tau Ceti 的原生定义。本仓库的构建不依赖 Tau Ceti。

| 本仓库的相关模块 | Tau Ceti PR |
| --- | --- |
| [半群代数的表示](Toric/Presentation.lean) | [#58781](https://github.com/TauCetiProject/TauCeti/pull/58781) 证明单项式代换如何诱导环面理想商环之间的映射。 |
| [单项式局部化](Toric/Localization.lean) | [#58783](https://github.com/TauCetiProject/TauCeti/pull/58783) 将半群代数映射延拓为群代数映射，证明这一构造保持恒等映射与复合。 |

## 参与方式

建议每个 PR 围绕一条明确的数学目标。附上来源定位、前置条件、完整 Lean 声明名与本次构建命令。证明时保留命题原有范围，记录采用的约定及其与教材的差异。新增主要结论请说明 `#print axioms` 的检查结果。
