# 拉马努金级数对数渐近系数的精确 3 进赋值

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25425515.svg)](https://doi.org/10.5281/zenodo.25425515)

**JanaHesse580** · [v0.3.0](https://github.com/janahesse580-star/ramanujan-3adic-asymptotics/releases/tag/v0.3.0) · [English](README.md) · [论文](paper/ramanujan-3adic.pdf) · [Lean 定理](Ramanujan.lean)

**全阶结论已在 Lean 4 中证明。** 论文第 1 节给出定理，第 6 节说明核验范围。结论针对实数 t 从右侧趋于 0。原始函数是 F(q) = Σ q^(n(n+1)/2)/(q;q)ₙ²，n 从 0 起。令 d = √5 取正根，R = ℤ[d,1/10]。

扣掉 π²/(5t) 和 log(t/(2πd))/2 后，log F(exp(−t)) 的渐近系数唯一。c₀ = 0，c₁ = d/40。每个 k ≥ 1 都有 cₖ ≠ 0、v₃(cₖ) = −v₃(k!)。k!cₖ 属于 R，模 3R 的余数在 k = 1 时为 d，在偶数阶 k ≥ 2 时为 1，在奇数阶 k ≥ 3 时为 −d。

## 先检查定理类型

在 `Ramanujan.lean` 中查找下列定理。完整名字带前缀 `Ramanujan.Analytic.`。同名的检查结果也已写在 `logs/clean-build.txt`。

- `explicit_statement` 在类型中展开原始求和式、实对数、每一阶的余项界和整数形式的余数。它给出存在唯一的实系数列，并对任意满足展开的系数列给出结论。
- `original_result` 证明原函数去掉两个奇异项后的展开存在唯一，给出 k ≥ 2 时非零性、精确赋值和模 3 余数。
- `positive_orders` 将非零性和赋值等式扩展到 k ≥ 1。一次项的确切数值与余数见 `Ramanujan.regular_linear` 和 `Ramanujan.regular_one_residue`。
- `eta_and_theta` 在 `Ramanujan/Identities.lean` 中证明三个变换。带有前提的中间定理为 `original_result_of_identities`，可在 `Ramanujan/Reduction.lean` 查看。根文件已经把三个证明作为实参传入。最终定理不需要任何未证明的变换公式、渐近估计或系数假设。

`HasThreeOrder x z` 表示存在 R 中不被 3 整除的 u、v，使得 x·ι(v) = 3^z·ι(u)，其中 ι 取 √5 的正实嵌入。由 `rho_kernel` 及 `realEmb_injective`，它刻画二次域中元素在 (3) 处的归一化赋值。`explicit_statement` 的整数结论还可绕开这个定义，直接读作 k!cₖ = rₖ + 3(A+B√5)/10^M。

本项目采用偶次矩与有限差分插值，算术部分用模 (3,X³) 的微分算子。本文只讨论这一个级数在实轴上的对数渐近系数。

## 文件导航

下表除根文件和工具外，模块均位于 `Ramanujan/`，扩展名为 `.lean`。

| 路径或模块 | 内容 |
| --- | --- |
| `Ramanujan.lean` | 原函数的三个无条件定理、一次项与显式余数 |
| `Decay`，`Inputs`，`EtaTail`，`ThetaTail`，`TinyCalc`，`ShiftDecay` | 变换恒等式的定义与任意阶误差估计 |
| `PentStep`，`Pentagonal`，`EtaRegroup`，`Eta` | 五边形数公式与欧拉乘积的模变换 |
| `Gauss`，`GaussPair`，`GaussFive` | 交错高斯和、配对、theta 余项 |
| `RogersDefs`，`RogersStep`，`RogersLimit`，`RogersSpecial` | Rogers–Ramanujan 双边级数的相消公式、极限比较与初值 |
| `ThetaEnd`，`Identities`，`Reduction` | 归一化，三条变换的证明，以及如何接回真实函数 |
| `LinearTerm`，`Explicit` | 一次项的值与赋值、清去 10 的幂后的整数等式 |
| `QSum`，`Original`，`WatsonDefs`，`Euler`，`Lattice`，`Alternating`，`Watson` | 实级数、乘积、双重求和、变换公式 |
| `Balance`，`Point`，`Moment`，`RawMoments`，`SqrtError`，`Taylor`，`Bridge` | 偶次矩、平方根余项、期望与差分、真实半整数比值 |
| `Approx`，`Diagonal`，`Fifth`，`IntApprox`，`Transfer` | 渐近展开、截断相容、五次根与递推 |
| `TimeDefs`，`TimeCalc`，`TimeUnique`，`ExpFormal`，`ExpEstimate`，`Transport`，`Normalize` | 实变量换元、取对数与原函数归一化 |
| `Roots`，`Family`，`Interpolation`，`Seed`，`Jet`，`Flow` | 形式根、整数和半整数参数、低阶同余与任意阶导数 |
| `Model`，`Kernel`，`Embedding`，`Order`，`Arithmetic` | 环与实嵌入、模 3 同态、精确赋值及形式算术主定理 |
| `Audit.lean`，`Replay.lean`，`logs/` | 定理类型、公理合集、内核重放与交叉检查日志 |
| `paper/` | 论文 PDF 与 LaTeX 源码。在该目录执行两次 `xelatex main.tex` 或一次 `tectonic main.tex`。 |

## 如何核验

解压并进入项目根目录。以下命令使用 Bash。文件校验可在 Linux 上用 `sha256sum -c SHA256SUMS.txt`，在 macOS 上用 `shasum -a 256 -c SHA256SUMS.txt`。

### 以 Lake 获取依赖

需要可用的 elan、Git、网络连接及足够的缓存空间。Lean 由 `lean-toolchain` 固定为 v4.19.0。mathlib 的版本为 v4.19.0，提交为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。仓库与依赖版本见 `lake-manifest.json`。

```bash
lake exe cache get
bash verify.sh
```

如需减少缓存下载量，可以把第一行换成下面的按需命令。

```bash
lake exe cache get $(awk '/^import Mathlib/{print $2}' Ramanujan/*.lean | sort -u)
```

### 使用已有的 mathlib 构建

原始构建日志对应 Linux x86_64、Lean 4.19.0 官方二进制和预备好的 mathlib 依赖及缓存。压缩包不含 Lean 发行版、mathlib 或项目的 .olean 文件。若已有同版本的 mathlib 构建，可将 MATHLIB_DIR 设为 mathlib 根目录的绝对路径，使 lean 命令指向对应版本，然后执行以下命令。

```bash
bash verify-local.sh "$MATHLIB_DIR"
```

若已经设置好 LEAN_PATH，可直接运行 `bash verify.sh --prepared`。脚本每次都会新建临时目录，只复制项目源文件。每个证明模块都启用警告视为错误，然后检查公理依赖与重放结果。最后必须看到这一行。

```text
PASS: build, axiom audit and project replay.
```

项目含 60 个项目模块，共 567 条定理声明，计入自动生成的辅助定理。没有新增公理、`sorry`、`admit` 或 `native_decide`。全部定理的传递公理合集只有 `propext`、`Classical.choice`、`Quot.sound`。在仅预载外部依赖的环境中，Lean 内核重放了干净构建中 679 条声明中的 659 条，覆盖全部定理。其余 20 条均是编译器生成的 `_cstage` 辅助代码。重放沿用同一个 Lean 内核，未单独重放全部 mathlib 依赖。

随附的两份原始构建日志均使用 `verify-local.sh`。第一次在项目源目录运行，第二次在核心源码压缩包解压后运行。两次都由脚本创建空的编译目录。`logs/clean-build.txt` 与 `logs/unpacked-build.txt` 逐字节一致。交付前比对了最终包中全部 Lean 源码、配置、脚本与实际复编版本。SHA256SUMS.txt 覆盖除清单本身以外的全部文件。

在 Windows 上用相同版本从空目录重编了全部模块，并执行原始的公理审计与重放程序。[新日志](logs/windows-build.txt) 与原 Linux 记录的审计和重放结果逐行一致，详见[比对记录](logs/comparison.json)。

## 可选的交叉检查

```bash
python3 checks/exact.py 64
python3 checks/direct.py
python3 checks/identities.py
```

第一项只依赖 Python 3.8 及以上版本的标准库，用精确分数复核至第 64 阶。第二项用 mpmath 1.3.0，以 90 位十进制工作精度直接计算原级数，逐项扣除到 c₈。第三项以 110 位工作精度在八个 t 值上比较 Watson 变换及三条解析恒等式的两边。这些检查用于排查符号、指数与常数，没有用区间算法认证误差，也不承担全阶证明。请保留 Python 的断言检查。

## 参照材料

- [N. H. Zhou，§1.1](https://arxiv.org/html/2605.05094v2#S1.SS1) 给出原式、渐近展开的归一化、Watson 变换和欧拉乘积变换。本文使用该版本的符号作为题意对照。
- [mathlib v4.19.0 的高斯 Poisson 求和](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean) 提供 `Complex.tsum_exp_neg_quadratic`，项目据此推导实轴上需要的变换公式。

- [Parry 定理 3.1](https://arxiv.org/pdf/1512.07436#page=2) 陈述了无穷多项非零。本文在每个正阶求出乘以阶乘后的非零余数，不依赖该文的发散性论证。
- [Garoufalidis 与 Zagier](https://arxiv.org/abs/1812.07690) 给出一般 Nahm 和的渐近展开。[Helminen 第 3 节](https://github.com/jounih/deformed-nahm-duality/blob/main/main.tex#L242-L249) 的公式特化后包含本题的二阶和三阶系数。

## 署名与许可

引用本次证明和预印本时，请使用 [v0.3.0 的 DOI 10.5281/zenodo.25425515](https://doi.org/10.5281/zenodo.25425515)。如需跟踪后续版本，可使用[全版本 DOI 10.5281/zenodo.25425514](https://doi.org/10.5281/zenodo.25425514)。引用格式见 [CITATION.cff](CITATION.cff) 和[英文说明中的 BibTeX](README.md#citation-and-scope)。

本预印本由 JanaHesse580 署名，OpenAI 的 ChatGPT 和 Codex 参与数学推导、Lean 形式化、复核和文稿整理。本文不主张研究优先权，未声称通过同行评审。

代码与构建脚本采用 [MIT](LICENSE)，论文与文档采用 [CC BY 4.0](LICENSE-paper.md)。
