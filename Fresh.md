# 从公开源码重新核验

本轮取自 [GitHub 提交 1e7691a](https://github.com/zxc676767/free-peak-stability/tree/1e7691a673ff1136e1605cafa1c382905d227a7e)。源包共 3,408 个文件，下载时 ZIP 的 SHA-256 为 959167d9e4e1c5fb5becaeafd271a4b3157dd868c1f5edd05f4ac84de210412c。下载后先将每个文件与远端 Git 树的 blob 摘要对照，并另行核对源包内的 SHA-256 清单。下载的存档只用于确认输入版本，检查输出从全空目录生成。发布目录不复制来源版本的 logs 目录。

## 构建范围

[环境和版本](logs/fresh/config.json)记录 Lean 4.19.0 及九个依赖版本。预编译的第三方库包括固定提交的 mathlib 和其依赖。项目源码自身从零构建。检验启动时不继承原有 Lean、Lake 或 elan 路径，搜索路径只含空对象目录、锁定的第三方库和 Lean 自带库。采用 Lean 命令行编译，按导入关系调度，每个模块单独启动一次 Lean 并输出一个对象文件。

- [库模块记录](logs/fresh/events.jsonl)含 3,254 个证明模块及 Planar 总入口。[其余编译记录](logs/fresh/scan.ndjson)含 30 个仓库检查或导出文件，以及 16 个自动生成的逐批审计程序。每条记录包括源码摘要、对象摘要、起止时刻和退出状态。发布包省略编译产物。库的 15 份提示输出另存于 logs/fresh/messages，均为信息级输出。
- 前 13 批与后 3 批同样重跑。原有五个传递公理审计程序为 [ProofAudit](ProofAudit.lean)、[EnvelopeAudit](EnvelopeAudit.lean)、[Section7Audit](Section7Audit.lean)、[Section73Audit](Section73Audit.lean) 和 [GlobalAudit](GlobalAudit.lean)。原程序的模块划分与内核重放并不完全相同。
- 为逐批对照，[FreshAudit.py](FreshAudit.py) 从各 Replay 文件读取确切模块名，按四份命题索引列出该批公开定理，并以 GlobalAudit 的检查逻辑生成该批程序。它抓取模块中所有安全声明，包括私有定理和生成的定理，沿传递依赖收集公理。白名单只含 propext、Classical.choice、Quot.sound。导入的上游模块可以提供依赖，但不重复计入该批根声明。
- 内核重放只预先导入该批以外的依赖，若发现待验证模块已在基础环境中则报错。逐批检查定理数相同、声明数差异仅来自列明的非定理辅助定义。重复生成且类型相同的证明另取新名核验。最后三列分别表示全部定理声明、未重放的编译器辅助声明、用新名字重放的重复证明。公开命题数是索引条目数，包含 1,383 个逐盒验证定理。

## 逐批核对

表中审计和重放分别链接本次新输出。[机器可读分批表](logs/fresh/batches.tsv)与[未重放的编译器辅助声明](logs/fresh/compiler-helpers.txt)可独立核对。

| 批次 | 证明模块 | 公开命题 | 审计声明 | 重放声明 | 定理声明 | 辅助声明 | 新名重放 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 91 | 685 | [1383](logs/axioms-01.log) | [1383](logs/proof-replay1.log) | 1074 | 0 | 6 |
| 2 | 1388 | 5332 | [10304](logs/axioms-02.log) | [10302](logs/proof-replay2.log) | 7892 | 2 | 97 |
| 3 | 164 | 498 | [1062](logs/axioms-03.log) | [1062](logs/proof-replay3.log) | 784 | 0 | 5 |
| 4 | 387 | 1064 | [2176](logs/axioms-04.log) | [2174](logs/proof-replay4.log) | 1633 | 2 | 11 |
| 5 | 179 | 520 | [979](logs/axioms-05.log) | [979](logs/proof-replay5.log) | 798 | 0 | 8 |
| 6 | 127 | 342 | [711](logs/axioms-06.log) | [711](logs/proof-replay6.log) | 571 | 0 | 8 |
| 7 | 106 | 326 | [522](logs/axioms-07.log) | [522](logs/proof-replay7.log) | 439 | 0 | 3 |
| 8 | 129 | 393 | [734](logs/axioms-08.log) | [734](logs/proof-replay8.log) | 620 | 0 | 6 |
| 9 | 78 | 252 | [452](logs/axioms-09.log) | [452](logs/proof-replay9.log) | 386 | 0 | 2 |
| 10 | 110 | 309 | [679](logs/axioms-10.log) | [679](logs/proof-replay10.log) | 553 | 0 | 4 |
| 11 | 83 | 234 | [352](logs/axioms-11.log) | [352](logs/proof-replay11.log) | 310 | 0 | 4 |
| 12 | 84 | 215 | [376](logs/axioms-12.log) | [376](logs/proof-replay12.log) | 312 | 0 | 5 |
| 13 | 117 | 353 | [641](logs/axioms-13.log) | [641](logs/proof-replay13.log) | 525 | 0 | 10 |
| 14 | 37 | 192 | [401](logs/axioms-14.log) | [401](logs/proof-replay14.log) | 298 | 0 | 3 |
| 15 | 125 | 1927 | [3905](logs/axioms-15.log) | [3903](logs/proof-replay15.log) | 3537 | 2 | 4 |
| 16 | 49 | 242 | [503](logs/axioms-16.log) | [503](logs/proof-replay16.log) | 363 | 0 | 3 |
| 合计 | 3254 | 12884 | 25180 | 25174 | 20095 | 6 | 179 |

## 主文与补稿逐项复核

[按结果编号查阅](Coverage.md) · [第 1 至 4 节](Check14.md) · [第 5 至 7 节](Check57.md) · [第 8 节](Check8.md)

这三份核对记录覆盖主文 29 个编号结果。CheckBundle 逐篇重新读取 TeX 环境，将类型、章节和编号与各表对照。合订本其余 20 篇的 108 个编号条目、独立补稿的三项声明及具体形式化边界见[补稿核对](Extra.md)。Lean 检验的是形式化命题的证明。正文的文字、图示、文献关系和未单独形式化的替代论证仍须结合数学推理判断。不同证明路线与额外的表述范围在逐项记录中注明。

## 复现

使用 Python 3.11 或更高版本和锁定的工具链。可先在解压后的仓库根目录运行 python CheckBundle.py，核验发布时的摘要、索引、逐批数据和有理数估计。重新执行证明请在同一目录按下列步骤操作。需要 Git、Lean 4.19.0、仓库中 lake-manifest.json 对应的第三方库及其对象。下面给出 PowerShell 示例，路径变量应指向本机安装位置。目录名称可以更改，每次重建使用新的空输出目录。

```powershell
python -B Rebuild.py . ..\new-run $LeanBin $Mathlib 6
python -B FreshAudit.py . ..\new-run $LeanBin $Mathlib 6
python -B CheckFresh.py . ..\new-run
```

[Rebuild.py](Rebuild.py) 检查依赖提交并构建库。[FreshAudit.py](FreshAudit.py) 可在库编译期间另开终端执行，待前置模块完工才启动各项检查。[CheckFresh.py](CheckFresh.py) 核对本次输出的所有源码与对象摘要、先后关系、审计口径和十六批内核记录。[CollectFresh.py](CollectFresh.py) 可将已验证的结果导入另一个同源码副本，不覆盖源目录。即使在不含对象文件的发布包中，也可从索引和模板重新计算 16 个审计程序的源码摘要。自行生成的日志时间、对象摘要可能不同，不能用发布时的摘要清单替代新一轮运行。
