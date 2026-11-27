# Spiro 约数迭代会合猜想（Erdős #414）

令 $\tau(n)$ 为正整数 $n$ 的约数个数，$h(n)=n+\tau(n)$。若存在 $i,j\ge0$ 使 $h^i(a)=h^j(b)$，称 $a,b$ 会合。$R(N)$ 计数与 $[1,N]$ 相交的会合等价类。Spiro 猜想断言对每个 $N\ge1$ 都有 $R(N)=1$。截至 2026-11-28，原猜想仍开放，本项目已完成收官审稿。[原问题，第 82 页](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) · [维护数据库第 414 项](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml#L7196) · [Lean 陈述](../Spiro.lean) · [结项报告](CLOSEOUT.md)

目前对原映射得到的无条件上界为 $\limsup R(N)/\log N\le 0.741001587668506\ldots$，特别地对充分大的 $N$ 有 $R(N)<0.742\log N$。最后一轮给出同一平方间隔内全前缀会合的必要素数条件。以下索引注明每项结论的证明范围。所有对数均为自然对数，显式写出底数者除外。[上界的精确表达式](primorial-cuts.md) · [必要条件](../Spiro/EvenSquares.lean)

## Lean 全验证的无条件定理

| 结果 | 已由内核验证的内容 | 源文件 |
| --- | --- | --- |
| 轨道与染色 | 任意正模数的投影图强连通。最终周期的轨道不变染色为常数。对每个 $n\ge6$，轨道在 $2n$ 之前访问某个互素乘积 $ab$，其中 $1<a,b<n$。满足 $f(1)=1$ 的乘性轨道不变量在正整数上恒为 1。 | [基本定理](../Spiro.lean) · [互素乘积](../Spiro/Coloring.lean) |
| 固定轨道上的素因子 | 从任意正起点出发，可在任意高度以后找到具有任意多个指数恰为一的素因子的轨道点。任给 $k$，真实步长反复被 $2^k$ 整除。 | [素因子与约数](../Spiro/PrimeFactors.lean) · [算术说明](prime-factors.md) |
| 奇偶与伸缩 | 原猜想等价于所有正整数分别与其两倍、三倍会合。另有只用偶数伸缩与单条参考轨道的充要条件。若偶数全会合且存在永久奇轨道，则恰有两个分量。 | [伸缩与下降](../Spiro/Dilations.lean) · [首次变偶](../Spiro/Exits.lean) |
| 截面与权重 | 公倍数截面的远近计费、合流边去重、相邻反例传播、有限矩与祖先权重恒等式均有有限组合证明。 | [截面计数](../Spiro/Windows.lean) · [去重](../Spiro/Synchronization.lean) · [矩估计](../Spiro/Moments.lean) · [相邻反例](../Spiro/Boundaries.lean) · [祖先权重](../Spiro/Flow.lean) |
| 超调的必要条件 | 奇数 $s\ge5$。若每个 $1\le a\le s^2$ 都能访问同一偶数 $z\le(s+1)^2$，则 $s-2,s+2,s^2-2$ 必须同时为素数。允许访问 $z$ 前经历任意多步。 | [primes_of_even_target](../Spiro/EvenSquares.lean) |
| 平方屏障与实轨证书 | 任意长的有限平方屏障、任意长的不相交倍增前缀，以及特定两条实轨的首次会合值。筛法构造中，把因数条件转为真实边的步骤也已验证。 | [平方屏障](../Spiro/SquareBarriers.lean) · [分离前缀](../Spiro/Sparse.lean) · [Lucas 证书](../Spiro/FactorCertificate.lean) · [实轨](../Spiro/SquareWitness.lean) · [平方入口](../Spiro/SquareEntries.lean) · [分枝](../Spiro/Branching.lean) |

有限计算另有明确的验证范围。$1\le a\le2^{64}$ 的每条轨道都经过 **18,446,744,632,055,305,586**。全前缀的具体入口区间由 Python 与独立的 C++ 分段筛复核。通用入口推理以及从 $(2^{32}+65)^2-64$、$(2^{32}+65)^2-211$ 出发的两条末段路径及其首次会合由 Lean 验证。[证明、程序与覆盖范围](prime-factors.md#一个覆盖整个前缀的共同值)

## 已交叉审稿的解析无条件定理

这里列的是本项目对照原始文献、复推书面证明并独立重算其中有限算术后的结论。审稿均为项目内部复核。

| 对象 | 结论及量词 | 书面证明 |
| --- | --- | --- |
| 原图分量数 | 设 $u=2\log2$。首项系数的上界是 $e^{-\gamma}(2u-1-u\log u)$。较简的模 3 论证给出 $1999/2000$。Li 定理 3.4 给出首项系数 1 的文献基准。 | [公倍数截面](primorial-cuts.md) · [模 3 界](component-saving.md) · [Li 原文](https://arxiv.org/html/2606.17926v1#S3) |
| 平方截面 | 对 $X<s\le2X$，跨过 $s^2$ 的边数、按不同终点合并后的入口数，分别求和都为 $\asymp X\log X$。令 $L=\log\log X$，正比例的根各保留 $\gg\log X$ 个入口，在 $J=\lfloor c\sqrt{L\log L}\rfloor$ 步内两两异步分离，$c>0$ 充分小。 | [平方入口及时间下界](square-frontiers.md) |
| 精确命中平方 | 对 $X<s\le2X$ 的奇数 $s$，$s^2$ 的直接前驱总数为 $\asymp X$。另有无穷多个奇起点在两步内变偶，第一步长度属于 $\{64,256\}$。 | [命中边上界及正比例下界](square-frontiers.md#精确命中奇平方的边平均只有常数条) · [两步变偶](square-frontiers.md#无穷多个在两步内变偶的奇数起点) |
| 截断映射 | 对每个固定 $P\ge2$，把大于 $P$ 且指数恰为一的素因子的联合贡献从 $2^k$ 改为 $2^{\min(1,k)}$ 后，所得 $T_P$ 的所有正整数轨道会合。证明给出无穷多组三道截面。 | [固定截断的全局会合](logarithmic-orbits.md#保留平方变奇偶与精确倍增的截断映射也全部会合) |
| 实际前驱树 | 任给有限奇树与偶树，正比例的奇根 $s$ 使奇树汇入 $s^2$，偶树从 $(s^2,h(s^2))$ 内汇入 $h(s^2)$。另一项固定宽度构造把偶树放在平方左侧，给出 $\gg X/(\log X)^{2m+1}$ 个根，$m$ 为两树非根顶点总数。另可让同一批移动叶点在预先指定的多座公倍数谷逐层合并。 | [奇树的二阶矩](exits.md#正比例的奇平方具有指定的有限前驱树) · [奇偶双树](local-coupling.md) · [多层谷](primorial-cuts.md#同一批真轨道穿过多座公倍数谷时逐层合并) |
| 自动染色 | 对任意进制 $k\ge2$，有限字母表上的 $k$-自动轨道不变染色为常数。 | [自动序列及素数输入](coloring.md) · [ADM 定理 1.4](https://arxiv.org/pdf/2009.14773#page=4) |

## 条件性会合定理

| 尚需的算术输入 | 已证明的推论 | 依据 |
| --- | --- | --- |
| 一列无界尺度上的增长素值计数，配合相应的移位约数统计或单变量矩估计 | 三道截面拦住整个前缀，推出原图对所有 $N$ 有 $R(N)=1$。 | [两组明确的假设](conditional-coalescence.md) · [有限截面推理](../Spiro/Synchronization.lean) |
| 加权前驱树的局部律或增长深度的单侧误差界 | 固定深度的加权平均律推出 $o(\log N)$。文中式 (5) 的对数深度控制推出 $O(1)$。当深度为 $\lfloor X^{3/4}\rfloor$、中心参数为 1，式 (7) 中 $v<3/2$ 直接推出 $R(N)=1$。 | [深层穿越与三路径矩](deep-crossings.md) · [有限矩推理](../Spiro/Windows.lean) |
| 所有正偶数分别与其两倍会合 | $R(N)\ll\log\log(3N)$。 | [双对数界](logarithmic-orbits.md#只假设偶数倍增会合即可给出原图的双对数界) |
| Dickson 猜想、Schinzel H 或固定族 Bateman–Horn，分别按正文假设使用 | 可得固定宽度的同奇偶窗口、混合窗口以及部分距离的飞越控制。推广到整条旧轨道还缺入口估计。 | [局部同步与飞越](local-coupling.md) · [可允许路径](../Spiro/LocalRouting.lean) |
| 一列无界截点上，缺会合见证的相邻对数为 $o(N/(\log N)^3)$，或祖先集合满足正文的权重余量条件 | 任一条件均足以推出原猜想。 | [窗口与祖先两种判据](windows.md) |

## 障碍与反例边界

| 想要推进的步骤 | 已确定的边界 | 依据 |
| --- | --- | --- |
| 在多层谷上压低分量数 | 固定树参数时，本构造产生的终谷占比为 $X^{-1/2+o(1)}$。典型中心的平均误差除以这一比例后不足以控制其余穿越边。 | [终谷的计费与样本大小](primorial-cuts.md#同一批真轨道穿过多座公倍数谷时逐层合并) |
| 从 $T_P$ 回到原图 | 构造柱集中的根满足 $\log s\ge(1+o(1))P$。真实轨道的步长可反复远超截断步长。全前缀在下一平方之前会合到偶数还要满足上述三个同时素值条件。跨过更多平方后的旧轨道回收仍待估计。 | [尺度和奇偶障碍](logarithmic-orbits.md) · [形式化必要条件](../Spiro/EvenSquares.lean) |
| 从有限观测排除永久分离 | 对每个固定深度，都有正自然密度源点集在该次迭代下单射。可构造连续无前驱的平方及很长的异奇偶分离前缀，起点随尺度变化。给定一条永久奇轨道即给出反例，其存在性仍未解决。 | [像集上的单射集](image-dynamics.md) · [平方屏障](square-barriers.md) · [首次变偶的约束](exits.md) |
| 仅靠局部转移排除分离 | 有比较映射可保留平方附近的局部边或指定精度的二进投影，同时保留不交轨道。对原图中假设不交的两条预选轨道，已得到间距反复增减的下界，尚缺某次间距恰等于位置较小者下一跳步长的证明。 | [比较映射](exits.md#保持平方附近的完整局部边仍能改变旧射线的奇偶) · [旧轨道的间距](logarithmic-orbits.md#两条分离旧轨道的间距必然反复增长和收缩) |

**复核方法**　使用 Lean 与 mathlib v4.19.0，在仓库根目录运行以下命令。第二条只需 Python 标准库，第三条还会逐项执行 `#print axioms` 并检查本地文档链接。原有轨道实验的参数和双实现结果见结项报告。[锁定依赖](../lake-manifest.json) · [算术复算](../experiments/closing_audit.py) · [工程核查](../experiments/verify_project.py) · [结项报告](CLOSEOUT.md)

```sh
lake build
python3 experiments/closing_audit.py
python3 experiments/verify_project.py
```
