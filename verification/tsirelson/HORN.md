# 三角形的谱逼近

[推论 18.1](../../SynchronousBinary/Tsirelson/HornConclusion.lean) 对三角形只需要同时保持两个自伴元及其和的分布。以下证明直接得到这个结论。它没有使用外部 Horn 定理，也不主张已经形式化文献 [2] 中的全部有限尺寸谱不等式。

## 网格上的一次交换

平移和缩放后，考虑三个正算子 $X_j$，其和为单位。用步长 $1/D$ 的[谱网格](../../SynchronousBinary/Tsirelson/HornGridMesh.lean)逼近。每组正交分解 $E_{ja}$ 对应网格点 $a/D$，其中 $0≤a≤D$。设 $w_{ja}=τ(E_{ja})$，$q_{jp}=∑_{a>p}w_{ja}$。目标是构造三组矩阵投影 $B_{jp}$，每组由 $D$ 个等迹的正交投影组成，使 $∑_{j,p}q_{jp}B_{jp}$ 在归一化二范数中接近单位。

1. [有限群构造](../../SynchronousBinary/Tsirelson/HornGirth.lean)令指定长度以下没有相邻重复字母的词两两不同。在正则表示中，不同词对应的矩阵关于迹正交。
2. [核估计](../../SynchronousBinary/Tsirelson/HornKernel.lean)把长度 $2,4,…,2m$ 的词分别求和并交替加减。得到的算子在所考察的核投影上压缩后，标量因子至少为 $m/2$，而其二范数平方至多为 $2m$。故核投影的迹至多为 $8/m$。这给出[分块矩阵秩估计](../../SynchronousBinary/Tsirelson/HornBlockGrid.lean)，所需阈值与输入代数无关。
3. [旗标构造](../../SynchronousBinary/Tsirelson/HornRankFlags.lean)将标量像空间补足为嵌套的 $V_{ja}$，其维数恰为环境维数 $d$ 的 $a/D$ 倍。对任意子空间 $W$，取原像并使用核估计，得到 $∑_{j,a} w_{ja} \dim(V_{ja}∩W)≤\dim W+δd$。
4. [有限维平衡](../../SynchronousBinary/Tsirelson/WeightedBalance.lean)对全部空间应用同一个可逆线性变换。通过带罚项的体积泛函，证明变换后正交投影的加权和与单位之差的归一化二范数平方至多为 $24δ$。[相邻投影之差](../../SynchronousBinary/Tsirelson/HornFromFlags.lean)就是所需的 $B_{jp}$。平均谱值的误差提供总维数下界。

## 两次交换与取极限

把每个 $q_{jp}$ 向下取整到同一个网格，按所得数值合并 $B_{jp}$。每个算子的舍入误差至多为 $1/D$。第二次交换后，[逐列计数](../../SynchronousBinary/Tsirelson/HornTwiceCount.lean)和[幂矩展开](../../SynchronousBinary/Tsirelson/HornTwice.lean)给出对每个自然数 $k$ 都成立的矩误差上界 $1/D$。两次交换的容差[按相反次序选择](../../SynchronousBinary/Tsirelson/HornApprox.lean)，以吸收中间的舍入误差。

[矩阵迹超积](../../SynchronousBinary/Tsirelson/HornLimit.lean)中三者之和精确等于单位。撤销仿射变换后，第三个算子的矩决定前两个算子之和的矩。由[三角形耦合](../../SynchronousBinary/Tsirelson/WeightedTriangle.lean)和正权重的缩放得到所需下确界相等。
