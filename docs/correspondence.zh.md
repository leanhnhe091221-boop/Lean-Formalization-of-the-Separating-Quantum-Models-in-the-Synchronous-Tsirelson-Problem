# 论文与 Lean 声明对照表

[论文 PDF](paper_four_eight.pdf) · [English](correspondence.md) · [中文说明](../README.zh.md)

*Separating Quantum Models in the Synchronous Tsirelson Problem*

Minbo Gao, Tianshi Yu, Lihong Zhi

本表按 32 页 PDF 的顺序列出全部 4 条编号定义和 32 条编号结果，包括附录 A、B。其余各行补充正文中的记号、构造和证明步骤。页码指条目起始页，点击声明名可跳转到 Lean 源码的相应行。

Lean 从 0 开始给输入编号，用 `Bool` 表示答案。例如，重新编号后，论文中的 $p(1,1\mid i,j)$ 写作 `p i j true true`。指向 Solution 文件的链接给出已证明的接口，沿证明可查到具体实现。同一行中的多个声明可能分别对应结论的不同部分。

[1](#sec-1) · [2](#sec-2) · [3](#sec-3) · [4.1](#sec-4) · [4.2](#sec-5) · [5](#sec-6) · [A](#sec-7) · [B](#sec-8)

<a name="sec-1"></a>

## 1 · 主定理

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **定理 1.1**<br>[第 2 页](paper_four_eight.pdf#page=2) | 对二元同步关联，$C_{\mathrm{qa}}^s(4,2)=C_{\mathrm{qc}}^s(4,2)$，且 $C_{\mathrm{qa}}^s(8,2)\subsetneq C_{\mathrm{qc}}^s(8,2)$。Lean 将推论 3.7 和 4.15 合成一个合取命题。 | [`four_eight_main`](../SynchronousBinary/EightQuestionSeparation.lean#L78) |

<a name="sec-2"></a>

## 2 · 同步关联与矩阵逼近

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **定义 2.1**<br>[第 4 页](paper_four_eight.pdf#page=4) | 二元关联与同步性。`Table` 用两个问题和两个布尔答案索引实数。`nonneg`、`normalized`、`synchronous` 三个字段对应论文的条件。`SynchronousTable` 还包含无信号条件及交换对称性。`physical_synchrony_iff` 证明，在这三种模型中，该谓词等价于同问必同答。 | [`Table`](../SynchronousBinary/Definitions.lean#L11)<br>[`SynchronousTable`](../SynchronousBinary/Definitions.lean#L29)<br>[`physical_synchrony_iff`](../SynchronousBinary/NormalCommutingMomentCorrespondence.lean#L71) |
| **定义 2.2**<br>[第 4 页](paper_four_eight.pdf#page=4) | 有限维张量积模型、其闭包与对易算子模型。`outcome` 用投影表示答案 1，用补投影表示答案 0。`synchronous_tracial_characterization` 的第二个双射先对所有有限维张量积关联取闭包，再对极限要求同步性。 | [`outcome`](../SynchronousBinary/CommutingStrategyDefinitions.lean#L10)<br>[`FiniteTensorRealizable`](../SynchronousBinary/FiniteTensorStrategyDefinitions.lean#L17)<br>[`CommutingRealizable`](../SynchronousBinary/CommutingRealizableDefinitions.lean#L7)<br>[`synchronous_tracial_characterization`](../SynchronousBinary/SynchronousTracialCharacterization.lean#L10)<br>[`tensorTable`](../SynchronousBinary/FiniteTensorStrategyDefinitions.lean#L12)<br>[`table`](../SynchronousBinary/CommutingStrategyDefinitions.lean#L19) |
| **迹与范数**<br>[第 5 页](paper_four_eight.pdf#page=5) | 迹的约定。Lean 用矩阵迹的实部除以维数计算归一化矩，用 GNS 构造中完备化前的范数 `‖τ.toPreGNS a‖` 表示迹的 2-范数。 | [`matrixMoments`](../SynchronousBinary/Definitions.lean#L43)<br>[`traceTwoNorm_le`](../SynchronousBinary/TracialSequenceTrace.lean#L15) |
| **式 (2.1)**<br>[第 5 页](paper_four_eight.pdf#page=5) | 式 (2.1)。取出答案对 (1,1) 的概率，再用减法恢复四个概率。定义 2.4 后的两条误差估计分别给出从矩恢复概率和从概率提取矩时的系数 3 和 1。 | [`tableMoments`](../SynchronousBinary/Definitions.lean#L20)<br>[`binaryTable`](../SynchronousBinary/Definitions.lean#L13)<br>[`binaryTable_error`](../SynchronousBinary/Binary.lean#L84)<br>[`tableMoments_error`](../SynchronousBinary/Binary.lean#L93) |
| **定义 2.3**<br>[第 5 页](paper_four_eight.pdf#page=5) | 投影矩。一个实现给出有限 von Neumann 代数、忠实正规迹态和投影族。有限维条件加在代数上。`normal_tracial_complex_moments` 证明复数值的迹等于相应的实矩阵元。 | [`Moments`](../SynchronousBinary/Definitions.lean#L10)<br>[`NormalTracialRealization`](../SynchronousBinary/NormalTracialMomentDefinitions.lean#L12)<br>[`normalTracialMomentSet`](../SynchronousBinary/NormalTracialMomentDefinitions.lean#L31)<br>[`finiteNormalTracialMomentSet`](../SynchronousBinary/NormalTracialMomentDefinitions.lean#L34)<br>[`normal_tracial_complex_moments`](../Solution.lean#L777) |
| **定义 2.4**<br>[第 5 页](paper_four_eight.pdf#page=5) | 矩阵逼近。对每个正误差容限，在一个全矩阵代数中选取同一组投影，同时逼近所有二阶矩。 | [`IsMatrixProjection`](../SynchronousBinary/Definitions.lean#L40)<br>[`matrixMoments`](../SynchronousBinary/Definitions.lean#L43)<br>[`MatrixRealizable`](../SynchronousBinary/Definitions.lean#L48)<br>[`MatrixApproximable`](../SynchronousBinary/Definitions.lean#L54) |
| **命题 2.5**<br>[第 6 页](paper_four_eight.pdf#page=6) | 三个仿射双射及其逆、两个矩集的凸性和一般矩集的紧性合写在一个定理中。第 (3) 项由该定理末尾的闭包等式和矩阵逼近的闭包刻画得到。 | [`synchronous_tracial_characterization`](../SynchronousBinary/SynchronousTracialCharacterization.lean#L10)<br>[`matrixApproximable_iff_mem_closure`](../SynchronousBinary/MatrixMomentTopology.lean#L10) |
| **命题 2.6**<br>[第 6 页](paper_four_eight.pdf#page=6) | 具有一致正误差下界的有限投影族。对每组矩阵投影，Lean 给出一对使误差不小于该下界的指标。证明采用命题后注记中的显式线性系统构造投影族。 | [`sigma_moments_not_matrixApproximable`](../SynchronousBinary/NonapproximableProjectionFamily.lean#L45)<br>[`exists_nonapproximable_finite_normal_family`](../SynchronousBinary/NonapproximableProjectionFamily.lean#L56)<br>[`finite_nonapproximable_projection_family`](../Solution.lean#L3725) |

<a name="sec-3"></a>

## 3 · 四个投影的矩阵逼近

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **定理 3.1**<br>[第 7 页](paper_four_eight.pdf#page=7) | 同一组矩阵投影同时逼近所有二阶矩。Lean 的复数范数估计适用于含幺 $C^*$ 代数上的任意迹态。 | [`four_projection_complex_approximation`](../SynchronousBinary/FourProjectionApproximation.lean#L37)<br>[`four_projection_matrixApproximable`](../SynchronousBinary/FourProjectionApproximation.lean#L9)<br>[`four_projection_approximation`](../FourSolution.lean#L7) |
| **分离泛函**<br>[第 7 页](paper_four_eight.pdf#page=7) | 泛函 $L_{b,c}$ 分别对四个对角元和上三角的六个非对角元加权求和。六个权重对称延拓后，对角元取零。 | [`edgeMoments`](../SynchronousBinary/FourObjectiveDefinitions.lean#L8)<br>[`fourObjective`](../SynchronousBinary/FourObjectiveDefinitions.lean#L11)<br>[`sixWeights`](../SynchronousBinary/FourWeightDefinitions.lean#L9) |
| **引理 3.2**<br>[第 7 页](paper_four_eight.pdf#page=7) | 对严格分离泛函作微扰，得到六个代数无关的权重。在极大点得到的二阶矩表仍在矩阵逼近集之外，投影满足式 (3.1) 的对易关系，Lean 用 `Commute` 表示这一关系。 | [`exists_generic_matrix_separator`](../SynchronousBinary/FourSeparation.lean#L33)<br>[`normal_stationary_counterexample`](../SynchronousBinary/FourNormalStationary.lean#L15) |
| **字空间**<br>[第 8 页](paper_four_eight.pdf#page=8) | $F_k$ 由长度至多为 $k$ 的字张成，包括空字所代表的单位元。定义 $F_k/F_{k-1}$ 时约定 $F_{-1}=0$。 | [`wordSpace`](../SynchronousBinary/WordFiltration.lean#L12)<br>[`lowerWordSpace`](../SynchronousBinary/FourAssociatedGradedDefinitions.lean#L10)<br>[`AssociatedWordDegree`](../SynchronousBinary/FourAssociatedGradedDefinitions.lean#L14) |
| **引理 3.3**<br>[第 8 页](paper_four_eight.pdf#page=8) | 字空间的次指数增长推出关于给定迹的矩阵逼近。Lean 用近似中心的密度矩阵与分离定理证明闭包结论，省去了论文中的核性判据。 | [`subexponential_arbitrary_tracial_approximation`](../Solution.lean#L3782)<br>[`exists_almost_central_density_model`](../SynchronousBinary/GrowthDensityModels.lean#L14)<br>[`subexponential_trace_matrixApproximable`](../SynchronousBinary/GrowthMatrixApproximation.lean#L43) |
| **齐次关系**<br>[第 9 页](paper_four_eight.pdf#page=9) | 齐次代数 $B(c)$ 由平方为零的关系和加权对易关系确定，$B(c)_k$ 表示它的 $k$ 次齐次分量。 | [`QuadraticAlgebra`](../SynchronousBinary/FourWordAlgebra.lean#L151)<br>[`universalDegree`](../SynchronousBinary/FourHomogeneousQuotient.lean#L79)<br>[`squareRelation`](../SynchronousBinary/FourGradedDefinitions.lean#L30)<br>[`commutatorRelation`](../SynchronousBinary/FourGradedDefinitions.lean#L33) |
| **引理 3.4**<br>[第 9 页](paper_four_eight.pdf#page=9) | 每一阶都有 $\dim(F_k/F_{k-1})\leq\dim B(c)_k$，包括零次。 | [`four_associated_graded_all_degrees`](../Solution.lean#L3750)<br>[`associated_word_degree_dimension_le`](../SynchronousBinary/FourAssociatedGraded.lean#L41) |
| **引理 3.5**<br>[第 10 页](paper_four_eight.pdf#page=10) | 设六个权重在 $\mathbb Q$ 上代数无关。将它们都特化为一，齐次分量的维数不会减小。Lean 通过比较关系矩阵的秩证明这一点。 | [`relationMatrix`](../SynchronousBinary/FourGradedDefinitions.lean#L68)<br>[`real_six_weights_equal_specialization`](../SynchronousBinary/FourComplexSpecialization.lean#L62) |
| **商代数**<br>[第 10 页](paper_four_eight.pdf#page=10) | 在模去生成元之和所得的商代数中，利用中心反对易子 $q_{ij}$ 可将任意字写成有序单项式的线性组合。 | [`ZeroSumAlgebra`](../SynchronousBinary/FourCentralQuotient.lean#L58)<br>[`anticommutator`](../SynchronousBinary/FourAlgebra.lean#L8)<br>[`anticommutator_commutes_third`](../SynchronousBinary/FourAlgebra.lean#L34)<br>[`degreeNormalSpace`](../SynchronousBinary/HomogeneousNormalWords.lean#L22) |
| **引理 3.6**<br>[第 10 页](paper_four_eight.pdf#page=10) | 商代数的 $k$ 次分量维数至多为 $2k+1$，归纳得到 $B(c_0)_k$ 的维数至多为 $(k+1)^2$。最后一步将系数矩阵的对角元还原为零。 | [`zeroSumDegree_finrank_sharp`](../SynchronousBinary/FourSharpDegreeGrowth.lean#L34)<br>[`equalWeight_degree_sharp`](../SynchronousBinary/FourSharpDegreeGrowth.lean#L39)<br>[`paper_equal_weights_degree_sharp`](../SynchronousBinary/FourSharpDegreeGrowth.lean#L50) |
| **推论 3.7**<br>[第 12 页](paper_four_eight.pdf#page=12) | 四输入时两个同步关联集相等。Lean 先对有限维张量积关联集取闭包，再施加同步条件。 | [`four_question_synchronous_quantum_eq_commuting`](../SynchronousBinary/FourQuestionQuantumEquality.lean#L17)<br>[`four_question_quantum_iff_commuting`](../SynchronousBinary/FourQuestionQuantumEquality.lean#L8) |

<a name="sec-4"></a>

## 4.1 · 分离不等式的编码

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **矩阵放大与迹**<br>[第 12 页](paper_four_eight.pdf#page=12) | 矩阵放大 $M_d(\mathcal F)$ 上的迹为 $\mathcal T(X)=\sum_i\tau(X_{ii})$。将它移到算子表示上，再除以 $d$ 即得归一化迹。 | [`amplification`](../SynchronousBinary/VonNeumannAmplification.lean#L48)<br>[`matrixTrace`](../SynchronousBinary/RepresentedAmplifiedTrace.lean#L15)<br>[`representedTrace`](../SynchronousBinary/RepresentedAmplifiedTrace.lean#L28) |
| **定理 4.1**<br>[第 12 页](paper_four_eight.pdf#page=12) | 从矩表不可由矩阵投影逼近的投影族出发，Lean 在原代数的矩阵放大中构造八个投影，使其矩表仍不可由矩阵投影逼近。归一化迹等于对角块的迹之和除以 $2k$。 | [`eight_projection_compression`](../SynchronousBinary/EightProjectionCompression.lean#L17)<br>[`nonapproximable_povm_eight_encoding`](../SynchronousBinary/EightProjectionPOVMEncoding.lean#L16) |
| **POVM**<br>[第 12 页](paper_four_eight.pdf#page=12) | POVM 是和为单位元的一族正算子。对文中构造的测量，Lean 用 $(i,b)$ 标记结果，布尔值为真时取 $P_i/h$，为假时取 $(1-P_i)/h$。 | [`binaryProjectionEffects`](../SynchronousBinary/BinaryProjectionPOVMDefinitions.lean#L9)<br>[`MatrixPOVMRealizable`](../SynchronousBinary/POVMMomentDefinitions.lean#L9) |
| **引理 4.2**<br>[第 13 页](paper_four_eight.pdf#page=13) | 以 $g_{jl}=T_j^{1/2}T_l^{1/2}$ 为分块得到迹为一的投影。反过来，角代数中的 $ge_{jj}g$ 构成 POVM，其矩恰为各分块的 2-范数平方，所有矩之和为一。 | [`povmBlockProjection`](../SynchronousBinary/POVMProjectionBlocks.lean#L18)<br>[`povm_projection_blocks`](../SynchronousBinary/POVMProjectionBlocks.lean#L70)<br>[`projection_blocks_corner_povm`](../SynchronousBinary/POVMProjectionBlocks.lean#L81) |
| **POVM 的矩**<br>[第 13 页](paper_four_eight.pdf#page=13) | 矩阵 $W$ 记录上述 POVM 的矩。$\mathcal W_m$ 是所有有限维矩阵 POVM 的二阶矩所成集合的闭包。 | [`MatrixPOVMRealizable`](../SynchronousBinary/POVMMomentDefinitions.lean#L9)<br>[`MatrixPOVMApproximable`](../SynchronousBinary/POVMMomentDefinitions.lean#L13)<br>[`momentObjective`](../SynchronousBinary/MatrixMomentObjective.lean#L13) |
| **引理 4.3**<br>[第 13 页](paper_four_eight.pdf#page=13) | 若能逼近 $W$，就能逼近原投影族的矩表。对称矩阵 $Q$ 将 $W$ 与 $\mathcal W_m$ 严格分开，间距为 $\Delta>0$。Lean 在闭包 $\mathcal W_m$ 中给出一张达到上确界 $\beta$ 的矩表。 | [`binary_povm_projection_recovery`](../Solution.lean#L173)<br>[`associated_povm_separation`](../Solution.lean#L184) |
| **谱投影与二次项**<br>[第 14 页](paper_four_eight.pdf#page=14) | Lean 合并重复特征值，将正特征值对应的谱投影相加得到 $E$，再将各分块的 2-范数平方除以相应的特征值之差，求和得到 $\mathcal V_H(U)$。正部写作 `X⁺`。 | [`Level`](../SynchronousBinary/MatrixSpectralDefinitions.lean#L14)<br>[`projection`](../SynchronousBinary/MatrixSpectralDefinitions.lean#L19)<br>[`positiveProjection`](../SynchronousBinary/MatrixSpectralDefinitions.lean#L22)<br>[`amplifiedQuadratic`](../SynchronousBinary/AmplifiedSpectralDefinitions.lean#L13) |
| **引理 4.4**<br>[第 14 页](paper_four_eight.pdf#page=14) | 固定可逆自伴矩阵 $H$。$(H+tU)_+$ 的迹展开到二阶，二次项系数为 $\mathcal V_H(U)$。展开半径和三阶余项的界只依赖于 $H$，对所有范数不超过一的自伴算子和所有带迹代数一致成立。 | [`matrix_amplification_trace_expansion`](../SynchronousBinary/MatrixAmplificationTraceExpansion.lean#L18) |
| **循环词**<br>[第 15 页](paper_four_eight.pdf#page=15) | 本原循环词与层值。Lean 将各循环移位读成二进制整数，分别除以其中的最大值，得到层值 $x_i$ 及递推式 $x_{i+1}=2x_i-r\epsilon_i$。 | [`Primitive`](../SynchronousBinary/BinaryWordDefinitions.lean#L14)<br>[`orbitWord`](../SynchronousBinary/BinaryWordDefinitions.lean#L11)<br>[`numeral`](../SynchronousBinary/BinaryWordDefinitions.lean#L9)<br>[`primitive_cyclic_scalar_data`](../SynchronousBinary/CyclicWordScalarData.lean#L30) |
| **六个投影**<br>[第 16 页](paper_four_eight.pdf#page=16) | 有序投影族 $(p_0,q_0,p_1,q_1,B,Z)$。Lean 用 `Fin k ⊕ Fin k` 的两个分支标记水平和竖直坐标，第二对投影使用前驱置换。$J$ 的定义域取水平子空间，故写成矩形矩阵。 | [`allSix`](../SynchronousBinary/ClockSixMomentDefinitions.lean#L7)<br>[`plane`](../SynchronousBinary/ClockScalarDefinitions.lean#L13)<br>[`p`](../SynchronousBinary/ClockScalarDefinitions.lean#L22)<br>[`B`](../SynchronousBinary/ClockScalarDefinitions.lean#L32)<br>[`Z`](../SynchronousBinary/ClockScalarDefinitions.lean#L42)<br>[`endpoint`](../SynchronousBinary/ClockScalarDefinitions.lean#L34)<br>[`q`](../SynchronousBinary/ClockScalarDefinitions.lean#L25)<br>[`J`](../SynchronousBinary/ClockScalarDefinitions.lean#L38) |
| **支撑投影**<br>[第 16 页](paper_four_eight.pdf#page=16) | 正算子的支撑投影是到其值域闭包的正交投影。Lean 也将该投影视为冯诺伊曼代数中的元素。 | [`leftSupport`](../SynchronousBinary/OperatorSupportDefinitions.lean#L9)<br>[`support`](../SynchronousBinary/VonNeumannCStarOrder.lean#L42) |
| **引理 4.5**<br>[第 16 页](paper_four_eight.pdf#page=16) | 设有限因子带有忠实正规迹态。若六个投影的两两乘积迹与标量模型相同，则存在有限因子 $\mathcal F$ 及到 $M_{2k}(\mathcal F)$ 的保迹 $*$-同构，将六个投影分别映为指定的标量矩阵。前五个投影已足以确定正部和公共负部，见引理 A.3。 | [`primitive_word_clock_rigidity`](../SynchronousBinary/PrimitiveWordClockRigidity.lean#L16)<br>[`matched_clock_common`](../SynchronousBinary/MatchedClockCommon.lean#L15)<br>[`A`](../SynchronousBinary/ClockScalarDefinitions.lean#L28)<br>[`Y`](../SynchronousBinary/ClockScalarDefinitions.lean#L30) |
| **引理 4.6**<br>[第 17 页](paper_four_eight.pdf#page=17) | 在 $\ker q_0$ 上，水平坐标决定竖直坐标。Lean 对任意置换和取值于希尔伯特空间的坐标证明了 $q_1$ 的加权差分公式及 $E$ 的压缩恒等式。 | [`rho`](../SynchronousBinary/ClockCoordinateDefinitions.lean#L44)<br>[`clock_kernel_identities`](../SynchronousBinary/ClockKernel.lean#L7) |
| **等距映射**<br>[第 17 页](paper_four_eight.pdf#page=17) | 用满射的各个纤维表示区间 $I_j$。将第 $j$ 列除以 $\sqrt{d_j}$ 得到等距映射 $V$，再构造 $VgV^*$。 | [`mass`](../SynchronousBinary/ClockPartitionDefinitions.lean#L13)<br>[`columns`](../SynchronousBinary/ClockPartitionDefinitions.lean#L22)<br>[`compression`](../SynchronousBinary/ClockPartitionDefinitions.lean#L25)<br>[`clock_partition_coefficients`](../Solution.lean#L216) |
| **引理 4.7**<br>[第 18 页](paper_four_eight.pdf#page=18) | 对称化的核 $K_\gamma$ 给出权重 $w_{jl}$。Lean 对任意有限分划证明，二次项系数等于各块的 2-范数平方的加权和。 | [`weightKernel`](../SynchronousBinary/Weights.lean#L11)<br>[`weight`](../SynchronousBinary/ClockPartitionDefinitions.lean#L33)<br>[`clock_partition_trace_expansion`](../Solution.lean#L2226)<br>[`hamiltonian`](../SynchronousBinary/ClockTraceDefinitions.lean#L12) |
| **核配对**<br>[第 18 页](paper_four_eight.pdf#page=18) | Lean 用测试函数在各原子上的平均值表示周期概率测度 $\sigma_\ell$。将两个这样的泛函依次作用于 $K_{256}$，即得核配对。 | [`sigma`](../SynchronousBinary/PeriodicKernelDefinitions.lean#L23)<br>[`kernelForm`](../SynchronousBinary/KernelInertiaDefinitions.lean#L11)<br>[`orbitSpan`](../SynchronousBinary/KernelInertiaDefinitions.lean#L24)<br>[`atom`](../SynchronousBinary/PeriodicKernelDefinitions.lean#L14) |
| **引理 4.8**<br>[第 18 页](paper_four_eight.pdf#page=18) | 对每个正整数 $p$，可选取有限多个周期测度，使其张成的实线性空间同时包含一个 $p$ 维正定子空间和一个 $p$ 维负定子空间。 | [`kernel_inertia`](../SynchronousBinary/KernelInertia.lean#L68) |
| **引理 4.9**<br>[第 19 页](paper_four_eight.pdf#page=19) | 凸组合 $\mu_j$ 具有相同的归一化常数 $z$，并满足 $K(\mu_j,\mu_l)/z^2=\kappa+\alpha Q_{jl}$。Lean 将 $\kappa$ 记作 `c₀`，并取严格正的组合系数。 | [`mixture`](../SynchronousBinary/KernelMixtureDefinitions.lean#L8)<br>[`weight_mixtures`](../SynchronousBinary/KernelWeightMixtures.lean#L10) |
| **命题 4.10**<br>[第 19 页](paper_four_eight.pdf#page=19) | 对任意实对称矩阵 $Q$，Lean 构造长度为 $mR^2+O(R)$ 的本原词，并证明各位置的 $x_i$ 满足所需估计。取权重 $w_{jl}$ 与 $\kappa+\alpha Q_{jl}$ 之差的绝对值的最大值为 $\eta_R$，则 $\eta_R$ 趋于零，且对所有迹为一的投影 $g$ 一致有效。 | [`binary_word_encoding`](../Solution.lean#L1919)<br>[`maxWeightError`](../SynchronousBinary/IntervalWordWeightDefinitions.lean#L16)<br>[`binary_word_trace_encoding`](../Solution.lean#L2250) |
| **区间构造**<br>[第 20 页](paper_four_eight.pdf#page=20) | 每个区间以标记串开头，随后拼接重复的周期串。区间上的经验测度收敛到指定的凸组合。 | [`word`](../SynchronousBinary/IntervalWordDefinitions.lean#L28)<br>[`empirical`](../SynchronousBinary/IntervalWordDistributionDefinitions.lean#L14)<br>[`interval_word_distributions`](../Solution.lean#L1887)<br>[`interval_word_kernel_limit`](../Solution.lean#L1910)<br>[`markerPrefix`](../SynchronousBinary/IntervalWordDefinitions.lean#L19)<br>[`interval`](../SynchronousBinary/IntervalWordDefinitions.lean#L25) |
| **式 (4.14)**<br>[第 20 页](paper_four_eight.pdf#page=20) | 式 (4.14) 给出 $M_{2k}(\mathcal N)$ 中的八个投影。Lean 从 0 开始编号，前六个为标量投影，下标 6、7 对应的投影分别为 $G_*=Vg_*V^*$ 和 $(H+tG_*)_+$ 的支撑投影。 | [`cycleEight`](../SynchronousBinary/IntervalWordEightDefinitions.lean#L14)<br>[`cycleClock`](../SynchronousBinary/IntervalWordClockDefinitions.lean#L15)<br>[`cycleEight_isProjection`](../SynchronousBinary/IntervalWordEightProjections.lean#L29) |

<a name="sec-5"></a>

## 4.2 · 排除矩阵逼近

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **迹超幂**<br>[第 21 页](paper_four_eight.pdf#page=21) | 迹超幂 $\mathcal R^\omega$ 及其迹。Lean 固定 $\mathbb N$ 上的一个自由超滤子，通过保迹同构将有界序列的商代数实现为具体的 von Neumann 因子。 | [`Ultrapower`](../SynchronousBinary/HyperfiniteDefinitions.lean#L28)<br>[`ultrapowerTrace`](../SynchronousBinary/HyperfiniteDefinitions.lean#L30)<br>[`hyperfinite_ultrapower_normal_factor`](../Solution.lean#L3931)<br>[`R`](../SynchronousBinary/HyperfiniteDefinitions.lean#L13)<br>[`trace`](../SynchronousBinary/HyperfiniteDefinitions.lean#L16) |
| **引理 4.11**<br>[第 21 页](paper_four_eight.pdf#page=21) | $\overline{\mathcal D_{\mathrm{fin}}(n)}$ 恰由 $\mathcal R^\omega$ 中的投影矩组成。另一条定理给出矩阵 POVM 序列，逼近非零角代数中的 POVM 矩，其中角代数的迹除以 $\tau_\omega(e)$ 归一化。 | [`hyperfinite_ultrapower_moment_characterization`](../Solution.lean#L3907)<br>[`hyperfinite_corner_povm_sequence`](../Solution.lean#L3966)<br>[`hyperfinite_ultrapower_matrix_representatives`](../Solution.lean#L3946)<br>[`positive_effects_normalization`](../Solution.lean#L98) |
| **投影 D 的值域**<br>[第 22 页](paper_four_eight.pdf#page=22) | 投影 $D=VV^*$ 的值域由 $\ker q_0$ 中水平坐标在每个区间上为常数的向量组成。Lean 将等距嵌入与其伴随复合得到这个投影。 | [`embedding`](../SynchronousBinary/ClockSubspaceDefinitions.lean#L11)<br>[`projection`](../SynchronousBinary/ClockSubspaceDefinitions.lean#L16) |
| **引理 4.12**<br>[第 22 页](paper_four_eight.pdf#page=22) | 在 $\operatorname{ran}D$ 和 $\ker q_0$ 上的两个估计均允许 Hilbert 空间值坐标。Lean 取 $k=n+1$，先证明一般情形的界 $2a,4k^2/b$，再代入所构造的循环词。 | [`clock_interval_estimates`](../Solution.lean#L236)<br>[`interval_word_cycle_estimates`](../Solution.lean#L1957) |
| **引理 4.13**<br>[第 23 页](paper_four_eight.pdf#page=23) | 由前七个投影得到迹为一的替代投影 $G'=Vg'V^*$，其对应的 $g'$ 的分块范数平方矩阵属于 $\mathcal W_m$。Lean 证明 $q_0G=0$、$\mathcal T(G)=1$，并给出距离平方的上界 $150k^2 2^{-3R}$。 | [`hyperfinite_seven_eight_replacement`](../SynchronousBinary/HyperfiniteSevenEight.lean#L13)<br>[`cycleReplacementError`](../SynchronousBinary/IntervalWordCycleDefinitions.lean#L14) |
| **引理 4.14**<br>[第 23 页](paper_four_eight.pdf#page=23) | 上一条 Lean 定理的最后一项对所有满足矩条件的第八个投影使用同一个 $G'$。上界 $Ck2^{-3R/2}+C_Rt$ 和 $t$ 的允许范围均与具体实现无关。 | [`hyperfinite_seven_eight_replacement`](../SynchronousBinary/HyperfiniteSevenEight.lean#L13)<br>[`cycle_comparison_uniform_parameters`](../SynchronousBinary/IntervalWordComparisonConstants.lean#L21)<br>[`hyperfinite_eight_competitor`](../SynchronousBinary/HyperfiniteEightComparison.lean#L76)<br>[`cycleComparisonError`](../SynchronousBinary/IntervalWordCycleDefinitions.lean#L17)<br>[`cycleRemainderConstant`](../SynchronousBinary/IntervalWordCycleDefinitions.lean#L20) |
| **定理 4.1 的证明**<br>[第 24 页](paper_four_eight.pdf#page=24) | 论文假设存在矩阵逼近，在 $\mathcal R^\omega$ 中实现这张矩表。Lean 在这一步使用矩阵迹超积，另行证明引理 4.11。先取充分大的 $R$，再取充分小的 $t>0$，使总误差小于 $\alpha\Delta$。比较估计却给出相反的不等式。 | [`exists_cycle_small_error_parameters`](../SynchronousBinary/IntervalWordSeparationParameters.lean#L13)<br>[`cycle_encoded_gap_obstruction`](../SynchronousBinary/IntervalWordSeparationParameters.lean#L56)<br>[`cycle_approximable_eight_competitor`](../SynchronousBinary/IntervalWordApproximableCompetitor.lean#L16) |
| **推论 4.15**<br>[第 24 页](paper_four_eight.pdf#page=24) | 严格包含关系 $C_{qa}^s(8,2)\subsetneq C_{qc}^s(8,2)$。Lean 对有限维张量积关联集取闭包后再施加同步条件。 | [`eight_question_synchronous_quantum_strict_subset`](../SynchronousBinary/EightQuestionSeparation.lean#L63)<br>[`eight_question_strict_separation`](../Solution.lean#L3733)<br>[`exists_eight_synchronous_separation`](../SynchronousBinary/EightQuestionSeparation.lean#L54) |

<a name="sec-6"></a>

## 5 · 结论与讨论

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **讨论**<br>[第 25 页](paper_four_eight.pdf#page=25) | 论文用 $n_{\min}$ 表示发生分离的最小输入数，得到 $5\le n_{\min}\le 8$。将问题重复至四个，再把逼近限制回原输入集，即得下界。八输入的同步反例也给出不加同步限制时的分离。这些结论由所列定理推出。 | [`four_eight_main`](../SynchronousBinary/EightQuestionSeparation.lean#L78)<br>[`exists_eight_synchronous_separation`](../SynchronousBinary/EightQuestionSeparation.lean#L54) |

<a name="sec-7"></a>

## A · 恢复坐标所用的迹恒等式

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **引理 A.1**<br>[第 29 页](paper_four_eight.pdf#page=29) | 标量模型中 $H_j=A_j-Y$、$A_1$ 的递推式，以及 $Z$ 的包含关系与迹等式。Lean 同时验证六个矩阵均为投影。 | [`scalar_clock_identities`](../SynchronousBinary/ClockScalarIdentities.lean#L28) |
| **引理 A.2**<br>[第 29 页](paper_four_eight.pdf#page=29) | 对等迹投影，Lean 将二范数的平方写成迹，将两个分块公式写成两支撑之和上的算子等式，并构造把正部变为负部的部分等距算子。 | [`equal_trace_pair_decomposition`](../SynchronousBinary/ProjectionPairCompletion.lean#L46)<br>[`projection_difference_square_trace`](../Solution.lean#L850) |
| **引理 A.3**<br>[第 30 页](paper_four_eight.pdf#page=30) | 由前五个投影的迹数据确定公共负部 $Y$ 及 $A_0,A_1,Y$ 的线性表达式。两个正部的支撑同为 $E$，且 $B\le E$，$E$ 与 $Y$ 的支撑正交、等迹。 | [`firstFive`](../SynchronousBinary/ClockMomentDefinitions.lean#L8)<br>[`matched_clock_negative_part`](../SynchronousBinary/MatchedClockNegativePart.lean#L15)<br>[`matched_clock_common`](../SynchronousBinary/MatchedClockCommon.lean#L15) |
| **引理 A.4**<br>[第 30 页](paper_four_eight.pdf#page=30) | 值域投影 $a$ 的迹比较。Lean 将环境代数的单位元 $E$ 写成 $1$，并在以 $B$ 为单位元的角代数中给出逆元。等号成立当且仅当 $B$ 与 $X$ 对易，此时 $a=B$。 | [`clock_range_comparison`](../SynchronousBinary/ClockRangeComparison.lean#L33)<br>[`corner_isUnit_iff`](../SynchronousBinary/ProjectionCornerInverse.lean#L14) |
| **引理 A.5**<br>[第 31 页](paper_four_eight.pdf#page=31) | Lean 构造部分等距算子及相应的列算子 $J$，证明 $B$ 与 $A_1$ 对易，并分解 $Z=JBJ^*+R$。投影 $R$ 的迹为 $1/(2k)$，且从属于 $Y$ 在 $1$ 处的谱投影，后者写作 `1 - support M (1 - Y)`。 | [`pairColumn`](../SynchronousBinary/ProjectionPairColumnDefinitions.lean#L9)<br>[`matched_clock_endpoint_with_column`](../SynchronousBinary/MatchedClockEndpoint.lean#L18)<br>[`matched_clock_endpoint`](../SynchronousBinary/MatchedClockEndpoint.lean#L99) |

<a name="sec-8"></a>

## B · 核的二进尺度估计

| 论文条目 | 数学内容与 Lean 表述 | Lean 声明 |
| --- | --- | --- |
| **引理 B.1**<br>[第 31 页](paper_four_eight.pdf#page=31) | 当 $y$ 从右趋于零时，在 $y$ 和 $2^{-d}y$ 处缩放后的核趋于 $T(d)$。Lean 还证明了 $T(8)>T(0)>0$ 及 $T(d)\to0$。 | [`dyadicKernelLimit`](../SynchronousBinary/DyadicKernelDefinitions.lean#L8)<br>[`dyadic_kernel`](../SynchronousBinary/DyadicKernel.lean#L69) |
| **引理 B.2**<br>[第 32 页](paper_four_eight.pdf#page=32) | 对符号测度 $\lambda_\ell$ 和数列 $y_\ell$，缩放后的配对趋于 $T(\operatorname{dist}(a,b))$。Lean 用两个偏移量之间的自然数距离表示其差的绝对值。 | [`lambda`](../SynchronousBinary/PeriodicKernelDefinitions.lean#L26)<br>[`level`](../SynchronousBinary/PeriodicKernelDefinitions.lean#L11)<br>[`pairing`](../SynchronousBinary/PeriodicKernelDefinitions.lean#L29)<br>[`period_pairings`](../SynchronousBinary/PeriodicKernelLimit.lean#L89) |

## 早期源码索引

[原索引](coverage.md)与[核验清单](../verification/coverage.json)按早期源码的 37 个标签编排。例如，现稿引理 4.11 合并了超幂刻画与角代数中 POVM 的逼近。第 5 节提到的六输入问题见[后续论文](paper_six.pdf)及其[独立对照表](correspondence-six.zh.md)。
